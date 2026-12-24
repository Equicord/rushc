use super::build::Builder;
use super::hir::{ExprId, Span};
use super::mir::{BlockId, Body, End, Operand, Place, Stmt, Unwind, VarId};
use super::region::Scope;
use super::ty::Map;
use std::mem::{replace, take};

type NodeId = u32;

const ROOT: NodeId = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DropKind {
    Value,
    Storage,
}

type Planned = (VarId, DropKind);

pub struct Open {
    scope: Scope,
    drops: Vec<Planned>,
    moved: Vec<VarId>,
    unwind: Option<NodeId>,
}

pub struct Drops {
    nodes: Vec<(Planned, NodeId)>,
    known: Map<(NodeId, Planned), NodeId>,
    entries: Vec<(NodeId, BlockId)>,
}

pub struct Breakable {
    pub target: Option<ExprId>,
    pub dest: Place,
    depth: usize,
    breaks: Drops,
    continues: Option<Drops>,
}

pub struct IfThen {
    depth: usize,
    drops: Drops,
}

impl Default for Drops {
    fn default() -> Self {
        Drops {
            nodes: vec![((0, DropKind::Storage), ROOT)],
            known: Map::default(),
            entries: Vec::new(),
        }
    }
}

impl Drops {
    fn add(&mut self, drop: Planned, next: NodeId) -> NodeId {
        let made = self.nodes.len() as NodeId;
        let id = *self.known.entry((next, drop)).or_insert(made);
        if id == made {
            self.nodes.push((drop, next));
        }
        id
    }

    fn lower(
        &mut self,
        body: &mut Body,
        span: Span,
        root: Option<BlockId>,
        unwinds: bool,
    ) -> Vec<Option<BlockId>> {
        #[derive(Clone, Copy)]
        enum Needs {
            Nothing,
            Shares(NodeId),
            Own,
        }
        let mut entries = take(&mut self.entries);
        entries.sort_unstable();
        let mut needs = vec![Needs::Nothing; self.nodes.len()];
        let mut blocks = vec![None; self.nodes.len()];
        blocks[ROOT as usize] = root;
        for index in (0..self.nodes.len()).rev() {
            if entries
                .last()
                .is_some_and(|entry| entry.0 as usize == index)
            {
                needs[index] = Needs::Own;
            }
            match needs[index] {
                Needs::Nothing => continue,
                Needs::Own => {
                    if blocks[index].is_none() {
                        blocks[index] = Some(body.new_block(span));
                    }
                }
                Needs::Shares(from) => blocks[index] = blocks[from as usize],
            }
            let block = blocks[index].unwrap();
            while let Some((_, from)) = entries.pop_if(|entry| entry.0 as usize == index) {
                let end = &mut body.blocks[from as usize].end;
                if unwinds {
                    match end.unwind_mut() {
                        Some(unwind) => *unwind = Unwind::To(block),
                        None => *end = End::Goto(block),
                    }
                } else {
                    *end = End::Goto(block);
                }
            }
            if index == ROOT as usize {
                continue;
            }
            let ((_, kind), next) = self.nodes[index];
            needs[next as usize] = match (kind, needs[next as usize]) {
                (DropKind::Storage, Needs::Nothing) if next != ROOT => {
                    Needs::Shares(index as NodeId)
                }
                _ => Needs::Own,
            };
        }
        for index in (1..self.nodes.len()).rev() {
            let Some(block) = blocks[index] else {
                continue;
            };
            let ((var, kind), next) = self.nodes[index];
            let target = blocks[next as usize].unwrap();
            let data = &mut body.blocks[block as usize];
            match kind {
                DropKind::Value => {
                    data.end = End::Drop {
                        place: Place::var(var),
                        next: target,
                        unwind: match unwinds {
                            true => Unwind::Terminate,
                            false => Unwind::Continue,
                        },
                    }
                }
                DropKind::Storage => {
                    data.stmts.push((Stmt::Dead(var), span));
                    if target != block {
                        data.end = End::Goto(target);
                    }
                }
            }
        }
        blocks
    }
}

impl Builder<'_, '_, '_> {
    pub fn block(&mut self) -> BlockId {
        self.body.new_block(self.span)
    }

    pub fn end(&mut self, end: End) {
        self.end_at(self.at, end);
    }

    pub fn end_at(&mut self, block: BlockId, end: End) {
        let block = &mut self.body.blocks[block as usize];
        block.end = end;
        block.span = self.span;
    }

    pub fn goto(&mut self, block: BlockId) {
        self.end(End::Goto(block));
    }

    pub fn push(&mut self, stmt: Stmt) {
        self.body.blocks[self.at as usize]
            .stmts
            .push((stmt, self.span));
    }

    pub fn depth(&self) -> usize {
        self.scopes.len()
    }

    pub fn top(&self) -> Option<Scope> {
        self.scopes.last().map(|open| open.scope)
    }

    pub fn open(&mut self, scope: Scope) {
        self.scopes.push(Open {
            scope,
            drops: Vec::new(),
            moved: Vec::new(),
            unwind: None,
        });
    }

    pub fn close(&mut self) {
        let span = self.span;
        let depth = self.scopes.len();
        let has_value = self.scopes[depth - 1]
            .drops
            .iter()
            .any(|drop| drop.1 == DropKind::Value);
        let mut unwind = match has_value {
            true => self.unwind_node(depth),
            false => ROOT,
        };
        let open = self.scopes.pop().unwrap();
        for &(var, kind) in open.drops.iter().rev() {
            match kind {
                DropKind::Storage => self.push(Stmt::Dead(var)),
                DropKind::Value => {
                    unwind = self.unwinds.nodes[unwind as usize].1;
                    if open.moved.contains(&var) {
                        continue;
                    }
                    let next = self.block();
                    self.end(End::Drop {
                        place: Place::var(var),
                        next,
                        unwind: Unwind::Continue,
                    });
                    if unwind != ROOT {
                        self.unwinds.entries.push((unwind, self.at));
                    }
                    self.at = next;
                }
            }
        }
        self.span = span;
    }

    pub fn within<T>(&mut self, scope: Scope, run: impl FnOnce(&mut Self) -> T) -> T {
        self.open(scope);
        let made = run(self);
        self.close();
        made
    }

    pub fn schedule(&mut self, scope: Option<Scope>, var: VarId, kind: DropKind) {
        let Some(scope) = scope else {
            return;
        };
        if kind == DropKind::Value && !self.needs_drop(self.body.vars[var as usize].ty) {
            return;
        }
        let Some(found) = self.scopes.iter().rposition(|open| open.scope == scope) else {
            self.problem(format!("the scope {scope:?} isn't open here"));
            return;
        };
        if kind == DropKind::Value {
            for open in &mut self.scopes[found..] {
                open.unwind = None;
            }
        }
        self.scopes[found].drops.push((var, kind));
    }

    pub fn note_moved(&mut self, operands: &[Operand]) {
        let Some(open) = self.scopes.last_mut() else {
            return;
        };
        for operand in operands {
            if let Operand::Move(place) = operand
                && place.parts.is_empty()
                && open.drops.contains(&(place.var, DropKind::Value))
            {
                open.moved.push(place.var);
            }
        }
    }

    pub fn forget_drops(&mut self, from: usize) {
        for open in &mut self.scopes[from..] {
            open.drops.clear();
            open.unwind = None;
        }
    }

    fn unwind_node(&mut self, depth: usize) -> NodeId {
        let known = self.scopes[..depth]
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, open)| Some((index + 1, open.unwind?)));
        let (first, mut node) = known.unwrap_or((0, ROOT));
        for open in &mut self.scopes[first..depth] {
            for drop in &open.drops {
                if drop.1 == DropKind::Value {
                    node = self.unwinds.add(*drop, node);
                }
            }
            open.unwind = Some(node);
        }
        node
    }

    pub fn may_unwind(&mut self, block: BlockId) {
        let node = self.unwind_node(self.scopes.len());
        if node != ROOT {
            self.unwinds.entries.push((node, block));
        }
    }

    fn add_exit(&self, drops: &mut Drops, depth: usize, block: BlockId) {
        let mut node = ROOT;
        for open in &self.scopes[depth..] {
            for drop in &open.drops {
                node = drops.add(*drop, node);
            }
        }
        drops.entries.push((node, block));
    }

    fn exit(&mut self, mut drops: Drops, depth: usize, root: Option<BlockId>) -> Option<BlockId> {
        if drops.entries.is_empty() {
            return None;
        }
        let blocks = drops.lower(&mut self.body, self.span, root, false);
        if drops
            .nodes
            .iter()
            .skip(1)
            .any(|node| node.0.1 == DropKind::Value)
        {
            let mut nodes = vec![self.unwind_node(depth)];
            for (index, (drop, next)) in drops.nodes.iter().enumerate().skip(1) {
                let next = nodes[*next as usize];
                nodes.push(match drop.1 {
                    DropKind::Storage => next,
                    DropKind::Value => {
                        if next != ROOT {
                            self.unwinds.entries.push((next, blocks[index].unwrap()));
                        }
                        self.unwinds.add(*drop, next)
                    }
                });
            }
        }
        blocks[ROOT as usize]
    }

    pub fn if_then(&mut self, depth: usize, run: impl FnOnce(&mut Self)) -> BlockId {
        let before = self.if_then.replace(IfThen {
            depth,
            drops: Drops::default(),
        });
        run(self);
        let made = replace(&mut self.if_then, before).unwrap();
        match self.exit(made.drops, depth, None) {
            Some(block) => block,
            None => self.block(),
        }
    }

    pub fn break_else(&mut self, block: BlockId) {
        let mut open = self.if_then.take().unwrap();
        self.add_exit(&mut open.drops, open.depth, block);
        self.if_then = Some(open);
    }

    pub fn breakable(
        &mut self,
        target: Option<ExprId>,
        dest: Place,
        again: Option<BlockId>,
        run: impl FnOnce(&mut Self),
    ) {
        let depth = self.scopes.len();
        self.breakables.push(Breakable {
            target,
            dest,
            depth,
            breaks: Drops::default(),
            continues: again.map(|_| Drops::default()),
        });
        run(self);
        let made = self.breakables.pop().unwrap();
        let after = self.exit(made.breaks, depth, None);
        if let Some(continues) = made.continues {
            self.exit(continues, depth, again);
            self.at = match after {
                Some(after) => after,
                None => self.block(),
            };
        } else if let Some(after) = after {
            self.goto(after);
            self.at = after;
        }
    }

    pub fn jump(&mut self, index: usize, is_continue: bool) {
        let mut breakable = replace(
            &mut self.breakables[index],
            Breakable {
                target: None,
                dest: Place::var(0),
                depth: 0,
                breaks: Drops::default(),
                continues: None,
            },
        );
        let drops = match (&mut breakable.continues, is_continue) {
            (Some(drops), true) => drops,
            _ => &mut breakable.breaks,
        };
        self.add_exit(drops, breakable.depth, self.at);
        self.breakables[index] = breakable;
        self.at = self.block();
    }

    pub fn finish_unwinds(&mut self) {
        let first = self.body.blocks.len();
        if self.unwinds.entries.is_empty() {
            return;
        }
        let mut unwinds = take(&mut self.unwinds);
        let blocks = unwinds.lower(&mut self.body, self.span, None, true);
        if let Some(root) = blocks[ROOT as usize] {
            self.end_at(root, End::Resume);
        }
        for block in &mut self.body.blocks[first..] {
            block.cleanup = true;
        }
    }
}
