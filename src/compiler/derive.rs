use super::ast::*;
use super::lexer::{Error, Kind};
use super::resolve::{CrateId, Session};
use super::token::{Name, Symbol, Token, tokens, word};

struct Shape {
    name: Name,
    named: bool,
    fields: Vec<(Name, Range)>,
    is_default: bool,
}

struct Writer<'a> {
    session: &'a mut Session,
    source: &'a [Token],
    mark: u32,
    at: u32,
    output: Vec<Token>,
}

impl Writer<'_> {
    fn text(&mut self, text: &str) -> Result<(), Error> {
        for mut token in tokens(text, &mut self.session.interner)? {
            token.start = self.at;
            token.mark = self.mark;
            if token.symbol == word::DERIVE_CRATE {
                token.symbol = word::DOLLAR_CRATE;
            }
            self.output.push(token);
        }
        Ok(())
    }

    fn name(&mut self, name: Name) {
        let digit = self
            .session
            .interner
            .text(name.text)
            .starts_with(|first: char| first.is_ascii_digit());
        self.output.push(Token {
            kind: if digit { Kind::Int } else { Kind::RawIdent },
            joint: false,
            symbol: name.text,
            start: self.at,
            mark: name.mark,
        });
    }

    fn quoted(&mut self, name: Name) {
        let text = format!("\"{}\"", self.session.interner.text(name.text));
        self.output.push(Token {
            kind: Kind::Str,
            joint: false,
            symbol: self.session.interner.intern(&text),
            start: self.at,
            mark: self.mark,
        });
    }

    fn copy(&mut self, range: Range) {
        self.output
            .extend_from_slice(&self.source[range.start as usize..range.end as usize]);
    }

    fn pattern(&mut self, shape: &Shape, prefix: &str) -> Result<(), Error> {
        self.text("Self::")?;
        self.name(shape.name);
        self.text("{")?;
        for (index, (field, _)) in shape.fields.iter().enumerate() {
            self.name(*field);
            self.text(&format!(": {prefix}{index},"))?;
        }
        self.text("}")
    }

    fn chain(
        &mut self,
        shape: &Shape,
        is_struct: bool,
        packed: bool,
        call: &str,
        equal: &str,
    ) -> Result<(), Error> {
        let count = shape.fields.len();
        if count == 0 {
            return self.text(equal);
        }
        for index in 0..count {
            let last = index + 1 == count;
            if !last {
                self.text("match")?;
            }
            self.text(&format!("{call}("))?;
            self.field(shape, index, "self", "__self_", is_struct, packed, true)?;
            self.text(",")?;
            self.field(shape, index, "other", "__arg1_", is_struct, packed, true)?;
            self.text(")")?;
            if !last {
                self.text(&format!("{{ {equal} => "))?;
            }
        }
        for _ in 1..count {
            self.text(", cmp => cmp }")?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn field(
        &mut self,
        shape: &Shape,
        index: usize,
        value: &str,
        prefix: &str,
        is_struct: bool,
        packed: bool,
        reference: bool,
    ) -> Result<(), Error> {
        if !is_struct {
            let star = if reference { "" } else { "*" };
            return self.text(&format!("{star}{prefix}{index}"));
        }
        if reference {
            self.text("&")?;
        }
        self.text(if packed { "{" } else { "(" })?;
        self.text(&format!("{value}."))?;
        self.name(shape.fields[index].0);
        self.text(if packed { "}" } else { ")" })
    }
}

const BOTH: &str = "(self, other)";
const UNREACHABLE: &str = "_ => unsafe { __derive_crate::intrinsics::unreachable() } }";

#[allow(clippy::too_many_arguments)]
pub fn derive(
    session: &mut Session,
    krate: CrateId,
    kind: Symbol,
    item: &Item,
    source: &[Token],
    mark: u32,
    with_copy: bool,
    with_ord: bool,
    at: u32,
) -> Result<Vec<Token>, Error> {
    let fail = |message| Err(Error { at, message });
    let generics = match &item.kind {
        ItemKind::Struct(generics, _)
        | ItemKind::Union(generics, _)
        | ItemKind::Enum(generics, _) => generics,
        _ => return fail("only structs, enums and unions can use derive"),
    };
    let mut shapes = Vec::new();
    let mut variants = Vec::new();
    match &item.kind {
        ItemKind::Struct(_, fields) | ItemKind::Union(_, fields) => {
            variants.push((item.name, fields, false));
        }
        ItemKind::Enum(_, list) => {
            for variant in list {
                if let Some(metas) = session.metas(krate, source, &variant.attrs) {
                    let is_default = metas.iter().any(|meta| {
                        meta.end == meta.start + 1
                            && source[meta.start as usize].symbol == word::DEFAULT
                    });
                    variants.push((variant.name, &variant.fields, is_default));
                }
            }
        }
        _ => {}
    }
    for (name, fields, is_default) in variants {
        let (list, named): (&[Field], _) = match fields {
            Fields::Unit => (&[], false),
            Fields::Tuple(list) => (list, false),
            Fields::Named(list) => (list, true),
        };
        let mut fields = Vec::new();
        for field in list {
            if session.metas(krate, source, &field.attrs).is_none() {
                continue;
            }
            let name = if named {
                field.name
            } else {
                Name {
                    text: session.interner.intern(&fields.len().to_string()),
                    mark: 0,
                }
            };
            fields.push((name, field.span));
        }
        shapes.push(Shape {
            name,
            named,
            fields,
            is_default,
        });
    }
    let is_struct = !matches!(item.kind, ItemKind::Enum(..));
    let is_union = matches!(item.kind, ItemKind::Union(..));
    let packed = session
        .metas(krate, source, &item.attrs)
        .unwrap_or_default()
        .iter()
        .map(|meta| &source[meta.start as usize..meta.end as usize])
        .any(|meta| {
            meta[0].symbol == word::REPR && meta.iter().any(|token| token.symbol == word::PACKED)
        });
    let plain = !generics
        .params
        .iter()
        .any(|param| matches!(param.kind, GenericKind::Type(..)));
    let mut writer = Writer {
        session,
        source,
        mark,
        at,
        output: Vec::new(),
    };
    let pattern = kind == word::PROC_MACRO;
    let root = if pattern {
        "::bytemuck"
    } else {
        "__derive_crate"
    };
    let (traits, needs): (&[&str], &str) = match kind {
        word::PROC_MACRO if is_struct && !is_union => {
            (&["Zeroable", "AnyBitPattern"], "AnyBitPattern")
        }
        word::CLONE_TRAIT if is_union => (&["clone::TrivialClone", "clone::Clone"], "marker::Copy"),
        word::CLONE_TRAIT if with_copy && plain => {
            (&["clone::TrivialClone", "clone::Clone"], "clone::Clone")
        }
        word::CLONE_TRAIT => (&["clone::Clone"], "clone::Clone"),
        word::COPY_TRAIT => (&["marker::Copy"], "marker::Copy"),
        word::DEBUG_TRAIT => (&["fmt::Debug"], "fmt::Debug"),
        word::DEFAULT_TRAIT if is_struct => (&["default::Default"], "default::Default"),
        word::DEFAULT_TRAIT => (&["default::Default"], ""),
        word::PARTIAL_EQ_TRAIT => (
            &["marker::StructuralPartialEq", "cmp::PartialEq"],
            "cmp::PartialEq",
        ),
        word::EQ_TRAIT => (&["cmp::Eq"], "cmp::Eq"),
        word::PARTIAL_ORD_TRAIT => (&["cmp::PartialOrd"], "cmp::PartialOrd"),
        word::ORD_TRAIT => (&["cmp::Ord"], "cmp::Ord"),
        word::HASH_TRAIT => (&["hash::Hash"], "hash::Hash"),
        word::CONST_PARAM_TY => (&["marker::ConstParamTy_"], "marker::ConstParamTy_"),
        _ => return fail("this derive isn't supported yet"),
    };
    for name in traits {
        writer.text("#[automatically_derived]")?;
        let trivial = *name == "clone::TrivialClone";
        writer.text(if trivial || pattern {
            "unsafe impl"
        } else {
            "impl"
        })?;
        writer.text("<")?;
        for param in &generics.params {
            if matches!(param.kind, GenericKind::Const(..)) {
                writer.text("const")?;
            }
            writer.output.push(Token {
                kind: match param.kind {
                    GenericKind::Lifetime(_) => Kind::Lifetime,
                    _ => Kind::RawIdent,
                },
                joint: false,
                symbol: param.name.text,
                start: at,
                mark: param.name.mark,
            });
            match &param.kind {
                GenericKind::Lifetime(_) => {
                    if param.span.end > param.span.start {
                        writer.text(":")?;
                        writer.copy(param.span);
                    }
                }
                GenericKind::Type(..) => {
                    writer.text(":")?;
                    if !needs.is_empty() {
                        writer.text(&format!("{root}::{needs} +"))?;
                    }
                    writer.copy(param.span);
                }
                GenericKind::Const(..) => {
                    writer.text(":")?;
                    writer.copy(param.span);
                }
            }
            writer.text(",")?;
        }
        writer.text(&format!("> {root}::{name} for"))?;
        writer.name(item.name);
        writer.text("<")?;
        for param in &generics.params {
            writer.output.push(Token {
                kind: match param.kind {
                    GenericKind::Lifetime(_) => Kind::Lifetime,
                    _ => Kind::RawIdent,
                },
                joint: false,
                symbol: param.name.text,
                start: at,
                mark: param.name.mark,
            });
            writer.text(",")?;
        }
        writer.text("> where")?;
        if generics.clause_span.end > generics.clause_span.start {
            writer.copy(generics.clause_span);
            if source[generics.clause_span.end as usize - 1].kind != Kind::Punct(b',') {
                writer.text(",")?;
            }
        }
        if !needs.is_empty() && !is_union {
            for (_, ty) in shapes.iter().flat_map(|shape| &shape.fields) {
                if pattern {
                    writer.copy(*ty);
                    writer.text(": ::bytemuck::AnyBitPattern,")?;
                    continue;
                }
                let tokens = &source[ty.start as usize..ty.end as usize];
                let projects = tokens.windows(3).enumerate().any(|(index, three)| {
                    generics.params.iter().any(|param| {
                        matches!(param.kind, GenericKind::Type(..)) && param.name == three[0].name()
                    }) && three[1].kind == Kind::Punct(b':')
                        && three[2].kind == Kind::Punct(b':')
                        && (index == 0 || tokens[index - 1].kind != Kind::Punct(b':'))
                });
                if projects {
                    let start = tokens[0].name();
                    let whole = generics.params.iter().any(|param| param.name == start);
                    if whole {
                        writer.copy(*ty);
                        writer.text(&format!(": __derive_crate::{needs},"))?;
                    } else {
                        projections(&mut writer, generics, *ty, needs)?;
                    }
                }
            }
        }
        writer.text("{")?;
        match *name {
            "clone::Clone" => {
                writer.text("#[inline] fn clone(&self) -> Self {")?;
                if is_union {
                    writer.text("let _: __derive_crate::clone::AssertParamIsCopy<Self>; *self")?;
                } else if with_copy && plain {
                    for (_, ty) in shapes.iter().flat_map(|shape| &shape.fields) {
                        writer.text("let _: __derive_crate::clone::AssertParamIsClone<")?;
                        writer.copy(*ty);
                        writer.text(">;")?;
                    }
                    writer.text("*self")?;
                } else if shapes.is_empty() {
                    writer.text("match *self {}")?;
                } else {
                    if !is_struct {
                        writer.text("match self {")?;
                    }
                    for shape in &shapes {
                        if !is_struct {
                            writer.pattern(shape, "__self_")?;
                            writer.text("=>")?;
                        }
                        writer.text("Self")?;
                        if !is_struct {
                            writer.text("::")?;
                            writer.name(shape.name);
                        }
                        writer.text("{")?;
                        for index in 0..shape.fields.len() {
                            writer.name(shape.fields[index].0);
                            writer.text(": __derive_crate::clone::Clone::clone(")?;
                            writer
                                .field(shape, index, "self", "__self_", is_struct, packed, true)?;
                            writer.text("),")?;
                        }
                        writer.text(if is_struct { "}" } else { "}," })?;
                    }
                    if !is_struct {
                        writer.text("}")?;
                    }
                }
                writer.text("}")?;
            }
            "fmt::Debug" => {
                writer.text(
                    "#[inline] fn fmt(&self, f: &mut __derive_crate::fmt::Formatter<'_>)
                     -> __derive_crate::fmt::Result {",
                )?;
                let units = shapes.iter().all(|shape| shape.fields.is_empty());
                if shapes.is_empty() {
                    writer.text("match *self {}")?;
                } else if units {
                    writer.text("__derive_crate::fmt::Formatter::write_str(f,")?;
                    if is_struct {
                        writer.quoted(item.name);
                    } else {
                        writer.text("match self {")?;
                        for shape in &shapes {
                            writer.pattern(shape, "")?;
                            writer.text("=>")?;
                            writer.quoted(shape.name);
                            writer.text(",")?;
                        }
                        writer.text("}")?;
                    }
                    writer.text(")")?;
                } else {
                    if !is_struct {
                        writer.text("match self {")?;
                    }
                    for shape in &shapes {
                        if !is_struct {
                            writer.pattern(shape, "__self_")?;
                            writer.text("=> {")?;
                        }
                        let count = shape.fields.len();
                        let style = if shape.named { "struct" } else { "tuple" };
                        if count == 0 {
                            writer.text("__derive_crate::fmt::Formatter::write_str(f,")?;
                            writer.quoted(shape.name);
                            writer.text(")")?;
                        } else {
                            if count > 5 {
                                if shape.named {
                                    writer.text("let names: &'static _ = &[")?;
                                    for (field, _) in &shape.fields {
                                        writer.quoted(*field);
                                        writer.text(",")?;
                                    }
                                    writer.text("];")?;
                                }
                                writer
                                    .text("let values: &[&dyn __derive_crate::fmt::Debug] = &[")?;
                            } else {
                                writer.text(&format!(
                                    "__derive_crate::fmt::Formatter::debug_{style}_field{count}_finish(f,"
                                ))?;
                                writer.quoted(shape.name);
                                writer.text(",")?;
                            }
                            for index in 0..count {
                                if shape.named && count <= 5 {
                                    writer.quoted(shape.fields[index].0);
                                    writer.text(",")?;
                                }
                                if index + 1 == count {
                                    writer.text("&")?;
                                }
                                writer.field(
                                    shape, index, "self", "__self_", is_struct, packed, true,
                                )?;
                                writer.text(",")?;
                            }
                            if count > 5 {
                                writer.text(&format!(
                                    "]; __derive_crate::fmt::Formatter::debug_{style}_fields_finish(f,"
                                ))?;
                                writer.quoted(shape.name);
                                writer.text(if shape.named {
                                    ", names, values"
                                } else {
                                    ", values"
                                })?;
                            }
                            writer.text(")")?;
                        }
                        if !is_struct {
                            writer.text("}")?;
                        }
                    }
                    if !is_struct {
                        writer.text("}")?;
                    }
                }
                writer.text("}")?;
            }
            "default::Default" => {
                writer.text("#[inline] fn default() -> Self {")?;
                let Some(shape) = shapes.iter().find(|shape| is_struct || shape.is_default) else {
                    return fail("mark one variant with #[default] to derive Default");
                };
                writer.text("Self")?;
                if !is_struct {
                    writer.text("::")?;
                    writer.name(shape.name);
                }
                writer.text("{")?;
                for (field, _) in &shape.fields {
                    writer.name(*field);
                    writer.text(": __derive_crate::default::Default::default(),")?;
                }
                writer.text("} }")?;
            }
            "cmp::PartialEq" => {
                writer.text("#[inline] fn eq(&self, other: &Self) -> bool {")?;
                if shapes.is_empty() {
                    writer.text("match *self {}")?;
                }
                let filled = shapes
                    .iter()
                    .filter(|shape| !shape.fields.is_empty())
                    .count();
                if !is_struct && shapes.len() > 1 {
                    writer.text(
                        "__derive_crate::intrinsics::discriminant_value(self)
                         == __derive_crate::intrinsics::discriminant_value(other)",
                    )?;
                    if filled > 0 {
                        writer.text("&&")?;
                    }
                }
                if is_struct && filled == 0 || shapes.len() == 1 && filled == 0 {
                    writer.text("true")?;
                } else if filled > 0 {
                    if !is_struct {
                        writer.text(&format!("match {BOTH} {{"))?;
                    }
                    for shape in shapes.iter().filter(|shape| !shape.fields.is_empty()) {
                        if !is_struct {
                            writer.text("(")?;
                            writer.pattern(shape, "__self_")?;
                            writer.text(",")?;
                            writer.pattern(shape, "__arg1_")?;
                            writer.text(") =>")?;
                        }
                        for index in 0..shape.fields.len() {
                            if index > 0 {
                                writer.text("&&")?;
                            }
                            for (value, prefix) in [("self", "__self_"), ("other", "__arg1_")] {
                                writer.text(if packed { "(" } else { "" })?;
                                if is_struct {
                                    writer
                                        .field(shape, index, value, prefix, true, packed, false)?;
                                } else {
                                    writer.text(&format!("{prefix}{index}"))?;
                                }
                                writer.text(if packed { ")" } else { "" })?;
                                if value == "self" {
                                    writer.text("==")?;
                                }
                            }
                        }
                        if !is_struct {
                            writer.text(",")?;
                        }
                    }
                    if !is_struct {
                        writer.text(match shapes.len() {
                            1 => "}",
                            all if filled < all => "_ => true }",
                            _ => UNREACHABLE,
                        })?;
                    }
                }
                writer.text("}")?;
            }
            "cmp::Eq" => {
                if shapes.iter().any(|shape| !shape.fields.is_empty()) {
                    writer.text("#[inline] #[doc(hidden)] fn assert_fields_are_eq(&self) {")?;
                    for (_, ty) in shapes.iter().flat_map(|shape| &shape.fields) {
                        writer.text("let _: __derive_crate::cmp::AssertParamIsEq<")?;
                        writer.copy(*ty);
                        writer.text(">;")?;
                    }
                    writer.text("}")?;
                }
            }
            "cmp::PartialOrd" | "cmp::Ord" => {
                let (call, equal) = if *name == "cmp::Ord" {
                    writer.text(
                        "#[inline] fn cmp(&self, other: &Self) -> __derive_crate::cmp::Ordering {",
                    )?;
                    (
                        "__derive_crate::cmp::Ord::cmp",
                        "__derive_crate::cmp::Ordering::Equal",
                    )
                } else {
                    writer.text(
                        "#[inline] fn partial_cmp(&self, other: &Self)
                         -> __derive_crate::option::Option<__derive_crate::cmp::Ordering> {",
                    )?;
                    (
                        "__derive_crate::cmp::PartialOrd::partial_cmp",
                        "__derive_crate::option::Option::Some(__derive_crate::cmp::Ordering::Equal)",
                    )
                };
                let filled = shapes
                    .iter()
                    .filter(|shape| !shape.fields.is_empty())
                    .count();
                let has_types = generics
                    .params
                    .iter()
                    .any(|param| matches!(param.kind, GenericKind::Type(..)));
                let bare = match &item.kind {
                    ItemKind::Struct(_, fields) => matches!(fields, Fields::Unit),
                    _ => shapes.len() == 1 && filled == 0,
                };
                let dataful: Vec<usize> = (0..shapes.len())
                    .filter(|at| !shapes[*at].fields.is_empty())
                    .collect();
                let gap = dataful.windows(2).any(|pair| pair[1] - pair[0] > 2);
                let tags_first = dataful.len() > 2 && gap;
                if shapes.is_empty() {
                    writer.text("match *self {}")?;
                } else if with_ord && *name == "cmp::PartialOrd" && !has_types && !bare {
                    writer.text(
                        "__derive_crate::option::Option::Some(
                            __derive_crate::cmp::Ord::cmp(self, other))",
                    )?;
                } else if is_struct {
                    writer.chain(&shapes[0], true, packed, call, equal)?;
                } else {
                    let whole = shapes.len() == 1;
                    let tags = format!(
                        "{call}(&__derive_crate::intrinsics::discriminant_value(self),
                         &__derive_crate::intrinsics::discriminant_value(other))"
                    );
                    if tags_first {
                        writer.text(&format!("match {tags} {{ {equal} =>"))?;
                    }
                    if filled > 0 {
                        writer.text(&format!("match {BOTH} {{"))?;
                        for shape in shapes.iter().filter(|shape| !shape.fields.is_empty()) {
                            writer.text("(")?;
                            writer.pattern(shape, "__self_")?;
                            writer.text(",")?;
                            writer.pattern(shape, "__arg1_")?;
                            writer.text(") =>")?;
                            writer.chain(shape, false, packed, call, equal)?;
                            writer.text(",")?;
                        }
                    }
                    if whole {
                        writer.text(if filled > 0 { "}" } else { equal })?;
                    } else if filled == 0 {
                        writer.text(&tags)?;
                    } else if !tags_first {
                        writer.text(&format!("_ => {tags} }}"))?;
                    } else {
                        writer.text(&format!("_ => {equal} }}, cmp => cmp }}"))?;
                    }
                }
                writer.text("}")?;
            }
            "hash::Hash" => {
                writer.text(
                    "#[inline] fn hash<__H: __derive_crate::hash::Hasher>(&self, state: &mut __H) {",
                )?;
                if shapes.is_empty() {
                    writer.text("match *self {}")?;
                }
                if !is_struct && shapes.len() > 1 {
                    writer.text(
                        "__derive_crate::hash::Hash::hash(
                            &__derive_crate::intrinsics::discriminant_value(self), state);",
                    )?;
                }
                if shapes.iter().any(|shape| !shape.fields.is_empty()) {
                    if !is_struct {
                        writer.text("match self {")?;
                    }
                    for shape in shapes.iter().filter(|shape| !shape.fields.is_empty()) {
                        if !is_struct {
                            writer.pattern(shape, "__self_")?;
                            writer.text("=> {")?;
                        }
                        for index in 0..shape.fields.len() {
                            writer.text("__derive_crate::hash::Hash::hash(")?;
                            writer
                                .field(shape, index, "self", "__self_", is_struct, packed, true)?;
                            writer.text(", state);")?;
                        }
                        if !is_struct {
                            writer.text("}")?;
                        }
                    }
                    if !is_struct {
                        writer.text(if shapes.len() > 1 { "_ => {} }" } else { "}" })?;
                    }
                }
                writer.text("}")?;
            }
            _ => {}
        }
        writer.text("}")?;
    }
    Ok(writer.output)
}

fn projections(
    writer: &mut Writer,
    generics: &Generics,
    ty: Range,
    needs: &str,
) -> Result<(), Error> {
    let source = writer.source;
    let mut at = ty.start as usize;
    let end = ty.end as usize;
    while at < end {
        let starts = generics.params.iter().any(|param| {
            matches!(param.kind, GenericKind::Type(..)) && param.name == source[at].name()
        });
        let mut last = at + 1;
        while starts
            && last + 2 < end
            && source[last].kind == Kind::Punct(b':')
            && source[last + 1].kind == Kind::Punct(b':')
            && matches!(source[last + 2].kind, Kind::Ident | Kind::RawIdent)
        {
            last += 3;
        }
        if last > at + 1 {
            writer.copy(Range {
                start: at as u32,
                end: last as u32,
            });
            writer.text(&format!(": __derive_crate::{needs},"))?;
        }
        at = last;
    }
    Ok(())
}
