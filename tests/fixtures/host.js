let registered = 0;
let nextId = 0;
const errors = [];
const subscriptions = new Set();
const timers = new Set();
const host = new Proxy({
    natives() { return []; },
    soundpacks() { return []; },
    pluginInfo(name) { return name === null ? "[]" : "null"; },
    settingsOp(op, json) {
        if (op === "stored" || op === "keys") return '{"value":[]}';
        if (op === "get" && /^plugins(\.[^.]+)?$/.test(JSON.parse(json).path)) return '{"node":true}';
        return "{}";
    },
    setSetting() { return true; },
    dataStoreOp() { return '{"value":{"found":false}}'; },
    registerCommand() { return true; },
    defineSettings(text) { JSON.parse(text); registered++; },
    log(level, text) { if (level === "error") errors.push(text); },
    subscribe(kind, event) { subscriptions.add(kind + ":" + event); },
    unsubscribe(kind, event) { subscriptions.delete(kind + ":" + event); },
    setTimer() { timers.add(++nextId); return nextId; },
    clearTimer(id) { timers.delete(id); }
}, { get: (obj, key) => obj[key] ?? (() => String(key).endsWith("Op") ? "{}" : undefined) });
const bridge = init(host, { name: manifestName, enabled: true });
