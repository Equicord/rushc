import { createHash } from "crypto";
import { readFileSync, unlinkSync, writeFileSync } from "fs";
import { basename, resolve } from "path";
import { pathToFileURL } from "url";

const [, , archive, ...args] = process.argv;
const name = basename(archive);
const data = readFileSync(archive);
const digest = createHash("sha256").update(data).digest("hex");
const version = "v0.0.0-test";
const pin = JSON.stringify({ version, archives: { [name]: digest } });

delete process.env.RUSHC;
delete process.env.RUSHC_SYSROOT;
process.env.RUSTC = "missing-rustc";
process.argv.splice(2, 1);
globalThis.fetch = async url => {
    if (args.includes("--offline")) throw Error("Rushc tried to download a cached archive");
    if (url !== `https://github.com/Equicord/rushc/releases/download/${version}/${name}`) {
        throw Error(`Unexpected Rushc URL ${url}`);
    }
    return new Response(data);
};

writeFileSync("rushc.json", pin, { flag: "wx" });
try {
    await import(pathToFileURL(resolve("scripts/rushc.mjs")));
} finally {
    unlinkSync("rushc.json");
}
