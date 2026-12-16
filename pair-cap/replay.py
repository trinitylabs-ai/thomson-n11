#!/usr/bin/env python3
"""Read a pinned PairOnly source archive, optionally rebuild with a clean Lean output directory."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
Q, WIDTH, BIAS = 45053, 240, 1 << 98
MASK = (1 << (Q * WIDTH)) - 1
VECTORS = ((1, 17, 289, 36187, 25270, 37655), (1, 17, 289, 25270, 36187, 37655),
           (1, 17, 289, 33702, 2697, 21700))
NAMES = ("Thomson.Radix.PairPaid.prices", "Thomson.Radix.PairPaid.pair_cap")
SAMPLE = "PairModelRoutePayC6AF1293N4Payload"


def need(ok, label):
    if not ok:
        raise ValueError(label)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def pinned(path, expected):
    need(path.is_file() and not path.is_symlink(), path)
    b = path.read_bytes()
    need(digest(b) == expected, f"SHA-256 mismatch at {path.name}")
    return b


def order(plan):
    active, visited, result = set(), set(), []
    def walk(name):
        if name in visited:
            return
        need(name not in active, "dependency cycle")
        need(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name), name)
        active.add(name)
        for other in plan["modules"][name]["imports"]:
            if other in plan["modules"]:
                walk(other)
            else:
                need(other in plan["external"], f"unknown import {other}")
        active.remove(name)
        visited.add(name)
        result.append(name)
    walk("PairOnly")
    need(visited == set(plan["modules"]), "unreachable module")
    return result


def members(plan):
    for name in plan["core"]:
        path = HERE / "core" / (name + ".lean")
        yield "source", path.name, pinned(path, plan["modules"][name]["source"])
    seen = set()
    for shard in plan["archives"]:
        name = shard["name"]
        need(re.fullmatch(r"(fixed|source|invoice)-[0-9]{3}\.tar\.xz", name), name)
        need(name not in seen, f"duplicate archive {name}")
        seen.add(name)
        path = HERE / "packs" / name
        need(len(pinned(path, shard["sha256"])) == shard["size"], name)
        kind = name.split("-")[0]
        expected = dict(shard["items"])
        with tarfile.open(path, "r:xz") as src:
            for obj in src:
                n = obj.name
                pat = r"[a-zA-Z][a-zA-Z0-9_]*\.lean" if kind == "source" else r"[0-9]+\.bin"
                need(obj.isfile() and re.fullmatch(pat, n) and n in expected, n)
                item = expected.pop(n)
                need(0 <= obj.size == item["size"] <= 24 * 1024**2, n)
                b = src.extractfile(obj).read()
                need(len(b) == obj.size and digest(b) == item["sha256"], n)
                yield kind, n, b
        need(not expected, f"missing files in {name}")
    need(seen == {p.name for p in (HERE / "packs").iterdir()}, "archive list")


def routes(d):
    keys = [t for k in range(d + 1) for t in itertools.combinations_with_replacement(range(6), k)]
    for weights in VECTORS:
        offsets = [30 * (sum(weights[x] for x in t) % Q) for t in keys]
        need(len(offsets) == len(set(offsets)), "address collision")
        yield offsets


def totals(spec, get):
    # Optional faster big integers. Every output must match its original hash.
    try:
        from gmpy2 import mpz as integer
    except ImportError:
        integer = int
    mask = integer(MASK)
    first, count = spec["first"], spec["count"]
    for lane, offsets in enumerate(routes(spec["degree"])):
        bias = bytearray(30 * Q)
        for pos in offsets:
            bias[pos:pos+30] = BIAS.to_bytes(30, "little")
        zero = integer(int.from_bytes(bias, "little"))
        acc = 0
        for key in range(first, first + count):
            blob = get(str(key) + ".bin")
            need(len(blob) <= len(offsets) * 30, "unexpected column length")
            blob = blob.ljust(len(offsets) * 30, b"\0")
            buff = bytearray(30 * Q)
            for i, pos in enumerate(offsets):
                buff[pos:pos+30] = blob[i*30:i*30+30]
            z = integer(int.from_bytes(buff, "little")) - zero
            sq = z * z
            acc += (sq & mask) + (sq >> (Q * WIDTH))
        value = int(acc % mask)
        b = value.to_bytes(8 * ((value.bit_length() + 63) // 64), "little")
        name = str(first + count + lane) + ".bin"
        need(digest(b) == spec["sums"][lane], f"sum mismatch for {name}")
        yield name, b


def axiom_check(log):
    for name in NAMES:
        match = re.findall(re.escape("'" + name + "' depends on axioms: [") + r"([^\]]*)\]", log)
        need(len(match) == 1 and set(re.split(r",\s*", match[0])) ==
             {"Classical.choice", "propext", "Quot.sound"}, "axiom audit failed: " + name)


def unpack(plan, work=None, sample=False):
    sources, fixed, invoice = set(), set(), set()
    required = {"Bytes": set(), "Scratch": set()}
    paths = {}
    if work is not None:
        paths = dict(source=work, fixed=work / "pair_model" / "hints", invoice=work / "columns")
        for path in paths.values():
            path.mkdir(parents=True, exist_ok=True)
    spec = plan["regenerate"][SAMPLE]
    examples = {}
    for kind, n, b in members(plan):
        seen = {"source": sources, "fixed": fixed, "invoice": invoice}[kind]
        need(n not in seen, n)
        seen.add(n)
        if kind == "source":
            entry = plan["modules"][n[:-5]]
            need(digest(b) == entry["source"], n)
            imports = re.findall(rb"(?m)^\s*(?:public\s+)?import\s+([.\w]+)", b)
            need([x.decode() for x in imports] == entry["imports"], n)
            for tag, key in re.findall(rb"lane(Bytes|Scratch)%\s+(\d+)", b):
                required[tag.decode()].add(key.decode() + ".bin")
        if sample and kind == "invoice" and spec["first"] <= int(n[:-4]) < spec["first"] + spec["count"]:
            examples[n] = b
        if work is not None:
            with (paths[kind] / n).open("xb") as out:
                out.write(b)
    need(sources == {s + ".lean" for s in plan["modules"]}, "missing sources")
    need(fixed == required["Bytes"], "fixed literals")
    columns, sums = set(), set()
    for name, r in plan["regenerate"].items():
        need(name in plan["modules"] and len(r["sums"]) == 3 and 4 <= r["degree"] <= 8, name)
        start, end = r["first"], r["first"] + r["count"]
        for i in range(start, end + 3):
            key = str(i) + ".bin"
            need(key not in sums and key not in columns, key)
            (columns if i < end else sums).add(key)
    need(invoice == columns and (columns | sums) == required["Scratch"], "scratch literals")
    print(f"Content OK: {len(sources)} sources, {len(fixed)} fixed literals, {len(columns)} columns, "
          f"{len(sums)} sum commitments. No Lean proof follows from these checks.")
    if sample:
        list(totals(spec, examples.__getitem__))
        print("Three regenerated sums match for", SAMPLE)


def compile_all(repo, work, plan, names):
    lean_root = repo / "lean"
    def lake(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=lean_root, text=True).strip()
    lean = Path(lake("lean", "--print-prefix")) / "bin" / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    need("version 4.29.1" in version, version)
    search = [str((lean_root / x).resolve()) for x in lake("printenv", "LEAN_PATH").split(os.pathsep) if x]
    out = work / "out"
    out.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out)] + search))
    env.pop("PAIR_INVOICE_TMP", None)
    print(version, flush=True)
    for i, name in enumerate(names, 1):
        print(f"{i}/{len(names)} {name}", flush=True)
        with tempfile.TemporaryDirectory(dir=work) as scratch:
            local = env.copy()
            if name in plan["regenerate"]:
                def read(n):
                    b = (work / "columns" / n).read_bytes()
                    (Path(scratch) / n).write_bytes(b)
                    return b
                local["PAIR_INVOICE_TMP"] = scratch
                for fn, data in totals(plan["regenerate"][name], read):
                    (Path(scratch) / fn).write_bytes(data)
            cmd = [lean, "-j1", "--tstack=131072", "-o", str(out / (name + ".olean")), name + ".lean"]
            run = subprocess.run(cmd, cwd=work, env=local, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            with (work / "build.log").open("a", encoding="utf-8") as log:
                log.write(f"\n== {name} ==\n" + run.stdout)
            if run.returncode or "declaration uses 'sorry'" in run.stdout:
                raise SystemExit(f"Lean failed on {name}. See {work / 'build.log'}")
            if name == "PairOnly":
                print(run.stdout)
                axiom_check(run.stdout)
    print("PairOnly kernel rebuild and axiom check passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "unpack", "build"])
    parser.add_argument("--repo", type=Path, help="Thomson N=11 checkout with pinned Lean sources")
    parser.add_argument("--work", type=Path, help="A new, nonexistent directory for extracted inputs")
    parser.add_argument("--sample", action="store_true", help="Recreate three sums from four columns")
    args = parser.parse_args()
    ev = json.loads((HERE / "evidence" / "build.json").read_bytes())
    plan = json.loads(pinned(HERE / "manifest.json", ev["manifest_sha256"]))
    need(plan["root"] == "PairOnly" and ev["base"] == plan["base"], "wrong base or entry")
    need(plan["modules"]["PairOnly"]["source"] == ev["original_source_sha256"], "entry hash")
    axiom_check((HERE / "evidence" / "kernel.txt").read_text())
    names = order(plan)
    repo = args.repo.resolve() if args.repo else None
    if repo is not None:
        for name, h in plan["lean_base"].items():
            p = (repo / "lean" / name).resolve()
            need((repo / "lean") in p.parents, name)
            pinned(p, h)
        print("Pinned Lean project matches", plan["base"], flush=True)
    if args.action == "build" and not repo:
        parser.error("build needs --repo")
    work = None
    if args.action != "check":
        if not args.work:
            parser.error("choose a fresh --work directory")
        work = args.work.resolve()
        work.mkdir(parents=True, exist_ok=False)
    elif args.work:
        parser.error("check does not take --work")
    unpack(plan, work, args.sample)
    if args.action == "build":
        compile_all(repo, work, plan, names)


if __name__ == "__main__":
    main()
