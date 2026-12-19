#!/bin/sh
# From the repository root: sh papers/check.sh
set -eu
cd "$(dirname "$0")/.."
python3 - <<'PY'
import os, re, shutil, subprocess, tempfile
from pathlib import Path

pin = Path("lean-toolchain").read_text().strip().split(":v")[-1]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
if f"version {pin}," not in version:
    raise SystemExit(f"expected Lean {pin}")
models = Path("papers/modules.txt").read_text().split()
if len(models) != 33 or len(set(models)) != len(models) or not all(
        re.fullmatch(r"[A-Za-z]+", m) for m in models):
    raise SystemExit("invalid module list")
roots = [Path("papers") / (m + ".lean") for m in models]
if set(roots) != set(Path("papers").rglob("*.lean")):
    raise SystemExit("unexpected or missing paper module")
roots.append(Path("proofs/Cut.lean"))
paths = {p.stem: p for p in [*roots, *Path("proofs").glob("*.lean")]}

with tempfile.TemporaryDirectory(prefix="papers-lean-") as temp:
    work = Path(temp).resolve()
    for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(file, work/file)
    env = dict(os.environ, LEAN_PATH=str(work))
    def lean(*args):
        p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", *args], cwd=work,
                           env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True)
        if p.returncode or " depends on axioms:" in p.stdout:
            raise SystemExit(p.stdout or f"Lean failed {args}")
        return p.stdout.splitlines()

    built, active = [], set()
    def build(module):
        if module in built:
            return
        if module in active:
            raise SystemExit(f"cyclic import {module}")
        active.add(module)
        src = paths[module]
        shutil.copyfile(src, work/src.name)
        for line in (work/src.name).read_text().splitlines():
            if line.startswith("import "):
                for dep in line.partition("--")[0].split()[1:]:
                    if dep in paths:
                        build(dep)
        print("BUILD", src, flush=True)
        lean("-o", module+".olean", src.name)
        built.append(module)
        active.remove(module)

    for root in roots:
        build(root.stem)
    if len(built) != 39:
        raise SystemExit("expected 33 paper modules and 6 manuscript modules")

    # Enumerate named source theorems from the compiled modules. Lean creates
    # additional internal declarations without a source range. Private helpers
    # use their internal names and the same collectAxioms API as #print axioms.
    imports = "".join(f"import {m}\n" for m in built)
    names = ", ".join(f'"{m}"' for m in built)
    (work/"Inventory.lean").write_text("import Lean\n" + imports + """
open Lean
run_cmd do
  let env ← getEnv
  let modules : List String := [""" + names + """]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains m.toString then
      for c in data.constants do
        if let .axiomInfo a := c then
          throwError "local axiom {a.name}"
        if let .thmInfo t := c then
          if (← findDeclarationRanges? t.name).isSome then
            let deps ← collectAxioms t.name
            if !deps.isEmpty then
              throwError "{t.name} depends on {deps}"
            IO.println s!"{m} {t.name}"
""")
    inventory = {m: [] for m in built}
    for row in lean("Inventory.lean"):
        module, name = row.split()
        inventory[module].append(name)
    public, helpers = [], []
    for module, declarations in inventory.items():
        if not declarations:
            raise SystemExit(f"empty theorem inventory for {module}")
        for name in sorted(declarations):
            (helpers if name.startswith("_private.") else public).append(name)
        print("THEOREMS", module, len(declarations))
    if (len(public), len(helpers)) != (409, 41):
        raise SystemExit("theorem inventory changed, review the module list and results")
    (work/"Axioms.lean").write_text(imports + "".join(
        f"#print axioms {n}\n" for n in public))
    lines = lean("Axioms.lean")
    if not public or sorted(lines) != sorted(
            f"'{n}' does not depend on any axioms" for n in public):
        raise SystemExit("unexpected or incomplete #print axioms output\n"+"\n".join(lines))
    for line in lines:
        print(line)
    for name in helpers:
        print(f"'{name}' does not depend on any axioms (collectAxioms)")
    print(f"Checked {len(built)} modules, {len(public)} exported theorems, "
          f"{len(helpers)} private helpers.", flush=True)

PY
