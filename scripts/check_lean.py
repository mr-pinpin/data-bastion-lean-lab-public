"""Check the two seed modules in an isolated Lake build, then emit the inventory."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


PIN = "leanprover/lean4:v4.24.0"
MODULES = {
    "examples/Authorization.lean": "Authorization",
    "experiments/Receipts.lean": "Receipts",
}
OUTPUT = Path("artifacts/inventory.json")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check():
    OUTPUT.unlink(missing_ok=True)
    inventory = Path("inventory.json").read_bytes()
    data = json.loads(inventory)
    require(data["toolchain"] == Path("lean-toolchain").read_text().strip() == PIN,
            "Unexpected Lean toolchain")
    sources = {p.as_posix() for p in Path(".").rglob("*.lean")
               if p.parts[0] not in {".git", ".lake", "artifacts"}}
    # These eight files have their own CI job. Keep the full source list closed.
    manuscript = {f"proofs/{name}.lean" for name in (
        "AuthorityIsolated", "Claims", "Cut", "DomainLoss", "Oracle",
        "Provenance", "Renewal", "Worker",
    )}
    papers = {f"papers/{name}.lean" for name in Path("papers/modules.txt").read_text().split()}
    require(sources == set(MODULES) | manuscript | papers, "Review any change to the set of Lean sources")
    declarations = []
    for file, module in MODULES.items():
        source = Path(file).read_text(encoding="utf-8")
        # Deliberately conservative for the small, reviewed seed language.
        # The dependency check below is independent of the text filter.
        banned = (r"\b(?:sorry|admit|axiom|axioms|constant|opaque|unsafe|partial|"
                  r"native_decide|macro|elab|run_cmd|set_option|import)\b|#")
        require(not re.search(banned, source),
                f"Disallowed declaration or proof shortcut in {file}")
        names = re.findall(r"(?m)^theorem\s+([a-zA-Z][a-zA-Z0-9_]*)\b", source)
        require(names and len(names) == len(re.findall(r"\b(?:theorem|lemma)\b", source)),
                f"Use named theorems at the start of a line in {file}")
        declarations.extend((file, f"{module}.{n}") for n in names)

    rows = data["proofs"]
    require([(row["file"], row["name"]) for row in rows] == declarations,
            "Proof inventory must match declarations in module order")
    audit = [f"import {module}" for module in MODULES.values()]
    expected = []
    for row in rows:
        name, statement = row["name"], row["statement"]
        require(all(isinstance(row[k], str) and row[k].strip()
                    for k in ("statement", "guarantee", "assumptions", "limits")),
                f"Missing statement or explanation for {name}")
        require(row["status"] == "checked" and row["axioms"] == [],
                f"No axioms approved for {name}")
        require(re.fullmatch(r"[\w .,:()∀→∧<≤=]+", statement) and
                not re.search(r"\b(?:sorry|admit|axiom)\b", statement),
                f"Expected a single proposition for {name}")
        # Lean checks that the listed theorem inhabits the listed proposition.
        audit.extend([f"example : {statement} := {name}", f"#print axioms {name}"])
        expected.append(f"'{name}' does not depend on any axioms")

    with tempfile.TemporaryDirectory(prefix="lean-lab-") as tmp:
        root = Path(tmp)
        for file in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", *MODULES]:
            (root / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, root / file)
        version = subprocess.check_output(["lake", "env", "lean", "--version"],
                                          cwd=root, text=True)
        require("version 4.24.0," in version, "Lean 4.24.0 required")
        print(version.strip(), flush=True)
        subprocess.run(["lake", "build", *MODULES.values()], cwd=root, check=True)
        (root / "Audit.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "Audit.lean"], cwd=root, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8")
        print(result.stdout, end="")
        require(result.returncode == 0 and result.stdout.splitlines() == expected,
                "Lean rejected a statement or did not confirm an empty axiom set")

    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as tmp:
        tmp.write(inventory)
    Path(tmp.name).replace(OUTPUT)
    print(f"Verified {len(rows)} proofs. Inventory saved to {OUTPUT}")


if __name__ == "__main__":
    check()
