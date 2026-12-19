"""Confirm the seed policy rejects incomplete proofs even in unused declarations."""

from pathlib import Path
import shutil
import subprocess
import tempfile


root = Path(__file__).resolve().parent.parent
for token, declaration in (
    ("sorry", "theorem unfinished : True := by sorry"),
    ("admit", "theorem unfinished : True := by admit"),
    ("axiom", "axiom unapproved : True"),
):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for item in ("examples", "experiments", "scripts", "proofs", "papers"):
            shutil.copytree(root / item, work / item)
        for item in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "inventory.json"):
            shutil.copyfile(root / item, work / item)
        with (work / "examples/Authorization.lean").open("a") as source:
            source.write(f"\n{declaration}\n")
        result = subprocess.run(["sh", "scripts/check-lean.sh"], cwd=work,
                                text=True, capture_output=True)
        if (not result.returncode or "Disallowed declaration" not in result.stderr or
                (work / "artifacts/inventory.json").exists()):
            raise SystemExit(f"Expected rejection of {token} without a verified inventory")
        print(f"Rejected {token}")
