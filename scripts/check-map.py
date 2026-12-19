"""Check the names in the three published tables. Meaning needs independent review."""
from pathlib import Path
import re

tex = Path("manuscript/source/sections/claims.tex").read_text(encoding="utf-8")
page = Path("proofs/README.md").read_text(encoding="utf-8")
claims = Path("proofs/Claims.lean").read_text(encoding="utf-8")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


# Also reject explicit axioms that no cited theorem uses. The Lean
# dependency check in check.sh is independent of this source filter.
for source in Path("proofs").glob("*.lean"):
    text = source.read_text(encoding="utf-8").replace("#print axioms ", "")
    require(not re.search(r"\b(?:axiom|constant|sorry|native_decide|unsafe)\b", text),
            f"Disallowed declaration or shortcut in {source}")


rows = []
for line in tex.splitlines():
    if " & " not in line or line.startswith(("Ejemplo &", "Caso &")):
        continue
    label, description = line.split(" & ", 1)
    label = re.sub(r"^\\ref\{[^}]+\} ", "", label)
    names = re.findall(r"\\texttt\{([^}]+)\}", description.replace(r"\_", "_"))
    rows.append((label, names))

table = page.split("| Fila del manuscrito |", 1)[1].split("\n\n", 1)[0]
mapped = table.splitlines()[2:]
require(len(rows) == len(mapped) == 26, "Expected 26 rows including pending items")
for (label, names), line in zip(rows, mapped):
    title, references, modules = (s.strip() for s in line.strip("|").split("|"))
    require(title.split(", ", 1)[-1] == label, f"Different row: {label}")
    require(re.findall(r"`([^`]+)`", references) == names, f"Check names: {label}")
    expected = {name.split(".")[0] + ".lean" for name in names}
    require(set(re.findall(r"`([^`]+)`", modules)) == expected, f"Check files: {label}")
    if not names:
        require("pendiente" in references and modules == "—", f"Check status: {label}")

cited = {name for _, names in rows for name in names}
listed = re.findall(r"^#print axioms (\S+)$", claims, re.MULTILINE)
require(len(cited) == len(listed) == 28 and cited == set(listed), "Check Claims.lean")
require(sum(not names for _, names in rows) == 7, "Expected seven pending rows")
print("26 manuscript rows matched, 7 without a theorem, 28 distinct names")
