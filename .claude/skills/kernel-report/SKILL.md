---
name: kernel-report
description: Read the verified proof inventory and report the scope of the two Lean examples for a specific revision.
---

# Read a verification result

1. Identify the commit. With the pinned Lean toolchain, run `sh scripts/check-lean.sh` in a clean checkout. Check the exit code and both axiom lines. If the run failed, state which step failed and stop interpreting its outputs.
2. Compare `inventory.json` to `artifacts/inventory.json`. For each entry, read its formal proposition, assumptions, limits and axiom list. Confirm the proof has the stated type in the checker and identify any stronger claim in the prose.
3. Distinguish a local run from a completed run of Actions for the same commit. Report the commands actually executed, their results and open questions. An entry in the source inventory alone cannot establish a successful run.
4. The separate manuscript discusses a wider model. Do not use this checker to certify that document, an implementation or a deployment.
