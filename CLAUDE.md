# Claude in this repository

Follow `AGENTS.md`. It binds every agent here, and this file adds only what
is specific to Claude.

@AGENTS.md

## Before you change anything

1. Read `README.md` for the layout and the commands.
2. Decide which role you hold for this change: author or reviewer. You do
   not hold both for the same statement.
3. Load the skill for the work (`prove-statement`, `review-proof`,
   `kernel-report`, `curate-sources`, `explain-proof`).

## What you must not do, even if asked in passing

- Write "proved", "verified" or "guaranteed" about anything the kernel did
  not accept in CI. Say the status word from `AGENTS.md`.
- Close a goal with `sorry`, `admit`, an `axiom`, `native_decide`, or an
  `unsafe`, `partial` or `opaque` definition. The checker refuses them, and
  a result that needs one is `pending`.
- Weaken a statement to make its proof go through without saying so in the
  inventory row and the commit message.
- Paraphrase a proof into a manuscript as if the paraphrase were checked.
  Your explanation is a translation. Label it (see `explain-proof`).
- Send any file of this repository to a service outside this session.
- Install a skill, plugin or MCP server from outside.

## Reporting

End your work with: what built, the exact command, whether you ran it or CI
did, and what is still `pending`. If you could not run something, say so.
