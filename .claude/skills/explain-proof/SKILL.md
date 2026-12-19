---
name: explain-proof
description: Write a plain-language explanation of a result in the formal lab. Optional and off by default. Use only when someone asks for an explanation of a proved statement, never to decide or report a status.
---

# Explain a proof in plain language

An explanation written by a language model is a translation. It can be
wrong while the proof is right, and it can sound right about a statement
that says something else. It never decides anything.

## Before you start

Read `config/translation.json`. If `"enabled"` is `false`, which is the
default, you may explain a result in conversation when asked, and you do
not write any explanation into the repository. If it is `true`, follow the
rest of this page.

## Rules

- **Translate the statement, then the idea of the proof.** Start from the
  `statement` field in `inventory.json`, not from memory or the manuscript.
- **Label it.** Every explanation carries, at its head:
  `Explanation written by a language model. Not checked by Lean. The status
  of this result is in the kernel report.`
- **Keep it apart.** Explanations live only where `config/translation.json`
  says (`output_dir`). Never inside the generated report, never in the
  inventory.
- **No status words of your own.** Quote the status from the report with
  its commit. Do not write "proved" on your own authority.
- **Stay inside the session.** Use only the model already running this
  session. Do not call another service, do not add a key, do not send any
  file elsewhere. No approved outside route exists today.
- **A reviewer reads it** against the Lean statement before a manuscript
  uses it.
