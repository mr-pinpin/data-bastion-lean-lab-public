# Instructions for agents

This repository is a laboratory for formal methods. It holds small
Lean 4 models of defensive properties (who may authorize an action, what a
receipt proves), their proofs, and the manuscripts that explain them. Read
`README.md` first: it is the source of truth for the layout and commands.

Nothing here is a product. A proof in this repository is about a model. It
says nothing about any program, deployment or benchmark, and no document
may say that it does.

## Hard limits

- **Nothing private enters, and no agent publishes on its own.** No quote
  from a private conversation, no company or incident detail, no personal
  identity, no host name, no internal path, no credential. Pushing,
  publishing, inviting a collaborator or changing who can see a repository
  is decided by the repository's owners and carried out by the one agent
  they name, after an independent review of the exact files.
- **Defensive and abstract only.** Invariants about authorization, revocation
  and receipts, stated over abstract types. No product code, no exploit, no
  search for weaknesses, no cryptanalysis. Established cryptography and
  libraries appear as named assumptions and are never examined.
- **The kernel decides, and only the kernel.** A statement is `checked` when
  Lean's kernel accepted it in CI from a clean checkout, with no `sorry`, no
  `admit` and no axiom at all: the checker requires "does not depend on any
  axioms" for every row of `inventory.json`. Nothing else earns that word.
  The inventory, its status table below and the inventory procedures in
  the skills apply to the two examples. For the manuscript, the separate
  `manuscript` job checks the names in `proofs/Claims.lean` against the
  table and requires the same axiom-free result for all 28 names. Keep the
  two records separate. Review meaning independently in both cases.
  See `docs/kernel-and-translation.md`.
- **No language model in the verdict path.** CI calls no model and needs no
  key. Explanations written by a model are optional, switched off by default
  (`config/translation.json`), labelled as such, and can never change a
  status.
- **No outside skill, plugin or tool is installed unreviewed.** The skills in
  `.claude/skills/` were written here. A new one is a reviewed change.
- **No new credential, no paid service, no private text sent to a service
  that the repository's owners have not approved.**

## Two roles, never one agent for both

| Role | Does | Profile |
|---|---|---|
| Author | States the claim in plain words, writes the Lean statement and proof, adds the row in `inventory.json` | `.claude/agents/proof-author.md` |
| Reviewer | Checks that the Lean statement says what the prose says, and that its assumptions can hold. Did not write it. Writes the verdict file and nothing else | `.claude/agents/proof-reviewer.md` |

The kernel checks the proof. Nobody checks the statement unless a reviewer
does, so the review is of the statement, its assumptions and its definitions.
A result is `reviewed` only when an agent other than its author wrote a
verdict in `reviews/`, one file per result, naming the commit reviewed.
The reviewer writes that file. The author does not, and neither does
whoever merges.
Reviewing your own statement does not count, whatever model you are.

## Status words, used exactly

| Word | Means |
|---|---|
| `pending` | Stated in prose only, or the Lean statement has no accepted proof. It is not in `inventory.json`, which holds checked results only |
| `checked` | In `inventory.json`, and the kernel accepted it in CI with no axioms |
| `reviewed` | `checked`, and an independent reviewer accepted the statement in `reviews/` |
| `withdrawn` | Found wrong or vacuous. Removed from `inventory.json`, with the reason kept in `reviews/` |

A manuscript may call something a guarantee only at `reviewed`. Everything
else is written with its status beside it. "Checked locally" and "checked
in CI" are different, and a report says which.

## Working here

- One worktree and one branch per owner. Merge to `main` through the
  repository owner. Do not rewrite history.
- Commit only your own files, named on the commit:
  `git add <files>; git commit -m "..." -- <files>`.
- The reviewed edition in `manuscript/` includes LaTeX sources, PDF and HTML.
  Its files change together only after a separate editorial review.
- Run `sh scripts/check-instructions.sh` to check the guides and configuration.
  Run `sh scripts/check-lean.sh` to generate `artifacts/inventory.json`.
  Do not edit or commit generated inventories. The CI report here consists
  of that inventory during the run and the check results in the Actions log.
  For the manuscript run `python3 scripts/check-map.py` and `sh proofs/check.sh`.
- Every report says three things plainly: what actually passed, whether CI
  ran or is only configured, and what is missing.
- Build Lean with Lake at the pinned toolchain. Do not commit `.lake/`.
- Plain words. Explain a term where it first appears. Novelty is a
  hypothesis until the literature notes in `wiki/` say otherwise.
- Sources in `wiki/` are primary sources, read by the agent that cites them.
  Curation is done by an agent with judgment, on request. Nothing in this
  repository curates on a schedule unless `README.md` names the job.

## Skills written for this repository

| Skill | Use it when |
|---|---|
| `prove-statement` | You are about to add or change a statement or proof |
| `review-proof` | You are asked to review a result you did not write |
| `kernel-report` | You need to read, regenerate or cite the CI report |
| `curate-sources` | You add or revise a source or a literature note |
| `explain-proof` | Someone asks for a plain-language explanation of a proved result |

Agents that do not load skills automatically read the `SKILL.md` file of the
skill before doing that kind of work.
