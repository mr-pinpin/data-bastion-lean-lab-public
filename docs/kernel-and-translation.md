# The kernel's verdict and a model's translation

Two different things can be said about a result in this repository. They
are produced by different means and are kept in different places.

| | The verdict | A translation |
|---|---|---|
| What it is | Lean's kernel accepted the proof of this exact statement | A plain-language account of what the statement and proof say |
| Who produces it | The checker script, run by CI from a clean checkout | A person, or a language model when someone asks |
| Can it be wrong | Only if Lean or the checker is wrong, or the statement does not mean what we think | Yes, in the ordinary way |
| Same input, same output | Yes | No |
| Where it lives | The Actions log for both jobs and the matching inventories for the two examples | `manuscript/`, written by hand. Model-written explanations only under `manuscript/explanations/`, each with its label |
| What it may change | The status of a result | Nothing |

## What the verdict path may use

The `check` job runs the pinned Lean toolchain, Lake and
`sh scripts/check-lean.sh`. A successful run produces a local inventory in
`artifacts/inventory.json` and prints the axiom dependencies. CI compares
that inventory with the version in Git and tests three rejected changes.
The Actions log records the outcome. The published manuscript has its own
editorial process. Its PDF and HTML are outside this check.

In a separate checkout, the `manuscript` job compares the manuscript rows
with the map and the names in `proofs/Claims.lean`. It runs `sh proofs/check.sh`
and requires an axiom-free result by name for all 28 cited theorems.
The 26 other theorems compile without a separate axiom requirement.
This job does not write an inventory or decide whether the prose is accurate.

The inventory author supplies the prose in each inventory entry. Lean checks the type
of the theorem. An independent reviewer must check the prose.
The verdict requires no external language model, provider key or paid service.

## What the verdict does not cover

That the Lean statement means what the prose says. That is the reviewer's
work (`review-proof`), and it is why a result is called a guarantee only at
status `reviewed`. The verdict also says nothing about any program: a proof
here is about a model.

## The optional translation, switched off

`config/translation.json` has `"enabled": false`. In that state:

- Do not commit explanations written by a model.
- The Lean proof checker does not use the translation settings.

`scripts/check-instructions.sh` checks text patterns. If the switch is on,
it flags an explicitly empty list of approved services. It scans workflows
for a fixed list of words and checks the reviewer profile for specific
instructions. It cannot validate service approvals, enforce file permissions
or establish the absence of model calls. Review the actual workflow and
its dependencies independently.

Turning it on is a reviewed commit that changes the switch and names the
route. Today no route outside the working session is approved: no new
credential, no paid service, and no file of this repository sent to an
outside service. Until the repository's owners approve one, the integration stays
documented and off. The rules for writing an explanation when it is on are
in the `explain-proof` skill.

## How to tell them apart on the page

A sentence backed by the verdict names the result and its status, for
example "`Authorization.authorizedOnly`, checked". A translation carries the label
from `config/translation.json` at its head. A sentence with neither is the
author's own prose and claims nothing about a proof.
