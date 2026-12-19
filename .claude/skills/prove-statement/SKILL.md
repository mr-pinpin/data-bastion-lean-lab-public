---
name: prove-statement
description: Add or change a Lean statement or proof in the formal lab. Use before writing any theorem, definition or model here, and before changing the status of an inventory row.
---

# Prove a statement

A proof checked by the kernel is only as good as the statement. Most of the
care goes into the statement.

## Steps

1. **Claim in plain words first.** One or two sentences, each assumption
   named. Put it in the doc comment above the theorem.
2. **Two examples.** Give a witness that satisfies the hypotheses and
   conclusion. Add a counterexample to an unjustified stronger claim,
   consistent with the theorem. Encode both as small Lean examples
   when possible.
3. **State it** over abstract types. No product names, no real identifiers.
   Standard cryptography is a named hypothesis (for instance "signatures
   cannot be forged" as a `structure` field or a section variable), never
   an `axiom` and never something to prove.
4. **Prove it** with ordinary tactics. The checker refuses a file that
   contains `sorry`, `admit`, `axiom`, `constant`, `opaque`, `unsafe`,
   `partial`, `native_decide`, `macro`, `elab`, `run_cmd`, `set_option`,
   `import` or a `#` command. Do not work around that list.
5. **Inventory row** in `inventory.json`, before you run the checker:
   `name`, `file`, `statement`, `guarantee` in plain words, `assumptions`,
   `status`, `axioms` (empty), and `limits`, which says what the result
   does not show. Rows follow the order of the theorems in the files. A
   weakened statement says in `limits` what was dropped.
6. **Run the checker**: `sh scripts/check-lean.sh` from the repository root.
   It builds the files, then asks Lean whether your already proved theorem
   has exactly the proposition written in its row, and prints its axioms.
   It does not repeat your proof from the row. It refuses a theorem with no
   row, a row with no theorem, and a Lean file it does not know: adding a
   file is a reviewed change to the checker's list. It must print "does not
   depend on any axioms". No axiom is approved here, Lean's own included.
7. **Hand over for review.** Name what you are least sure the statement
   captures. You never write the review file for your own result.

## If the proof does not go through

Keep the proposition as a `def` with no theorem, since every theorem
needs a row and every row needs a proof. Leave it out of `inventory.json`
and list it as `pending` in the manuscript with what blocked you. A known gap written down is worth more than a green build
that hides it.

## Say in your report

What built, the exact command, whether you ran it locally or CI did, the
axioms printed, and what is still `pending`.
