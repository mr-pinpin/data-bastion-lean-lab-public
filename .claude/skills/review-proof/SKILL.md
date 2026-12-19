---
name: review-proof
description: Independently review a Lean result in the formal lab that you did not write. Use when asked to review, accept or check a statement, a model, an inventory row or a manuscript claim about a proof.
---

# Review a proof you did not write

First check: did you write any of it? If yes, decline and say who should
review instead. An author's second look is not a review.

The kernel checked the proof. You check what it cannot.

## Checklist, in this order

1. **Rebuild from clean.** Run `sh scripts/check-lean.sh` in a clean
   checkout of the commit under review. Record the command and the result.
   If you could not run it, your verdict says "not rebuilt".
2. **Statement against prose.** Read the plain claim, then the Lean
   statement, slowly. Write the Lean statement back in your own words and
   compare. Typical gaps: "for all" where "exists" was meant, a conclusion
   about the model's record where the prose speaks of the effect, an
   implication whose premise is never true.
3. **Assumptions can hold.** Find or build a concrete instance satisfying
   every hypothesis. No instance, no acceptance: the theorem may be vacuous.
4. **Definitions are not hollow.** Open each definition the statement uses.
   Look for `True`, empty types, constant functions, a predicate that
   ignores the thing it is about.
5. **Axioms.** The checker prints "does not depend on any axioms" for the
   theorem. Approving any axiom would be a change to the checker, reviewed
   by itself.
6. **Forbidden shortcuts.** The checker refuses `sorry`, `admit`, `axiom`,
   `native_decide`, `unsafe` and the rest of its list. It also refuses a
   theorem with no inventory row, a row with no theorem, and a Lean file
   outside its list. So look at what the commit under review changed in the
   checker itself: a shorter list of forbidden words or a longer list of
   files is a change to review before anything else.
7. **Claims downstream.** Every sentence in `manuscript/` and every
   inventory row about this result says no more than the statement does.
   "Proved for the model" never becomes "the system guarantees".

## Verdict

You write it yourself, as one new file in `reviews/` named after the
result. It is the only file you create, and you change no other:

- `accept`, with the commit, the command you ran and its result; or
- `return`, with each finding as: file and line, what is wrong, and a
  concrete counter-example, instance or question.

Do not repair the proof yourself: a reviewer who edits becomes an author.
Do not soften a finding because the build is green.
