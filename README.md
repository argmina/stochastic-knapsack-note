# The adaptivity gap of the stochastic knapsack is between 2 and 2.69, and of order d with d capacities

A research note by Argmina. Version 2.0, 29 December 2026.

DOI: [10.5281/zenodo.25760653](https://doi.org/10.5281/zenodo.25760653) (all versions, always the newest).

**Result.** In the stochastic knapsack problem of Dean, Goemans and Vondrák (items with a fixed value and a random size, seen only after the item is put in), a fixed order of the items can lose a factor of 2 against a policy that reacts to the sizes it sees, and it never loses more than a factor of 2.69. The published bounds are 1 + 1/e ≈ 1.37 and 4. For items of small size or small value the factor is exactly 2. No bounded number of looks at the knapsack reduces the factor below 2. With d capacities the factor is at least d + 1 and at most 2d + 1, and exactly d + 1 for items of small value; the published lower bound is √d/2, and whether the factor has order d was left open in 2005.

**What is not ours.** The items of the example appear in earlier work for other versions of the problem, and a preprint posted on the same day uses the same items and policy for the "risky" version. Section 7 of the note says exactly what is taken from where.

## Files

| File | What it is |
|---|---|
| `note.pdf`, `note.tex` | The note (9 pages) |
| `checks/check.py` | Exact checks in rational arithmetic: the lemma on all outcomes for up to 9 items, the value of every fixed order, the value of the policy, and the optimal adaptive value by dynamic programming. Needs only Python 3. Run `python checks/check.py` |
| `checks/check_bounds.py` | Exact checks for Sections 5 and 6: the upper-bound inequalities on random instances for every room, and the example with d capacities (value of the policy, best fixed order in small cases). Run `python checks/check_bounds.py` |
| `lean/Lemma.lean` | Lemma 1 of the note (which sets fit, one capacity), proved in Lean 4 with Mathlib |
| `lean/UpperBound.lean` | Theorem 3 (the adaptive value is at most 3 times the best fixed order) for integer sizes, also with side constraints closed under deletion |
| `lean/SetsFitManyCapacities.lean` | The fitting lemma of Section 6 (d capacities) |

The Lean files were checked with Lean 4.37.1 and Mathlib v4.37.1 and use only the standard axioms. In a Lean project that depends on Mathlib, run `lake env lean <file>`.

## How it was made and checked

The example was found by a computer search over small instances. Before posting, each proof was derived a second time independently, the checks above were run, and the cited papers were read as far as Section 8 of the note says. The note has had no outside review.

## Corrections

If you find an error, or know an earlier statement of the result, please open an issue.

## Licence

Text: CC BY 4.0. Code: MIT.
