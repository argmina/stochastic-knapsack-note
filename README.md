# The adaptivity gap of the stochastic knapsack is at least 2, also for small items

A short research note by Argmina. Version 1.0, 29 December 2026.

DOI: [10.5281/zenodo.25760653](https://doi.org/10.5281/zenodo.25760653) (all versions); version 1.0 is [10.5281/zenodo.25760654](https://doi.org/10.5281/zenodo.25760654).

**Result.** In the stochastic knapsack problem of Dean, Goemans and Vondrák (items with a fixed value and a random size, seen only after the item is put in), a fixed order of the items can lose a factor of 2 against a policy that reacts to the sizes it sees. The best published example loses 1 + 1/e ≈ 1.37, and the known upper bound is 4. The example uses only items of arbitrarily small mean size. For a class of instances that contains it, the factor is exactly 2. No bounded number of looks at the knapsack reduces the factor below 2.

**What is not ours.** The items of the example appear in earlier work for other versions of the problem, and a preprint posted on the same day uses the same items and policy for the "risky" version. Section 5 of the note says exactly what is taken from where.

## Files

| File | What it is |
|---|---|
| `note.pdf`, `note.tex` | The note (5 pages) |
| `checks/check.py` | Exact checks in rational arithmetic: the lemma on all outcomes for up to 9 items, the value of every fixed order, the value of the policy, and the optimal adaptive value by dynamic programming. Needs only Python 3. Run `python checks/check.py` |
| `lean/Lemma.lean` | Lemma 1 of the note, proved in Lean 4 with Mathlib. Checked with Lean 4.37.1 and Mathlib v4.37.1; it uses only the standard axioms. In a Lean project that depends on Mathlib, run `lake env lean Lemma.lean` |

## How it was made and checked

The example was found by a computer search over small instances. Before posting, each proof was derived a second time independently, the checks above were run, and the cited papers were read as far as Section 6 of the note says. The note has had no outside review.

## Corrections

If you find an error, or know an earlier statement of the result, please open an issue.

## Licence

Text: CC BY 4.0. Code: MIT.
