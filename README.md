# Pouring knots

[![CI](https://github.com/drew2apps/pouring-knots/actions/workflows/ci.yml/badge.svg)](https://github.com/drew2apps/pouring-knots/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25586624.svg)](https://doi.org/10.5281/zenodo.25586624)

Lean proofs and programs for the paper

> Drew Carlson, **How many pours does a knot need?**, 2026. [PDF](paper/pouring-knots.pdf)

A thread of honey that falls on a plate always lands on top of what is already there, so one pour never makes a knot. How
many pours, laid on top of one another and joined at their ends, does a given knot need?

![The trefoil in three pours](paper/figures/trefoil_pours.png)

The answer is the least value of 2M − r over all positions of the knot in space. Here M is the number of high points, and
r counts the levels that are crossed by a strand going straight from a low point to a high point. For a non-trivial knot
with bridge number b this gives:

| knot | pours needed |
|---|---|
| every such knot | at least b + 1, at most 2b − 1 |
| two-bridge knots, such as the trefoil | 3 |
| sum of b − 1 two-bridge knots, and no other knot | b + 1 |
| pretzel knot with b ≥ 3 columns of at least two crossings each | b + 2 |
| torus knot, or any other meridionally small knot | 2b − 1 |

## What supports what

| statement in the paper | support | where |
|---|---|---|
| Theorem A: the formula 2M − r | proof in the paper, checked in Lean | `lean/` |
| Theorem B(1): the bounds b + 1 and 2b − 1 | proof in the paper, checked in Lean for b ≥ 2 | `lean/` |
| Theorem B(2): when b + 1 pours are enough | proof in the paper; its first step is checked in Lean | `paper/`, `lean/` |
| Theorem B(3): the bound from Ozawa's trunk | proof in the paper, checked in Lean | `lean/` |
| Theorem C(1): meridionally small knots | proof in the paper from a theorem of Ozawa, which is a hypothesis in Lean | `paper/`, `lean/` |
| Theorem C(2): pretzel knots | proof in the paper; not in Lean | `paper/` |
| Section 5: small diagrams and explicit layouts | computation; not used in any proof | `checks/` |

In Lean, pours are described as curves in space instead of arcs of a diagram. Section 6 of the paper explains why this gives
the same number.

## Contents

```
paper/    source and PDF of the paper; figures/make_figures.py draws the figures
lean/     the Lean 4 proofs (a Lake project)
checks/   programs that look for counterexamples, and their results
```

## Checking the results

**Lean proofs** (needs [elan](https://github.com/leanprover/elan); the versions of Lean and Mathlib are pinned)

```sh
cd lean
lake exe cache get      # compiled Mathlib
lake build              # builds everything; fails if a theorem uses a non-standard axiom
sh check_rejected.sh    # false variants of the theorems must be rejected
```

The main theorem is `pourNumber_eq_linkedCount` in the namespace `PouringKnots.ClosedCurve`. The definitions that it rests
on are in one short file, [`lean/PouringKnots/Basic.lean`](lean/PouringKnots/Basic.lean). See
[`lean/README.md`](lean/README.md) for the correspondence with the paper.

**Computer checks and figures** (Python 3.9 or later, a C compiler, and the packages in `requirements.txt`; a few seconds each)

```sh
pip install -r requirements.txt
python3 checks/small_knots.py       # all layouts of 1586 diagrams of knots with at most 10 crossings in the tables
python3 checks/pretzel_layouts.py   # layouts of five pretzel knots with six pours, identified with SnapPy
python3 paper/figures/make_figures.py
```

The recorded outputs are in `checks/results/`. The paper itself compiles with `pdflatex pouring-knots.tex`, run twice in `paper/`.

All of this runs on every push (`.github/workflows/ci.yml`).

## Citation

Please cite the paper and the archived version of this repository; see [`CITATION.cff`](CITATION.cff).

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`). The paper and its figures: CC BY 4.0 (`paper/LICENSE`).

AI tools were used in preparing the paper and this repository, as described in the appendix of the paper. Questions and
corrections are welcome as [issues](https://github.com/drew2apps/pouring-knots/issues).
