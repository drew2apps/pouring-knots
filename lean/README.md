# Lean proofs

Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Build with `lake exe cache get`, then `lake build`.

## Definitions

They are in [`PouringKnots/Basic.lean`](PouringKnots/Basic.lean), which takes about a hundred lines and is the file to read first.

| Lean (namespace `PouringKnots.ClosedCurve`) | meaning |
|---|---|
| `ClosedCurve` | a continuous closed curve in space without self-intersection |
| `SameKnot` | an ambient isotopy carries one curve to the other |
| `IsPosition` | the height is strictly monotone on finitely many pieces, and critical points have different heights |
| `linked` | the linked thick levels |
| `Pouring k` | the curve consists of `k` monotone pieces in `k` separate layers of height, joined by vertical segments |
| `pourNumber`, `bridgeNumber`, `trunk` | the invariants of the paper |

## From the paper to Lean

| paper | Lean |
|---|---|
| **Theorem A**: the pour number is the least value of 2M − r | `pourNumber_eq_linkedCount` |
| lower half: k ≥ 2M − r | `Pouring.two_mul_highs_le`, `linkedCount_le_pourNumber` |
| upper half: 2M − r pours are enough | `IsPosition.canPour` |
| **Theorem B(1)**, for b ≥ 2: b + 1 ≤ p ≤ 2b − 1, and p = 3 exactly for b = 2 | `pourNumber_bounds`, `pourNumber_eq_three_iff` |
| Theorem B(2), first step: a level between two pours has two points | `Pouring.level_eq_two`, `exists_bottlenecks` |
| **Theorem B(3)**: p ≥ trunk − 1 | `trunk_le`, `trunk_le_pourNumber_add_one` |
| Theorem C(1), with Ozawa's theorem trunk = 2b as a hypothesis | `pourNumber_eq_of_trunk` |

The theorems about knots assume that the knot has a position. This is equivalent to the knot having a pouring at all
(`exists_canPour_iff`).

## Files

| file in `PouringKnots/` | content |
|---|---|
| `Basic.lean` | The definitions. |
| `Bounds.lean`, `Joints.lean`, `Knots.lean` | The lower bounds: counting lows, highs and points at a level of a curve with `k` pours. |
| `Family.lean` | Continuous families of homeomorphisms, and `exists_track`: finitely many strands that do not meet can be straightened. |
| `Moves.lean`, `Sink.lean` | Motions of space, and `exists_sink`: a low can be pushed below the critical point under it. |
| `NormalForm.lean` | A position consists of strands that go up and down in turn. |
| `Pours.lean`, `Upper.lean` | From a position to pours, and Theorem A. |
| `Example.lean` | An explicit curve with two pours. The hypotheses can be met, and the bound for the number of highs is sharp. |
| `Audit.lean` | The build fails if a theorem uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. |

## Not formalised

- The passage between layouts of knot diagrams and curves with pours (Section 6 of the paper).
- That the knots with bridge number at least two are the non-trivial ones, and that a knot has a position exactly if it is tame.
- Connected sums (Theorem B(2) and Proposition 3.1).
- Ozawa's theorem on the trunk of meridionally small knots, and pretzel knots (Theorem C).

## Statements that must fail

The files in `rejected/` state false variants of the theorems, with proofs that imitate the real ones.
`sh check_rejected.sh` confirms that Lean rejects each of them.
