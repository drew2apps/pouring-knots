import Mathlib

/-!
# Pouring knots: definitions

A closed curve in space is a continuous map from the line to `ℝ² × ℝ` of period `1` that is injective on a period.
The last coordinate is the height.
-/

namespace PouringKnots

open Set Filter Topology

/-- Space: a point of the plane, and a height. -/
abbrev Space := (ℝ × ℝ) × ℝ

/-- A simple closed curve in space, as a map of period `1`. -/
structure ClosedCurve where
  toFun : ℝ → Space
  continuous_toFun : Continuous toFun
  periodic : Function.Periodic toFun 1
  injOn : InjOn toFun (Ico 0 1)

namespace ClosedCurve

variable (K : ClosedCurve)

/-- The height along the curve. -/
def height (t : ℝ) : ℝ := (K.toFun t).2

/-- The highs: local maxima of the height, one parameter in `[0,1)` for each. -/
def highs : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax K.height t}

/-- The lows: local minima of the height. -/
def lows : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ IsLocalMin K.height t}

/-- The points of the curve at height `z`. -/
def level (z : ℝ) : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ K.height t = z}

/-- The positions that are allowed: the curve consists of finitely many pieces on which the height is strictly
monotone, and different critical points have different heights. -/
structure IsPosition : Prop where
  pieces : ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧ ∀ i < n, t i < t (i + 1) ∧
    (StrictMonoOn K.height (Icc (t i) (t (i + 1))) ∨ StrictAntiOn K.height (Icc (t i) (t (i + 1))))
  heights : InjOn K.height (K.highs ∪ K.lows)

/-- There is a thick level between the heights `u` and `v`: a low at height `u`, a high at height `v`, and no critical
point at a height in between. -/
def IsThick (u v : ℝ) : Prop :=
  u < v ∧ u ∈ K.height '' K.lows ∧ v ∈ K.height '' K.highs ∧
    ∀ x ∈ K.highs ∪ K.lows, ¬ (u < K.height x ∧ K.height x < v)

/-- The linked thick levels. Some strand goes straight from a low `s` to a high `t`, where `s` is in the run of lows just
below the level (there is no high from the height of `s` up to `u`) and `t` is in the run of highs just above it. -/
def linked : Set (ℝ × ℝ) := {p | K.IsThick p.1 p.2 ∧ ∃ s t : ℝ, IsLocalMin K.height s ∧ IsLocalMax K.height t ∧
  ((s < t ∧ StrictMonoOn K.height (Icc s t)) ∨ (t < s ∧ StrictAntiOn K.height (Icc t s))) ∧
  K.height s ≤ p.1 ∧ p.2 ≤ K.height t ∧
  (∀ x ∈ K.highs, ¬ (K.height s ≤ K.height x ∧ K.height x ≤ p.1)) ∧
  (∀ x ∈ K.lows, ¬ (p.2 ≤ K.height x ∧ K.height x ≤ K.height t))}

/-- `k` pours laid on top of each other. In the order of travel, pour `j` is the piece of the curve on `[a j, b j]`.
Its height is strictly monotone and stays between `label j` and `label j + 1`. Then a vertical segment, on
`[b j, a (j+1)]`, leads to the next pour. The labels are the numbers `0, …, k-1` in some order. -/
structure Pouring (k : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  label : ℕ → ℕ
  a_zero : a 0 = 0
  a_last : a k = 1
  a_lt_b : ∀ j < k, a j < b j
  b_lt_a : ∀ j < k, b j < a (j + 1)
  label_lt : ∀ j < k, label j < k
  label_inj : ∀ i < k, ∀ j < k, label i = label j → i = j
  pour : ∀ j < k, StrictMonoOn K.height (Icc (a j) (b j)) ∨ StrictAntiOn K.height (Icc (a j) (b j))
  slab : ∀ j < k, ∀ t ∈ Icc (a j) (b j), (label j : ℝ) < K.height t ∧ K.height t < label j + 1
  vertical : ∀ j < k, ∀ t ∈ Icc (b j) (a (j + 1)), (K.toFun t).1 = (K.toFun (b j)).1
  joint : ∀ j < k, StrictMonoOn K.height (Icc (b j) (a (j + 1))) ∨ StrictAntiOn K.height (Icc (b j) (a (j + 1)))

/-- An ambient isotopy of space carries `K` to `L`. -/
def SameKnot (K L : ClosedCurve) : Prop :=
  ∃ H : ℝ × Space → Space, Continuous H ∧ (∀ s ∈ Icc (0 : ℝ) 1, IsHomeomorph fun x => H (s, x)) ∧
    (∀ x, H (0, x) = x) ∧ (fun x => H (1, x)) '' range K.toFun = range L.toFun

/-- The bridge number: the least number of highs in a position of the knot. -/
noncomputable def bridgeNumber : ℕ :=
  sInf {n | ∃ L, SameKnot K L ∧ L.IsPosition ∧ L.highs.encard = n}

/-- Ozawa's trunk: the least `n` such that some position of the knot has at most `n` points at all but finitely many
heights. (The number of points is constant between critical heights.) -/
noncomputable def trunk : ℕ :=
  sInf {n | ∃ L, SameKnot K L ∧ L.IsPosition ∧ {z | (n : ℕ∞) < (L.level z).encard}.Finite}

/-- The least value of `2M - r`, where `M` is the number of highs and `r` the number of linked thick levels. -/
noncomputable def linkedCount : ℕ :=
  sInf {n | ∃ L, SameKnot K L ∧ L.IsPosition ∧ L.highs.Finite ∧ n = 2 * L.highs.ncard - L.linked.ncard}

/-- The knot can be laid down in `k` pours. -/
def CanPour (k : ℕ) : Prop := ∃ L, SameKnot K L ∧ Nonempty (L.Pouring k)

/-- The pour number. -/
noncomputable def pourNumber : ℕ := sInf {k | K.CanPour k}

end ClosedCurve
end PouringKnots
