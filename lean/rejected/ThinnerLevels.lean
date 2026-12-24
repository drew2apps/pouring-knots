import PouringKnots

namespace PouringKnots.ClosedCurve

/- False statement: a level plane meets `k` pours in at most `2 * (k / 2)` points. It fails for `k = 1`. -/
theorem should_fail {K : ClosedCurve} {k : ℕ} (P : K.Pouring k) {z : ℝ}
    (hz : ∀ j < k, K.height (P.a j) ≠ z ∧ K.height (P.b j) ≠ z) : (K.level z).encard ≤ (2 * (k / 2) : ℕ) := by
  have := P.level_encard_le hz
  first | exact this | exact this.trans (by exact_mod_cast (by omega : 2 * ((k + 1) / 2) ≤ 2 * (k / 2)))

end PouringKnots.ClosedCurve
