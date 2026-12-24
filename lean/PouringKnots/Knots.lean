import PouringKnots.Joints

/-!
# The theorems about knots
-/

namespace PouringKnots

open Set Filter Topology

namespace ClosedCurve

variable {K : ClosedCurve}

lemma pourNumber_spec (h : ∃ k, K.CanPour k) : K.CanPour K.pourNumber := Nat.sInf_mem h

/-- **The bridge number bound.** A knot with bridge number at least two needs at least one pour more than its bridge
number. -/
theorem bridgeNumber_lt_pourNumber (h : ∃ k, K.CanPour k) (hb : 2 ≤ K.bridgeNumber) :
    K.bridgeNumber + 1 ≤ K.pourNumber := by
  obtain ⟨L, hL, ⟨P⟩⟩ := pourNumber_spec h
  have le_of : ∀ n : ℕ, L.highs.encard ≤ n → K.bridgeNumber ≤ n := by
    intro n hn
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn)
    have h1 : K.bridgeNumber ≤ m := Nat.sInf_le ⟨L, hL, P.isPosition, hm.symm⟩
    rw [← hm] at hn
    exact h1.trans (by exact_mod_cast hn)
  have h1 := le_of _ P.highs_encard_le
  have h2 := le_of _ (P.highs_encard_le_pred (by omega))
  omega

/-- A knot with bridge number at least two needs at least three pours. -/
theorem three_le_pourNumber (h : ∃ k, K.CanPour k) (hb : 2 ≤ K.bridgeNumber) : 3 ≤ K.pourNumber := by
  have := bridgeNumber_lt_pourNumber h hb
  omega

/-- **The trunk bound.** -/
theorem trunk_le (h : ∃ k, K.CanPour k) : K.trunk ≤ 2 * ((K.pourNumber + 1) / 2) := by
  obtain ⟨L, hL, ⟨P⟩⟩ := pourNumber_spec h
  exact Nat.sInf_le ⟨L, hL, P.isPosition, P.levels_finite⟩

/-- `p ≥ trunk - 1`. -/
theorem trunk_le_pourNumber_add_one (h : ∃ k, K.CanPour k) : K.trunk ≤ K.pourNumber + 1 := by
  have := trunk_le h
  omega

/-- **The lower half of the formula**: `p` is at least the least value of `2M - r`. -/
theorem linkedCount_le_pourNumber (h : ∃ k, K.CanPour k) : K.linkedCount ≤ K.pourNumber := by
  obtain ⟨L, hL, ⟨P⟩⟩ := pourNumber_spec h
  have h1 : K.linkedCount ≤ 2 * L.highs.ncard - L.linked.ncard :=
    Nat.sInf_le ⟨L, hL, P.isPosition, P.highs_finite, rfl⟩
  have h2 := P.two_mul_highs_le
  omega

/-- **Bottlenecks.** If a knot needs only one pour more than its bridge number, then it has a position with as many highs
as its bridge number in which every level plane between two pours meets it in exactly two points. (These planes cut the
knot into summands with bridge number at most two. That step is not formalised.) -/
theorem exists_bottlenecks (h : ∃ k, K.CanPour k) (hb : 2 ≤ K.bridgeNumber)
    (heq : K.pourNumber = K.bridgeNumber + 1) :
    ∃ L, SameKnot K L ∧ Nonempty (L.Pouring (K.bridgeNumber + 1)) ∧ L.highs.encard = K.bridgeNumber ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ K.bridgeNumber → (L.level m).encard = 2 := by
  obtain ⟨L, hL, hP⟩ := pourNumber_spec h
  rw [heq] at hP
  obtain ⟨P⟩ := hP
  have h1 : L.highs.ncard ≤ K.bridgeNumber := by
    have h2 := P.highs_encard_le_pred (by omega)
    rw [← P.highs_finite.cast_ncard_eq] at h2
    have h3 : L.highs.ncard ≤ K.bridgeNumber + 1 - 1 := by exact_mod_cast h2
    omega
  have h2 : K.bridgeNumber ≤ L.highs.ncard := Nat.sInf_le ⟨L, hL, P.isPosition, P.highs_finite.cast_ncard_eq.symm⟩
  have h3 : L.highs.ncard = K.bridgeNumber := le_antisymm h1 h2
  refine ⟨L, hL, ⟨P⟩, by rw [← P.highs_finite.cast_ncard_eq, h3], fun m hm1 hm2 => ?_⟩
  exact P.level_eq_two (by omega) (by omega) hm1 (by omega)

/-- If the trunk is twice the bridge number `b` (Ozawa's theorem for meridionally small knots) and `2b - 1` pours are
enough, then exactly `2b - 1` pours are needed. Both hypotheses are proved elsewhere, not here. -/
theorem pourNumber_eq_of_trunk_eq (h : ∃ k, K.CanPour k) (htrunk : K.trunk = 2 * K.bridgeNumber)
    (hupper : K.pourNumber ≤ 2 * K.bridgeNumber - 1) : K.pourNumber = 2 * K.bridgeNumber - 1 := by
  have := trunk_le h
  omega

end ClosedCurve
end PouringKnots
