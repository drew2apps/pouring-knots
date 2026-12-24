import PouringKnots.Upper

/-!
# A curve in two pours

The first pour goes from one point of the plane to another, the second goes back on top of it. This shows that the
definitions are not empty and that the bound `k - 1` for the number of highs is attained.
-/

namespace PouringKnots

open Set Filter Topology

/-- One period of the curve. -/
noncomputable def twoPath (t : ℝ) : Space :=
  ((max 0 (min (min 1 (4 * t)) (3 - 4 * t)), 0), min (1 / 4 + 2 * t) (7 / 4 - 6 * (t - 3 / 4)))

lemma continuous_twoPath : Continuous twoPath := by
  unfold twoPath
  fun_prop

lemma twoPath_zero_one : twoPath 0 = twoPath 1 := by
  unfold twoPath
  norm_num

lemma twoPath_injOn : InjOn twoPath (Ico 0 1) := by
  intro s hs t ht h
  have h1 : max 0 (min (min 1 (4 * s)) (3 - 4 * s)) = max 0 (min (min 1 (4 * t)) (3 - 4 * t)) :=
    congrArg (fun p : Space => p.1.1) h
  have h2 : min (1 / 4 + 2 * s) (7 / 4 - 6 * (s - 3 / 4)) = min (1 / 4 + 2 * t) (7 / 4 - 6 * (t - 3 / 4)) :=
    congrArg (fun p : Space => p.2) h
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ 3 / 4 → 3 / 4 < t → t < 1 →
      max 0 (min (min 1 (4 * s)) (3 - 4 * s)) = max 0 (min (min 1 (4 * t)) (3 - 4 * t)) →
      min (1 / 4 + 2 * s) (7 / 4 - 6 * (s - 3 / 4)) = min (1 / 4 + 2 * t) (7 / 4 - 6 * (t - 3 / 4)) → False := by
    intro s t hs0 hs1 ht0 ht1 h1 h2
    rw [min_eq_left (by linarith : 1 / 4 + 2 * s ≤ 7 / 4 - 6 * (s - 3 / 4)),
      min_eq_right (by linarith : 7 / 4 - 6 * (t - 3 / 4) ≤ 1 / 4 + 2 * t)] at h2
    have h3 : max 0 (min (min 1 (4 * t)) (3 - 4 * t)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    have h4 : 0 < min (min 1 (4 * s)) (3 - 4 * s) :=
      lt_min (lt_min one_pos (by linarith)) (by linarith)
    rw [h3] at h1
    exact absurd ((le_max_right _ _).trans h1.le) (not_le.2 h4)
  rcases le_or_gt s (3 / 4) with h3 | h3 <;> rcases le_or_gt t (3 / 4) with h4 | h4
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)] at h2
    linarith
  · exact (key s t hs0 h3 h4 ht1 h1 h2).elim
  · exact (key t s ht0 h4 h3 hs1 h1.symm h2.symm).elim
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at h2
    linarith

/-- The closed curve. -/
noncomputable def twoCurve : ClosedCurve where
  toFun t := twoPath (Int.fract t)
  continuous_toFun := (continuous_twoPath.continuousOn).comp_fract'' twoPath_zero_one
  periodic t := by simp
  injOn := by
    intro s hs t ht h
    simp only [Int.fract_eq_self.2 hs, Int.fract_eq_self.2 ht] at h
    exact twoPath_injOn hs ht h

lemma twoCurve_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : twoCurve.toFun t = twoPath t := by
  rcases ht.2.eq_or_lt with h | h
  · subst h
    simp only [twoCurve, Int.fract_one, twoPath_zero_one]
  · simp only [twoCurve, Int.fract_eq_self.2 (⟨ht.1, h⟩ : t ∈ Ico (0 : ℝ) 1)]

lemma height_up {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 3 / 4) : twoCurve.height t = 1 / 4 + 2 * t := by
  rw [ClosedCurve.height, twoCurve_apply ⟨h0, by linarith⟩]
  exact min_eq_left (by linarith)

lemma height_down {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t ≤ 1) : twoCurve.height t = 7 / 4 - 6 * (t - 3 / 4) := by
  rw [ClosedCurve.height, twoCurve_apply ⟨by linarith, h1⟩]
  exact min_eq_right (by linarith)

lemma mono_up {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 3 / 4) : StrictMonoOn twoCurve.height (Icc x y) := by
  intro s hs t ht hst
  rw [height_up (hx.trans hs.1) (hs.2.trans hy), height_up (hx.trans ht.1) (ht.2.trans hy)]
  linarith

lemma anti_down {x y : ℝ} (hx : 3 / 4 ≤ x) (hy : y ≤ 1) : StrictAntiOn twoCurve.height (Icc x y) := by
  intro s hs t ht hst
  rw [height_down (hx.trans hs.1) (hs.2.trans hy), height_down (hx.trans ht.1) (ht.2.trans hy)]
  linarith

/-- The curve is laid down in two pours. -/
noncomputable def twoPouring : twoCurve.Pouring 2 where
  a j := j / 2
  b j := j / 2 + 1 / 4
  label j := j
  a_zero := by norm_num
  a_last := by norm_num
  a_lt_b j _ := by linarith
  b_lt_a j _ := by push_cast; linarith
  label_lt j hj := hj
  label_inj i _ j _ h := h
  pour j hj := by
    left
    interval_cases j
    · exact mono_up (by norm_num) (by norm_num)
    · exact mono_up (by norm_num) (by norm_num)
  slab j hj t ht := by
    interval_cases j
    · norm_num at ht
      rw [height_up ht.1 (by linarith [ht.2])]
      constructor <;> push_cast <;> linarith [ht.1, ht.2]
    · norm_num at ht
      rw [height_up (by linarith [ht.1]) ht.2]
      constructor <;> push_cast <;> linarith [ht.1, ht.2]
  vertical j hj t ht := by
    interval_cases j
    · norm_num at ht
      rw [twoCurve_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩, twoCurve_apply (by norm_num)]
      have e : ∀ s : ℝ, 1 / 4 ≤ s → s ≤ 1 / 2 → max 0 (min (min 1 (4 * s)) (3 - 4 * s)) = 1 := by
        intro s h1 h2
        rw [min_eq_left (by linarith : (1 : ℝ) ≤ 4 * s), min_eq_left (by linarith), max_eq_right zero_le_one]
      simp only [twoPath]
      rw [e t (by linarith [ht.1]) (by linarith [ht.2]), e _ (by norm_num) (by norm_num)]
    · norm_num at ht
      rw [twoCurve_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩, twoCurve_apply (by norm_num)]
      have e : ∀ s : ℝ, 3 / 4 ≤ s → max 0 (min (min 1 (4 * s)) (3 - 4 * s)) = 0 := by
        intro s h1
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [twoPath]
      rw [e t (by linarith [ht.1]), e _ (by norm_num)]
  joint j hj := by
    interval_cases j
    · left; exact mono_up (by norm_num) (by norm_num)
    · right; exact anti_down (by norm_num) (by norm_num)

lemma height_le (t : ℝ) : twoCurve.height t ≤ 7 / 4 := by
  have h0 := Int.fract_nonneg t
  change min (1 / 4 + 2 * Int.fract t) (7 / 4 - 6 * (Int.fract t - 3 / 4)) ≤ 7 / 4
  rcases le_total (Int.fract t) (3 / 4) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Two pours can have one high, so the bound `k - 1` is attained for `k = 2`. -/
theorem twoCurve_highs : twoCurve.highs.encard = 1 := by
  apply le_antisymm
  · simpa using twoPouring.highs_encard_le_pred le_rfl
  · rw [one_le_encard_iff_nonempty]
    refine ⟨3 / 4, by norm_num, ?_⟩
    refine Filter.Eventually.of_forall fun t => ?_
    rw [height_up (by norm_num) le_rfl]
    exact (height_le t).trans (by norm_num)

/-- The bound `k - 1` for the highs cannot be lowered to `k - 2`. -/
theorem highs_bound_sharp :
    ¬ ∀ (K : ClosedCurve) (k : ℕ), 2 ≤ k → Nonempty (K.Pouring k) → K.highs.encard ≤ (k - 2 : ℕ) := by
  intro h
  have h1 := h twoCurve 2 le_rfl ⟨twoPouring⟩
  rw [twoCurve_highs] at h1
  norm_num at h1

/-- The hypotheses of `Pouring.level_eq_two` can be met. -/
theorem twoCurve_level : (twoCurve.level 1).encard = 2 := by
  have h := twoPouring.level_eq_two le_rfl (by rw [ncard_def, twoCurve_highs]; rfl) (m := 1) le_rfl one_lt_two
  simpa using h

/-- The knot of this curve can be poured. -/
theorem twoCurve_canPour : twoCurve.CanPour 2 := by
  refine ⟨twoCurve, ⟨fun p => p.2, continuous_snd, fun _ _ => ?_, fun _ => rfl, ?_⟩, ⟨twoPouring⟩⟩
  · exact IsHomeomorph.id
  · simp

/-- This curve needs two pours as it stands, but its knot, the trivial knot, needs only one. -/
theorem twoCurve_pourNumber : twoCurve.pourNumber = 1 := by
  have hp : ∃ L, ClosedCurve.SameKnot twoCurve L ∧ L.IsPosition :=
    ⟨twoCurve, ClosedCurve.sameKnot_refl _, twoPouring.isPosition⟩
  have h1 : twoCurve.bridgeNumber ≤ 1 :=
    Nat.sInf_le ⟨twoCurve, ClosedCurve.sameKnot_refl _, twoPouring.isPosition, twoCurve_highs⟩
  have h2 := ClosedCurve.pourNumber_le hp
  obtain ⟨L, -, ⟨P⟩⟩ := ClosedCurve.pourNumber_spec ⟨2, twoCurve_canPour⟩
  have h3 := P.one_le
  omega

end PouringKnots
