import PouringKnots.Bounds

/-!
# The vertical segments between pours

There are as many lows as highs. If `k` pours have `k - 1` highs, a level plane between two pours meets them in two points.
-/

namespace PouringKnots

open Set Filter Topology

lemma isLocalMax_of_sides {h : ℝ → ℝ} {x t y : ℝ} (hx : x < t) (hy : t < y) (h1 : StrictMonoOn h (Icc x t))
    (h2 : StrictAntiOn h (Icc t y)) : IsLocalMax h t := by
  refine Filter.mem_of_superset (Ioo_mem_nhds hx hy) fun s hs => ?_
  rcases le_total s t with h3 | h3
  · exact h1.monotoneOn ⟨hs.1.le, h3⟩ ⟨hx.le, le_rfl⟩ h3
  · exact h2.antitoneOn ⟨le_rfl, hy.le⟩ ⟨h3, hs.2.le⟩ h3

lemma isLocalMin_of_sides {h : ℝ → ℝ} {x t y : ℝ} (hx : x < t) (hy : t < y) (h1 : StrictAntiOn h (Icc x t))
    (h2 : StrictMonoOn h (Icc t y)) : IsLocalMin h t := by
  refine Filter.mem_of_superset (Ioo_mem_nhds hx hy) fun s hs => ?_
  rcases le_total s t with h3 | h3
  · exact h1.antitoneOn ⟨hs.1.le, h3⟩ ⟨hx.le, le_rfl⟩ h3
  · exact h2.monotoneOn ⟨le_rfl, hy.le⟩ ⟨h3, hs.2.le⟩ h3

namespace ClosedCurve

variable {K : ClosedCurve}

namespace Pouring

variable {k : ℕ} (P : K.Pouring k)

/-- Pour `j` goes up in the direction of travel. -/
def Asc (j : ℕ) : Prop := K.height (P.a j) < K.height (P.b j)

/-- The vertical segment after pour `j` goes up in the direction of travel. -/
def Rise (j : ℕ) : Prop := K.height (P.b j) < K.height (P.a (j + 1))

/-- The number of the vertical segment before pour `j`. -/
def pre (_P : K.Pouring k) (j : ℕ) : ℕ := if j = 0 then k - 1 else j - 1

lemma joint_mono {j : ℕ} (hj : j < k) (h : P.Rise j) : StrictMonoOn K.height (Icc (P.b j) (P.a (j + 1))) := by
  have hl : P.b j ∈ Icc (P.b j) (P.a (j + 1)) := ⟨le_rfl, (P.b_lt_a j hj).le⟩
  have hr : P.a (j + 1) ∈ Icc (P.b j) (P.a (j + 1)) := ⟨(P.b_lt_a j hj).le, le_rfl⟩
  rcases P.joint j hj with h1 | h1
  · exact h1
  · exact absurd (h1 hl hr (P.b_lt_a j hj)) (not_lt.2 (le_of_lt h))

lemma joint_anti {j : ℕ} (hj : j < k) (h : ¬ P.Rise j) : StrictAntiOn K.height (Icc (P.b j) (P.a (j + 1))) := by
  have hl : P.b j ∈ Icc (P.b j) (P.a (j + 1)) := ⟨le_rfl, (P.b_lt_a j hj).le⟩
  have hr : P.a (j + 1) ∈ Icc (P.b j) (P.a (j + 1)) := ⟨(P.b_lt_a j hj).le, le_rfl⟩
  rcases P.joint j hj with h1 | h1
  · exact absurd (h1 hl hr (P.b_lt_a j hj)) h
  · exact h1

/-- The height just before the start of pour `j`. -/
lemma before {j : ℕ} (hj : j < k) : ∃ x < P.a j, (P.Rise (P.pre j) → StrictMonoOn K.height (Icc x (P.a j))) ∧
    (¬ P.Rise (P.pre j) → StrictAntiOn K.height (Icc x (P.a j))) := by
  unfold pre
  split_ifs with h
  · subst h
    have hk : k - 1 < k := by omega
    have hk1 : k - 1 + 1 = k := by omega
    have e1 : P.a (k - 1 + 1) = 1 := by rw [hk1, P.a_last]
    have hb := P.b_lt_a (k - 1) hk
    rw [e1] at hb
    have sh : ∀ s ∈ Icc (P.b (k - 1) - 1) (P.a 0), s + 1 ∈ Icc (P.b (k - 1)) (P.a (k - 1 + 1)) := by
      intro s hs
      rw [P.a_zero] at hs
      rw [e1]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨P.b (k - 1) - 1, by rw [P.a_zero]; linarith, fun h => ?_, fun h => ?_⟩
    · intro s hs t ht hst
      have := P.joint_mono hk h (sh s hs) (sh t ht) (by linarith)
      rwa [K.height_periodic s, K.height_periodic t] at this
    · intro s hs t ht hst
      have := P.joint_anti hk h (sh s hs) (sh t ht) (by linarith)
      rwa [K.height_periodic s, K.height_periodic t] at this
  · have h1 : j - 1 < k := by omega
    have h2 : j - 1 + 1 = j := by omega
    have h3 := P.b_lt_a (j - 1) h1
    have h4 := P.joint_mono h1
    have h5 := P.joint_anti h1
    rw [h2] at h3 h4 h5
    exact ⟨P.b (j - 1), h3, h4, h5⟩

lemma high_iff {j : ℕ} (hj : j < k) :
    IsLocalMax K.height (P.top j) ↔ (P.Asc j ∧ ¬ P.Rise j) ∨ (¬ P.Asc j ∧ P.Rise (P.pre j)) := by
  by_cases ha : P.Asc j
  · have e : P.top j = P.b j := if_pos ha
    rw [e]
    simp only [ha, true_and, not_true, false_and, or_false]
    constructor
    · intro h hr
      refine not_max_right (P.b_lt_a j hj) (fun s hs => ?_) h
      exact P.joint_mono hj hr ⟨le_rfl, (P.b_lt_a j hj).le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    · intro hr
      exact isLocalMax_of_sides (P.a_lt_b j hj) (P.b_lt_a j hj) (P.mono_of_lt hj ha) (P.joint_anti hj hr)
  · have e : P.top j = P.a j := if_neg ha
    rw [e]
    simp only [ha, false_and, not_false_iff, true_and, false_or]
    obtain ⟨x, hx, h1, h2⟩ := P.before hj
    constructor
    · intro h
      by_contra hr
      refine not_max_left hx (fun s hs => ?_) h
      exact h2 hr ⟨hs.1.le, hs.2.le⟩ ⟨hx.le, le_rfl⟩ hs.2
    · intro hr
      exact isLocalMax_of_sides hx (P.a_lt_b j hj) (h1 hr) (P.anti_of_not_lt hj ha)

lemma low_iff {j : ℕ} (hj : j < k) :
    IsLocalMin K.height (P.bot j) ↔ (¬ P.Asc j ∧ P.Rise j) ∨ (P.Asc j ∧ ¬ P.Rise (P.pre j)) := by
  by_cases ha : P.Asc j
  · have e : P.bot j = P.a j := if_pos ha
    rw [e]
    simp only [ha, not_true, false_and, true_and, false_or]
    obtain ⟨x, hx, h1, h2⟩ := P.before hj
    constructor
    · intro h hr
      refine not_min_left hx (fun s hs => ?_) h
      exact h1 hr ⟨hs.1.le, hs.2.le⟩ ⟨hx.le, le_rfl⟩ hs.2
    · intro hr
      exact isLocalMin_of_sides hx (P.a_lt_b j hj) (h2 hr) (P.mono_of_lt hj ha)
  · have e : P.bot j = P.b j := if_neg ha
    rw [e]
    simp only [ha, not_false_iff, true_and, false_and, or_false]
    constructor
    · intro h
      by_contra hr
      refine not_min_right (P.b_lt_a j hj) (fun s hs => ?_) h
      exact P.joint_anti hj hr ⟨le_rfl, (P.b_lt_a j hj).le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    · intro hr
      exact isLocalMin_of_sides (P.a_lt_b j hj) (P.b_lt_a j hj) (P.anti_of_not_lt hj ha) (P.joint_mono hj hr)

open Classical in
/-- `1` if pour `j` has a high at its upper end. -/
noncomputable def hi (j : ℕ) : ℤ := if IsLocalMax K.height (P.top j) then 1 else 0

open Classical in
/-- `1` if pour `j` has a low at its lower end. -/
noncomputable def lo (j : ℕ) : ℤ := if IsLocalMin K.height (P.bot j) then 1 else 0

open Classical in
/-- `1` if the vertical segment after pour `j` goes up. -/
noncomputable def rise (j : ℕ) : ℤ := if P.Rise j then 1 else 0

lemma lo_sub_hi {j : ℕ} (hj : j < k) : P.lo j - P.hi j = P.rise j - P.rise (P.pre j) := by
  unfold lo hi rise
  have hl := P.low_iff hj
  have hh := P.high_iff hj
  by_cases h1 : P.Asc j <;> by_cases h2 : P.Rise j <;> by_cases h3 : P.Rise (P.pre j) <;> simp [hl, hh, h1, h2, h3]

/-- Moving a cyclic sum by one step. -/
lemma sum_pre (hk : 1 ≤ k) (c : ℕ → ℤ) (hc : c k = c 0) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range k, c j * f (P.pre j) = ∑ j ∈ Finset.range k, c (j + 1) * f j := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ' (fun j => c j * f (P.pre j)) n, Finset.sum_range_succ (fun j => c (j + 1) * f j) n, hc]
  have h1 : ∀ j, P.pre (j + 1) = j := fun j => by simp [pre]
  have h2 : P.pre 0 = n := by simp [pre]
  simp only [h1, h2]

/-- The lows and highs of the pours below a level, counted through the vertical segments. -/
lemma weighted (hk : 1 ≤ k) (c : ℕ → ℤ) (hc : c k = c 0) :
    ∑ j ∈ Finset.range k, c j * (P.lo j - P.hi j) = ∑ j ∈ Finset.range k, (c j - c (j + 1)) * P.rise j := by
  have h1 : ∑ j ∈ Finset.range k, c j * (P.lo j - P.hi j) =
      ∑ j ∈ Finset.range k, c j * P.rise j - ∑ j ∈ Finset.range k, c j * P.rise (P.pre j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [P.lo_sub_hi (Finset.mem_range.1 hj)]
    ring
  rw [h1, P.sum_pre hk c hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma one_le (P : K.Pouring k) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    exact absurd (P.a_zero.symm.trans P.a_last) zero_ne_one
  · exact h

lemma highs_ncard : (K.highs.ncard : ℤ) = ∑ j ∈ Finset.range k, P.hi j := by
  classical
  have h1 : K.highs = (((Finset.range k).filter fun j => IsLocalMax K.height (P.top j)).image P.top : Finset ℝ) := by
    ext t
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_range, mem_image, mem_ofPred_eq]
    constructor
    · intro ht
      obtain ⟨j, hj, rfl⟩ := P.high_at_top ht
      exact ⟨j, ⟨hj, ht.2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      exact ⟨P.mem_unit hj (P.top_mem hj), h⟩
  have h2 : InjOn P.top (((Finset.range k).filter fun j => IsLocalMax K.height (P.top j) : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
    exact P.eq_of_height_eq hi' hj' (P.top_mem hi') (P.top_mem hj') (by rw [hij])
  rw [h1, ncard_coe_finset, Finset.card_image_of_injOn h2, Finset.card_filter]
  unfold hi
  push_cast
  exact Finset.sum_congr rfl fun j _ => by congr

lemma lows_ncard : (K.lows.ncard : ℤ) = ∑ j ∈ Finset.range k, P.lo j := by
  classical
  have h1 : K.lows = (((Finset.range k).filter fun j => IsLocalMin K.height (P.bot j)).image P.bot : Finset ℝ) := by
    ext t
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_range, mem_image, mem_ofPred_eq]
    constructor
    · intro ht
      obtain ⟨j, hj, rfl⟩ := P.low_at_bot ht
      exact ⟨j, ⟨hj, ht.2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      exact ⟨P.mem_unit hj (P.bot_mem hj), h⟩
  have h2 : InjOn P.bot (((Finset.range k).filter fun j => IsLocalMin K.height (P.bot j) : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
    exact P.eq_of_height_eq hi' hj' (P.bot_mem hi') (P.bot_mem hj') (by rw [hij])
  rw [h1, ncard_coe_finset, Finset.card_image_of_injOn h2, Finset.card_filter]
  unfold lo
  push_cast
  exact Finset.sum_congr rfl fun j _ => by congr

include P in
/-- There are as many lows as highs. -/
theorem lows_ncard_eq_highs_ncard : K.lows.ncard = K.highs.ncard := by
  have h := P.weighted P.one_le (fun _ => 1) rfl
  simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero, Finset.sum_sub_distrib] at h
  rw [← P.highs_ncard, ← P.lows_ncard] at h
  omega

include P in
/-- The formula: `2M - r ≤ k`. -/
theorem two_mul_highs_le : 2 * K.highs.ncard ≤ k + K.linked.ncard := by
  have h1 := P.lows_add_highs_le
  have h2 := P.lows_ncard_eq_highs_ncard
  omega

include P in
/-- If `k` pours have `k - 1` highs, then a level plane between two pours meets them in exactly two points. -/
theorem level_eq_two (hk : 2 ≤ k) (hh : K.highs.ncard = k - 1) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < k) :
    (K.level m).encard = 2 := by
  classical
  -- `c j = 1` if pour `j` is below the level
  let c : ℕ → ℤ := fun j => if K.height (P.a j) < m then 1 else 0
  have hc : c k = c 0 := by simp only [c, P.height_last]
  have below : ∀ j < k, ∀ t ∈ Icc (P.a j) (P.b j), (K.height t < m ↔ P.label j < m) := by
    intro j hj t ht
    obtain ⟨h1, h2⟩ := P.slab j hj t ht
    constructor
    · intro h
      exact_mod_cast h1.trans h
    · intro h
      have : (P.label j : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith
  have ne_level : ∀ j < k, ∀ t ∈ Icc (P.a j) (P.b j), K.height t ≠ m := by
    intro j hj t ht h
    obtain ⟨h1, h2⟩ := P.slab j hj t ht
    rw [h] at h1 h2
    have h1' : P.label j < m := by exact_mod_cast h1
    have h2' : m < P.label j + 1 := by exact_mod_cast h2
    omega
  have hcl : ∀ j < k, c j = if P.label j < m then 1 else 0 := fun j hj =>
    if_congr (below j hj _ (P.a_mem_Icc hj)) rfl rfl
  have hcb : ∀ j < k, c j = if K.height (P.b j) < m then 1 else 0 := fun j hj =>
    (hcl j hj).trans (if_congr (below j hj _ (P.b_mem_Icc hj)).symm rfl rfl)
  have ne_a : ∀ j ≤ k, K.height (P.a j) ≠ m := by
    intro j hj
    rcases hj.eq_or_lt with h | h
    · subst h
      rw [P.height_last]
      exact ne_level 0 (by omega) _ (P.a_mem_Icc (by omega))
    · exact ne_level j h _ (P.a_mem_Icc h)
  let B : Finset ℕ := (Finset.range k).filter fun j => c j ≠ c (j + 1)
  -- the points at the level are the crossings of the vertical segments
  have hle : (K.level m).encard ≤ B.card := by
    refine encard_le_of_cover _ B (fun j => {t | t ∈ Icc (P.b j) (P.a (j + 1)) ∧ K.height t = m}) ?_ ?_
    · rintro t ⟨ht, htm⟩
      obtain ⟨j, hj, h1, h2⟩ := P.cover ht
      have h3 : P.b j ≤ t := by
        by_contra h
        exact ne_level j hj t ⟨h1, (not_le.1 h).le⟩ htm
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩, ⟨h3, h2.le⟩, htm⟩
      have hl : P.b j ∈ Icc (P.b j) (P.a (j + 1)) := ⟨le_rfl, (P.b_lt_a j hj).le⟩
      have hr : P.a (j + 1) ∈ Icc (P.b j) (P.a (j + 1)) := ⟨(P.b_lt_a j hj).le, le_rfl⟩
      have h4 : P.b j < t := lt_of_le_of_ne h3 fun h => ne_level j hj _ (P.b_mem_Icc hj) (h ▸ htm)
      rw [hcb j hj]
      simp only [c]
      rcases P.joint j hj with h5 | h5
      · have h6 := h5 hl ⟨h3, h2.le⟩ h4
        have h7 := h5 ⟨h3, h2.le⟩ hr h2
        rw [htm] at h6 h7
        rw [if_pos h6, if_neg (not_lt.2 h7.le)]
        exact one_ne_zero
      · have h6 := h5 hl ⟨h3, h2.le⟩ h4
        have h7 := h5 ⟨h3, h2.le⟩ hr h2
        rw [htm] at h6 h7
        rw [if_neg (not_lt.2 h6.le), if_pos h7]
        exact zero_ne_one
    · rintro j hj s ⟨hs, hsm⟩ t ⟨ht, htm⟩
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      rcases P.joint j hj' with h | h <;> exact h.injOn hs ht (hsm.trans htm.symm)
  have hge : (B.card : ℕ∞) ≤ (K.level m).encard := by
    have ex : ∀ j ∈ B, ∃ t ∈ Ioo (P.b j) (P.a (j + 1)), K.height t = m := by
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      have hj' := Finset.mem_range.1 h1
      rw [hcb j hj'] at h2
      simp only [c] at h2
      have hcont : ContinuousOn K.height (Icc (P.b j) (P.a (j + 1))) :=
        (continuous_snd.comp K.continuous_toFun).continuousOn
      have hb := ne_level j hj' _ (P.b_mem_Icc hj')
      have ha := ne_a (j + 1) hj'
      split_ifs at h2 with h3 h4 h4
      · exact absurd rfl h2
      · exact intermediate_value_Ioo (P.b_lt_a j hj').le hcont ⟨h3, lt_of_le_of_ne (not_lt.1 h4) ha.symm⟩
      · exact intermediate_value_Ioo' (P.b_lt_a j hj').le hcont ⟨h4, lt_of_le_of_ne (not_lt.1 h3) hb.symm⟩
      · exact absurd rfl h2
    choose! f hf1 hf2 using ex
    have hmaps : MapsTo f (B : Set ℕ) (K.level m) := by
      intro j hj
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      have h1 := hf1 j hj
      refine ⟨⟨?_, h1.2.trans_le (P.a_le_one _ hj')⟩, hf2 j hj⟩
      exact (P.a_nonneg j hj'.le).trans ((P.a_lt_b j hj').trans h1.1).le
    have hinj : InjOn f (B : Set ℕ) := by
      have key : ∀ i ∈ B, ∀ j ∈ B, i < j → f i < f j := by
        intro i hi j hj hij
        have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        have h1 := (hf1 i hi).2
        have h2 := (hf1 j hj).1
        have h3 := P.a_mono (i + 1) (j - (i + 1)) (by omega)
        rw [Nat.add_sub_cancel' (by omega : i + 1 ≤ j)] at h3
        linarith [P.a_lt_b j hj']
      intro i hi j hj hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (key i hi j hj h).ne
      · exact h
      · exact absurd hij (key j hj i hi h).ne'
    have := encard_le_encard_of_injOn hmaps hinj
    rwa [encard_coe_eq_coe_finsetCard] at this
  -- counting the crossings through lows and highs
  have c01 : ∀ j, c j = 0 ∨ c j = 1 := fun j => by simp only [c]; split_ifs <;> simp
  have hw := P.weighted P.one_le c hc
  have hcyc : ∑ j ∈ Finset.range k, (c j - c (j + 1)) = 0 := by
    rw [Finset.sum_range_sub' c k, hc, sub_self]
  have hB : (B.card : ℤ) = 2 * ∑ j ∈ Finset.range k, c j * (P.lo j - P.hi j) := by
    have h1 : (B.card : ℤ) = ∑ j ∈ Finset.range k, (if c j ≠ c (j + 1) then 1 else 0 : ℤ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    have h2 : ∑ j ∈ Finset.range k, (if c j ≠ c (j + 1) then 1 else 0 : ℤ) =
        ∑ j ∈ Finset.range k, (2 * ((c j - c (j + 1)) * P.rise j) - (c j - c (j + 1))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have e1 : ∀ {p : Prop} [Decidable p], (if p then (1 : ℤ) else 0) = 1 → p := by
        intro p _ h; by_contra h'; rw [if_neg h'] at h; exact zero_ne_one h
      have e0 : ∀ {p : Prop} [Decidable p], (if p then (1 : ℤ) else 0) = 0 → ¬ p := by
        intro p _ h h'; rw [if_pos h'] at h; exact one_ne_zero h
      rcases c01 j with h3 | h3 <;> rcases c01 (j + 1) with h4 | h4
      · simp [h3, h4]
      · have h5 := e0 ((hcb j hj').symm.trans h3)
        have h6 : K.height (P.a (j + 1)) < m := e1 h4
        have h7 : ¬ P.Rise j := not_lt.2 (h6.le.trans (not_lt.1 h5))
        simp [h3, h4, rise, h7]
      · have h5 := e1 ((hcb j hj').symm.trans h3)
        have h6 : ¬ K.height (P.a (j + 1)) < m := e0 h4
        have h7 : P.Rise j := lt_of_lt_of_le h5 (not_lt.1 h6)
        simp [h3, h4, rise, h7]
      · simp [h3, h4]
    rw [h1, h2, Finset.sum_sub_distrib, hcyc, sub_zero, ← Finset.mul_sum, hw]
  -- every pour but the lowest has a high
  have hhi : ∀ j < k, P.hi j = if P.label j = 0 then 0 else 1 := by
    have hle1 : ∀ j ∈ Finset.range k, P.hi j ≤ if P.label j = 0 then 0 else 1 := by
      intro j hj
      unfold hi
      split_ifs with h1 h2 h2
      · exact absurd h2 (P.label_ne_zero hk (Finset.mem_range.1 hj) h1)
      · exact le_rfl
      · exact le_rfl
      · exact zero_le_one
    have hsum : ∑ j ∈ Finset.range k, (if P.label j = 0 then 0 else 1 : ℤ) ≤ ∑ j ∈ Finset.range k, P.hi j := by
      rw [← P.highs_ncard, hh]
      have h1 : ∑ j ∈ Finset.range k, (if P.label j = 0 then 0 else 1 : ℤ) =
          (((Finset.range k).filter fun j => P.label j ≠ 0).card : ℤ) := by
        rw [Finset.card_filter]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by by_cases h : P.label j = 0 <;> simp [h]
      rw [h1]
      have h2 : ((Finset.range k).filter fun j => P.label j ≠ 0).card ≤ k - 1 := by
        have h3 : InjOn P.label (((Finset.range k).filter fun j => P.label j ≠ 0 : Finset ℕ) : Set ℕ) := by
          intro i hi j hj hij
          exact P.label_inj i (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1) j
            (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1) hij
        rw [← Finset.card_image_of_injOn h3]
        have h4 : ((Finset.range k).filter fun j => P.label j ≠ 0).image P.label ⊆ (Finset.range k).erase 0 := by
          intro l hl
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact Finset.mem_erase.2 ⟨hj.2, Finset.mem_range.2 (P.label_lt j hj.1)⟩
        have h5 := Finset.card_le_card h4
        rwa [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at h5
      exact_mod_cast h2
    have heq := (Finset.sum_eq_sum_iff_of_le hle1).1 (le_antisymm (Finset.sum_le_sum hle1) hsum)
    exact fun j hj => heq j (Finset.mem_range.2 hj)
  -- so there is at most one more low than highs below the level
  have hsur : ∀ l < k, ∃ j < k, P.label j = l := by
    have h1 : (Finset.range k).image P.label = Finset.range k := by
      refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) ?_
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
        exact Finset.mem_range.2 (P.label_lt j (Finset.mem_range.1 hj))
      · rw [Finset.card_image_of_injOn]
        intro i hi j hj hij
        exact P.label_inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij
    intro l hl
    have h2 : l ∈ (Finset.range k).image P.label := by rw [h1]; exact Finset.mem_range.2 hl
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
    exact ⟨j, Finset.mem_range.1 hj, h⟩
  obtain ⟨j₀, hj₀, hl₀⟩ := hsur 0 (by omega)
  obtain ⟨j₁, hj₁, hl₁⟩ := hsur (k - 1) (by omega)
  have hub : ∑ j ∈ Finset.range k, c j * (P.lo j - P.hi j) ≤ 1 := by
    have h1 : ∑ j ∈ Finset.range k, c j * (P.lo j - P.hi j) ≤ ∑ j ∈ Finset.range k, (if j = j₀ then 1 else 0 : ℤ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hlo : P.lo j ≤ 1 := by unfold lo; split_ifs <;> norm_num
      rw [hhi j hj']
      by_cases h2 : j = j₀
      · subst h2
        rw [if_pos rfl, if_pos hl₀, sub_zero]
        have hlo0 : 0 ≤ P.lo j := by unfold lo; split_ifs <;> norm_num
        rcases c01 j with h3 | h3 <;> rw [h3] <;> linarith
      · have h3 : P.label j ≠ 0 := fun h => h2 (P.label_inj j hj' j₀ hj₀ (h.trans hl₀.symm))
        rw [if_neg h2, if_neg h3]
        rcases c01 j with h4 | h4 <;> rw [h4] <;> linarith
    refine h1.trans ?_
    rw [Finset.sum_ite_eq' (Finset.range k) j₀ (fun _ => (1 : ℤ)), if_pos (Finset.mem_range.2 hj₀)]
  -- and the level separates some pours, so there is at least one crossing
  have hpos : 0 < B.card := by
    rw [Finset.card_pos]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hconst : ∀ j ≤ k, c j = c 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have h1 : n ∉ B := by rw [hne]; exact Finset.notMem_empty n
        have h2 : c n = c (n + 1) := by
          by_contra h
          exact h1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
        rw [← h2]
        exact ih (by omega)
    have h1 := (hconst j₀ hj₀.le).trans (hconst j₁ hj₁.le).symm
    rw [hcl j₀ hj₀, hcl j₁ hj₁, hl₀, hl₁, if_pos (by omega), if_neg (by omega)] at h1
    exact one_ne_zero h1
  have hB2 : B.card = 2 := by omega
  rw [hB2] at hle hge
  exact le_antisymm hle hge

end Pouring
end ClosedCurve
end PouringKnots
