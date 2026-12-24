import PouringKnots.Basic

/-!
# Lower bounds for the number of pours
-/

namespace PouringKnots

open Set Filter Topology

/-! ### Local extrema on the line -/

lemma not_max_right {h : ℝ → ℝ} {t y : ℝ} (hty : t < y) (hs : ∀ s ∈ Ioo t y, h t < h s) : ¬ IsLocalMax h t := by
  intro hm
  have h1 : ∀ᶠ s in 𝓝[>] t, h s ≤ h t := Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  have h2 : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t y := Ioo_mem_nhdsGT hty
  obtain ⟨s, a, b⟩ := (h1.and h2).exists
  exact absurd (hs s b) (not_lt.2 a)

lemma not_max_left {h : ℝ → ℝ} {t y : ℝ} (hty : y < t) (hs : ∀ s ∈ Ioo y t, h t < h s) : ¬ IsLocalMax h t := by
  intro hm
  have h1 : ∀ᶠ s in 𝓝[<] t, h s ≤ h t := Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  have h2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo y t := Ioo_mem_nhdsLT hty
  obtain ⟨s, a, b⟩ := (h1.and h2).exists
  exact absurd (hs s b) (not_lt.2 a)

lemma not_min_right {h : ℝ → ℝ} {t y : ℝ} (hty : t < y) (hs : ∀ s ∈ Ioo t y, h s < h t) : ¬ IsLocalMin h t := by
  intro hm
  have h1 : ∀ᶠ s in 𝓝[>] t, h t ≤ h s := Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  have h2 : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t y := Ioo_mem_nhdsGT hty
  obtain ⟨s, a, b⟩ := (h1.and h2).exists
  exact absurd (hs s b) (not_lt.2 a)

lemma not_min_left {h : ℝ → ℝ} {t y : ℝ} (hty : y < t) (hs : ∀ s ∈ Ioo y t, h s < h t) : ¬ IsLocalMin h t := by
  intro hm
  have h1 : ∀ᶠ s in 𝓝[<] t, h t ≤ h s := Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  have h2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo y t := Ioo_mem_nhdsLT hty
  obtain ⟨s, a, b⟩ := (h1.and h2).exists
  exact absurd (hs s b) (not_lt.2 a)

/-- A set that is covered by finitely many sets with at most one point each. -/
lemma encard_le_of_cover {α ι : Type*} (S : Set α) (I : Finset ι) (X : ι → Set α)
    (hcov : ∀ t ∈ S, ∃ i ∈ I, t ∈ X i) (hsub : ∀ i ∈ I, (X i).Subsingleton) : S.encard ≤ I.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨i₀, -, -⟩ := hcov t₀ ht₀
  let f : α → ι := fun t => if ht : t ∈ S then (hcov t ht).choose else i₀
  have hf : ∀ t (ht : t ∈ S), f t ∈ I ∧ t ∈ X (f t) := by
    intro t ht
    have := (hcov t ht).choose_spec
    simp only [f, dif_pos ht]
    exact this
  have hmaps : MapsTo f S (I : Set ι) := fun t ht => (hf t ht).1
  have hinj : InjOn f S := by
    intro s hs t ht hst
    have h1 := (hf s hs).2
    rw [hst] at h1
    exact hsub _ (hf t ht).1 h1 (hf t ht).2
  calc S.encard ≤ (I : Set ι).encard := encard_le_encard_of_injOn hmaps hinj
    _ = I.card := encard_coe_eq_coe_finsetCard I

lemma exists_step (f : ℕ → ℝ) (t : ℝ) : ∀ k : ℕ, f 0 ≤ t → t < f k → ∃ j < k, f j ≤ t ∧ t < f (j + 1) := by
  intro k
  induction k with
  | zero => intro h0 hk; exact absurd hk (not_lt.2 h0)
  | succ n ih =>
    intro h0 hk
    by_cases hn : t < f n
    · obtain ⟨j, hj, h⟩ := ih h0 hn
      exact ⟨j, by omega, h⟩
    · exact ⟨n, by omega, not_lt.1 hn, hk⟩

namespace ClosedCurve

variable {K : ClosedCurve}

lemma height_periodic (K : ClosedCurve) : Function.Periodic K.height 1 := fun t => by
  simp only [height, K.periodic t]

lemma isLocalMax_one (h : IsLocalMax K.height 0) : IsLocalMax K.height 1 := by
  have ht : Tendsto (fun x : ℝ => x - 1) (𝓝 1) (𝓝 0) := by
    have : ContinuousAt (fun x : ℝ => x - 1) 1 := by fun_prop
    simpa [ContinuousAt] using this
  have h1 : K.height 1 = K.height 0 := by simpa using K.height_periodic 0
  have h2 : ∀ᶠ x in 𝓝 (1 : ℝ), K.height (x - 1) ≤ K.height 0 := ht.eventually h
  refine h2.mono fun x hx => ?_
  have h3 : K.height x = K.height (x - 1) := by
    have := K.height_periodic (x - 1)
    simpa using this
  rw [h3, h1]
  exact hx

namespace Pouring

variable {k : ℕ} (P : K.Pouring k)

include P

/-- The upper end of pour `j`. -/
noncomputable def top (j : ℕ) : ℝ := if K.height (P.a j) < K.height (P.b j) then P.b j else P.a j

/-- The lower end of pour `j`. -/
noncomputable def bot (j : ℕ) : ℝ := if K.height (P.a j) < K.height (P.b j) then P.a j else P.b j

lemma height_last : K.height (P.a k) = K.height (P.a 0) := by
  rw [P.a_last, P.a_zero]
  simpa using K.height_periodic 0

lemma a_lt_succ {j : ℕ} (hj : j < k) : P.a j < P.a (j + 1) := (P.a_lt_b j hj).trans (P.b_lt_a j hj)

lemma a_nonneg : ∀ j ≤ k, 0 ≤ P.a j := by
  intro j
  induction j with
  | zero => intro _; exact P.a_zero.ge
  | succ n ih => intro h; exact (ih (by omega)).trans (P.a_lt_succ (by omega)).le

lemma a_mono (j : ℕ) : ∀ m, j + m ≤ k → P.a j ≤ P.a (j + m) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ n ih => intro h; exact (ih (by omega)).trans (P.a_lt_succ (j := j + n) (by omega)).le

lemma a_le_one (j : ℕ) (hj : j ≤ k) : P.a j ≤ 1 := by
  have h := P.a_mono j (k - j) (by omega)
  rwa [Nat.add_sub_cancel' hj, P.a_last] at h

lemma cover {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ∃ j < k, P.a j ≤ t ∧ t < P.a (j + 1) :=
  exists_step P.a t k (by rw [P.a_zero]; exact ht.1) (by rw [P.a_last]; exact ht.2)

lemma a_mem_Icc {j : ℕ} (hj : j < k) : P.a j ∈ Icc (P.a j) (P.b j) := ⟨le_rfl, (P.a_lt_b j hj).le⟩
lemma b_mem_Icc {j : ℕ} (hj : j < k) : P.b j ∈ Icc (P.a j) (P.b j) := ⟨(P.a_lt_b j hj).le, le_rfl⟩

lemma mono_of_lt {j : ℕ} (hj : j < k) (h : K.height (P.a j) < K.height (P.b j)) :
    StrictMonoOn K.height (Icc (P.a j) (P.b j)) := by
  rcases P.pour j hj with h1 | h1
  · exact h1
  · exact absurd (h1 (P.a_mem_Icc hj) (P.b_mem_Icc hj) (P.a_lt_b j hj)) (not_lt.2 h.le)

lemma anti_of_not_lt {j : ℕ} (hj : j < k) (h : ¬ K.height (P.a j) < K.height (P.b j)) :
    StrictAntiOn K.height (Icc (P.a j) (P.b j)) := by
  rcases P.pour j hj with h1 | h1
  · exact absurd (h1 (P.a_mem_Icc hj) (P.b_mem_Icc hj) (P.a_lt_b j hj)) h
  · exact h1

lemma bot_lt_top {j : ℕ} (hj : j < k) : K.height (P.bot j) < K.height (P.top j) := by
  unfold bot top
  split_ifs with h
  · exact h
  · exact P.anti_of_not_lt hj h (P.a_mem_Icc hj) (P.b_mem_Icc hj) (P.a_lt_b j hj)

lemma top_mem {j : ℕ} (hj : j < k) : P.top j ∈ Icc (P.a j) (P.b j) := by
  unfold top
  split_ifs
  · exact P.b_mem_Icc hj
  · exact P.a_mem_Icc hj

lemma bot_mem {j : ℕ} (hj : j < k) : P.bot j ∈ Icc (P.a j) (P.b j) := by
  unfold bot
  split_ifs
  · exact P.a_mem_Icc hj
  · exact P.b_mem_Icc hj

lemma mem_unit {j : ℕ} (hj : j < k) {t : ℝ} (ht : t ∈ Icc (P.a j) (P.b j)) : t ∈ Ico (0 : ℝ) 1 :=
  ⟨(P.a_nonneg j hj.le).trans ht.1, ht.2.trans_lt ((P.b_lt_a j hj).trans_le (P.a_le_one (j + 1) hj))⟩

omit P in
/-- Inside a pour or a vertical segment there is no extremum. -/
lemma no_extremum {x y t : ℝ} (h : StrictMonoOn K.height (Icc x y) ∨ StrictAntiOn K.height (Icc x y))
    (ht : t ∈ Ioo x y) : ¬ IsLocalMax K.height t ∧ ¬ IsLocalMin K.height t := by
  have ht' : t ∈ Icc x y := ⟨ht.1.le, ht.2.le⟩
  have hr : ∀ s ∈ Ioo t y, s ∈ Icc x y := fun s hs => ⟨(ht.1.trans hs.1).le, hs.2.le⟩
  have hl : ∀ s ∈ Ioo x t, s ∈ Icc x y := fun s hs => ⟨hs.1.le, (hs.2.trans ht.2).le⟩
  rcases h with h | h
  · exact ⟨not_max_right ht.2 fun s hs => h ht' (hr s hs) hs.1, not_min_left ht.1 fun s hs => h (hl s hs) ht' hs.2⟩
  · exact ⟨not_max_left ht.1 fun s hs => h (hl s hs) ht' hs.2, not_min_right ht.2 fun s hs => h ht' (hr s hs) hs.1⟩

/-- Every high is at the upper end of a pour. -/
lemma high_at_top {t : ℝ} (ht : t ∈ K.highs) : ∃ j < k, t = P.top j := by
  obtain ⟨j, hj, h1, h2⟩ := P.cover ht.1
  refine ⟨j, hj, ?_⟩
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold top
    rw [if_neg]
    intro hlt
    refine not_max_right (P.a_lt_b j hj) (fun s hs => ?_) ht.2
    exact P.mono_of_lt hj hlt (P.a_mem_Icc hj) ⟨hs.1.le, hs.2.le⟩ hs.1
  · rcases lt_trichotomy t (P.b j) with h3 | h3 | h3
    · exact absurd ht.2 (no_extremum (P.pour j hj) ⟨h, h3⟩).1
    · subst h3
      unfold top
      rw [if_pos]
      by_contra hlt
      refine not_max_left (P.a_lt_b j hj) (fun s hs => ?_) ht.2
      exact P.anti_of_not_lt hj hlt ⟨hs.1.le, hs.2.le⟩ (P.b_mem_Icc hj) hs.2
    · exact absurd ht.2 (no_extremum (P.joint j hj) ⟨h3, h2⟩).1

/-- Every low is at the lower end of a pour. -/
lemma low_at_bot {t : ℝ} (ht : t ∈ K.lows) : ∃ j < k, t = P.bot j := by
  obtain ⟨j, hj, h1, h2⟩ := P.cover ht.1
  refine ⟨j, hj, ?_⟩
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold bot
    rw [if_pos]
    by_contra hlt
    refine not_min_right (P.a_lt_b j hj) (fun s hs => ?_) ht.2
    exact P.anti_of_not_lt hj hlt (P.a_mem_Icc hj) ⟨hs.1.le, hs.2.le⟩ hs.1
  · rcases lt_trichotomy t (P.b j) with h3 | h3 | h3
    · exact absurd ht.2 (no_extremum (P.pour j hj) ⟨h, h3⟩).2
    · subst h3
      unfold bot
      rw [if_neg]
      intro hlt
      refine not_min_left (P.a_lt_b j hj) (fun s hs => ?_) ht.2
      exact P.mono_of_lt hj hlt ⟨hs.1.le, hs.2.le⟩ (P.b_mem_Icc hj) hs.2
    · exact absurd ht.2 (no_extremum (P.joint j hj) ⟨h3, h2⟩).2

/-- Pours with different labels lie in different layers. -/
lemma layer {i j : ℕ} (hi : i < k) (hj : j < k) (hij : P.label i < P.label j) {s t : ℝ}
    (hs : s ∈ Icc (P.a i) (P.b i)) (ht : t ∈ Icc (P.a j) (P.b j)) : K.height s < K.height t := by
  have h1 := (P.slab i hi s hs).2
  have h2 := (P.slab j hj t ht).1
  have h3 : (P.label i : ℝ) + 1 ≤ P.label j := by exact_mod_cast hij
  linarith

lemma eq_of_height_eq {i j : ℕ} (hi : i < k) (hj : j < k) {s t : ℝ} (hs : s ∈ Icc (P.a i) (P.b i))
    (ht : t ∈ Icc (P.a j) (P.b j)) (h : K.height s = K.height t) : i = j := by
  apply P.label_inj i hi j hj
  rcases lt_trichotomy (P.label i) (P.label j) with h1 | h1 | h1
  · exact absurd h (P.layer hi hj h1 hs ht).ne
  · exact h1
  · exact absurd h (P.layer hj hi h1 ht hs).ne'

/-- The lowest of at least two pours has no high: whatever is joined to it lies above. -/
lemma label_ne_zero (hk : 2 ≤ k) {j : ℕ} (hj : j < k) (h : IsLocalMax K.height (P.top j)) : P.label j ≠ 0 := by
  intro h0
  have above : ∀ i < k, i ≠ j → ∀ t ∈ Icc (P.a i) (P.b i), ∀ s ∈ Icc (P.a j) (P.b j), K.height s < K.height t := by
    intro i hi hij t ht s hs
    refine P.layer hj hi ?_ hs ht
    rw [h0]
    exact Nat.pos_of_ne_zero fun h1 => hij (P.label_inj i hi j hj (by rw [h0, h1]))
  unfold top at h
  split_ifs at h with hup
  · -- the pour ends at its top, and the next pour lies above
    have hnext : K.height (P.b j) < K.height (P.a (j + 1)) := by
      rcases Nat.lt_or_ge (j + 1) k with h1 | h1
      · exact above (j + 1) h1 (by omega) _ (P.a_mem_Icc h1) _ (P.b_mem_Icc hj)
      · have h2 : j + 1 = k := by omega
        rw [h2, P.height_last]
        exact above 0 (by omega) (by omega) _ (P.a_mem_Icc (by omega)) _ (P.b_mem_Icc hj)
    have hl : P.b j ∈ Icc (P.b j) (P.a (j + 1)) := ⟨le_rfl, (P.b_lt_a j hj).le⟩
    have hr : P.a (j + 1) ∈ Icc (P.b j) (P.a (j + 1)) := ⟨(P.b_lt_a j hj).le, le_rfl⟩
    rcases P.joint j hj with hm | hm
    · exact not_max_right (P.b_lt_a j hj) (fun s hs => hm hl ⟨hs.1.le, hs.2.le⟩ hs.1) h
    · exact absurd (hm hl hr (P.b_lt_a j hj)) (not_lt.2 hnext.le)
  · -- the pour starts at its top, and the pour before it lies above
    obtain ⟨i, hi, hij, hh, hmax⟩ : ∃ i < k, i ≠ j ∧ K.height (P.a (i + 1)) = K.height (P.a j) ∧
        IsLocalMax K.height (P.a (i + 1)) := by
      rcases Nat.eq_zero_or_pos j with h1 | h1
      · subst h1
        refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
        · rw [Nat.sub_add_cancel (by omega), P.height_last]
        · rw [Nat.sub_add_cancel (by omega), P.a_last]
          rw [P.a_zero] at h
          exact isLocalMax_one h
      · refine ⟨j - 1, by omega, by omega, ?_, ?_⟩ <;> rw [Nat.sub_add_cancel h1]
        exact h
    have hprev : K.height (P.a (i + 1)) < K.height (P.b i) := by
      rw [hh]
      exact above i hi hij _ (P.b_mem_Icc hi) _ (P.a_mem_Icc hj)
    have hl : P.b i ∈ Icc (P.b i) (P.a (i + 1)) := ⟨le_rfl, (P.b_lt_a i hi).le⟩
    have hr : P.a (i + 1) ∈ Icc (P.b i) (P.a (i + 1)) := ⟨(P.b_lt_a i hi).le, le_rfl⟩
    rcases P.joint i hi with hm | hm
    · exact absurd (hm hl hr (P.b_lt_a i hi)) (not_lt.2 hprev.le)
    · exact not_max_left (P.b_lt_a i hi) (fun s hs => hm ⟨hs.1.le, hs.2.le⟩ hr hs.2) hmax

/-- `k` pours have at most `k` highs. -/
theorem highs_encard_le : K.highs.encard ≤ k := by
  have h := encard_le_of_cover K.highs (Finset.range k) (fun j => {P.top j})
    (fun t ht => by
      obtain ⟨j, hj, h⟩ := P.high_at_top ht
      exact ⟨j, Finset.mem_range.2 hj, h⟩)
    (fun j _ => subsingleton_singleton)
  simpa using h

/-- `k ≥ 2` pours have at most `k - 1` highs. -/
theorem highs_encard_le_pred (hk : 2 ≤ k) : K.highs.encard ≤ (k - 1 : ℕ) := by
  classical
  have h := encard_le_of_cover K.highs (((Finset.range k).filter fun j => P.label j ≠ 0).image P.label)
    (fun l => {t | ∃ j < k, P.label j = l ∧ t = P.top j})
    (fun t ht => by
      obtain ⟨j, hj, h⟩ := P.high_at_top ht
      refine ⟨P.label j, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩), j, hj, rfl, h⟩
      exact P.label_ne_zero hk hj (h ▸ ht.2))
    (fun l _ => by
      rintro s ⟨i, hi, h1, rfl⟩ t ⟨j, hj, h2, rfl⟩
      rw [P.label_inj i hi j hj (h1.trans h2.symm)])
  refine h.trans ?_
  have h2 : ((Finset.range k).filter fun j => P.label j ≠ 0).image P.label ⊆ (Finset.range k).erase 0 := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_erase.2 ⟨hj.2, Finset.mem_range.2 (P.label_lt j hj.1)⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at h3
  exact_mod_cast h3

/-! ### The formula -/

lemma highs_subset : K.highs ⊆ P.top '' {j | j < k} := fun t ht => by
  obtain ⟨j, hj, h⟩ := P.high_at_top ht
  exact ⟨j, hj, h.symm⟩

lemma lows_subset : K.lows ⊆ P.bot '' {j | j < k} := fun t ht => by
  obtain ⟨j, hj, h⟩ := P.low_at_bot ht
  exact ⟨j, hj, h.symm⟩

lemma highs_finite : K.highs.Finite := ((finite_lt_nat k).image _).subset P.highs_subset
lemma lows_finite : K.lows.Finite := ((finite_lt_nat k).image _).subset P.lows_subset

lemma linked_finite : K.linked.Finite := by
  refine ((P.lows_finite.image K.height).prod (P.highs_finite.image K.height)).subset ?_
  rintro ⟨u, v⟩ ⟨⟨-, hu, hv, -⟩, -⟩
  exact ⟨hu, hv⟩

/-- A pour with a low at its lower end and a high at its upper end makes a linked thick level. -/
lemma linked_of_both {j : ℕ} (hj : j < k) (hl : IsLocalMin K.height (P.bot j)) (hh : IsLocalMax K.height (P.top j)) :
    (K.height (P.bot j), K.height (P.top j)) ∈ K.linked := by
  have hlt := P.bot_lt_top hj
  have side : ∀ i < k, i ≠ j → ∀ x ∈ Icc (P.a i) (P.b i),
      K.height x < K.height (P.bot j) ∨ K.height (P.top j) < K.height x := by
    intro i hi hij x hx
    rcases lt_trichotomy (P.label i) (P.label j) with h | h | h
    · exact Or.inl (P.layer hi hj h hx (P.bot_mem hj))
    · exact absurd (P.label_inj i hi j hj h) hij
    · exact Or.inr (P.layer hj hi h (P.top_mem hj) hx)
  refine ⟨⟨hlt, ⟨_, ⟨P.mem_unit hj (P.bot_mem hj), hl⟩, rfl⟩, ⟨_, ⟨P.mem_unit hj (P.top_mem hj), hh⟩, rfl⟩, ?_⟩,
    P.bot j, P.top j, hl, hh, ?_, le_rfl, le_rfl, ?_, ?_⟩
  · rintro x (hx | hx) ⟨h1, h2⟩
    · obtain ⟨i, hi, rfl⟩ := P.high_at_top hx
      by_cases hij : i = j
      · subst hij; exact lt_irrefl _ h2
      · rcases side i hi hij _ (P.top_mem hi) with h | h
        · exact lt_asymm h h1
        · exact lt_asymm h h2
    · obtain ⟨i, hi, rfl⟩ := P.low_at_bot hx
      by_cases hij : i = j
      · subst hij; exact lt_irrefl _ h1
      · rcases side i hi hij _ (P.bot_mem hi) with h | h
        · exact lt_asymm h h1
        · exact lt_asymm h h2
  · unfold bot top
    split_ifs with h
    · exact Or.inl ⟨P.a_lt_b j hj, P.mono_of_lt hj h⟩
    · exact Or.inr ⟨P.a_lt_b j hj, P.anti_of_not_lt hj h⟩
  · rintro x hx ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := P.high_at_top hx
    by_cases hij : i = j
    · subst hij; exact absurd hlt (not_lt.2 h2)
    · rcases side i hi hij _ (P.top_mem hi) with h | h
      · exact absurd h (not_lt.2 h1)
      · exact absurd (hlt.trans h) (not_lt.2 h2)
  · rintro x hx ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := P.low_at_bot hx
    by_cases hij : i = j
    · subst hij; exact absurd hlt (not_lt.2 h1)
    · rcases side i hi hij _ (P.bot_mem hi) with h | h
      · exact absurd (h.trans hlt) (not_lt.2 h1)
      · exact absurd h (not_lt.2 h2)

/-- The lower half of the formula: lows + highs ≤ pours + linked thick levels. -/
theorem lows_add_highs_le : K.lows.ncard + K.highs.ncard ≤ k + K.linked.ncard := by
  classical
  let L := (Finset.range k).filter fun j => IsLocalMin K.height (P.bot j)
  let H := (Finset.range k).filter fun j => IsLocalMax K.height (P.top j)
  have hL : K.lows.ncard ≤ L.card := by
    have h1 : K.lows ⊆ ((L.image P.bot : Finset ℝ) : Set ℝ) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := P.low_at_bot ht
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ht.2⟩))
    have h2 := ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [ncard_coe_finset] at h2
    exact h2.trans Finset.card_image_le
  have hH : K.highs.ncard ≤ H.card := by
    have h1 : K.highs ⊆ ((H.image P.top : Finset ℝ) : Set ℝ) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := P.high_at_top ht
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ht.2⟩))
    have h2 := ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [ncard_coe_finset] at h2
    exact h2.trans Finset.card_image_le
  have hU : (L ∪ H).card ≤ k := by
    have : L ∪ H ⊆ Finset.range k := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    simpa using Finset.card_le_card this
  have hI : (L ∩ H).card ≤ K.linked.ncard := by
    let f : ℕ → ℝ × ℝ := fun j => (K.height (P.bot j), K.height (P.top j))
    have hf : InjOn f ((L ∩ H : Finset ℕ) : Set ℕ) := by
      intro i hi j hj hij
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hi)).1).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hj)).1).1
      exact P.eq_of_height_eq hi' hj' (P.bot_mem hi') (P.bot_mem hj') (congrArg Prod.fst hij)
    have h1 : (((L ∩ H).image f : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ K.linked := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hj
      exact P.linked_of_both (Finset.mem_range.1 (Finset.mem_filter.1 h1).1) (Finset.mem_filter.1 h1).2
        (Finset.mem_filter.1 h2).2
    have h2 := ncard_le_ncard h1 P.linked_finite
    rwa [ncard_coe_finset, Finset.card_image_of_injOn hf] at h2
  have := Finset.card_union_add_card_inter L H
  omega

/-! ### Level planes -/

/-- At a height that is not the height of an end of a pour, a level plane meets `k` pours in at most `2⌊(k+1)/2⌋`
points. -/
theorem level_encard_le {z : ℝ} (hz : ∀ j < k, K.height (P.a j) ≠ z ∧ K.height (P.b j) ≠ z) :
    (K.level z).encard ≤ (2 * ((k + 1) / 2) : ℕ) := by
  classical
  let α : ℕ → ℕ := fun j => if K.height (P.a j) < z then 1 else 0
  let β : ℕ → ℕ := fun j => if K.height (P.b j) < z then 1 else 0
  let A : Finset ℕ := (Finset.range k).filter fun j => α j ≠ β j
  let B : Finset ℕ := (Finset.range k).filter fun j => β j ≠ α (j + 1)
  have hαk : α k = α 0 := by simp only [α, P.height_last]
  have hza : ∀ j ≤ k, K.height (P.a j) ≠ z := by
    intro j hj
    rcases hj.eq_or_lt with h | h
    · subst h
      rw [P.height_last]
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        exact absurd (P.a_zero.symm.trans P.a_last) zero_ne_one
      · exact (hz 0 h0).1
    · exact (hz j h).1
  -- the plane meets a monotone piece at most once, and only if it separates the ends
  have piece : ∀ x y : ℝ, x < y → (StrictMonoOn K.height (Icc x y) ∨ StrictAntiOn K.height (Icc x y)) →
      K.height x ≠ z → K.height y ≠ z → ∀ t ∈ Icc x y, K.height t = z →
      (if K.height x < z then 1 else 0 : ℕ) ≠ (if K.height y < z then 1 else 0 : ℕ) := by
    intro x y hxy hm hx hy t ht htz
    have hx' : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
    have hy' : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
    have h1 : x < t := lt_of_le_of_ne ht.1 fun h => hx (h ▸ htz)
    have h2 : t < y := lt_of_le_of_ne ht.2 fun h => hy (h ▸ htz)
    rcases hm with hm | hm
    · have h3 := hm hx' ht h1
      have h4 := hm ht hy' h2
      rw [htz] at h3 h4
      rw [if_pos h3, if_neg (not_lt.2 h4.le)]
      exact one_ne_zero
    · have h3 := hm hx' ht h1
      have h4 := hm ht hy' h2
      rw [htz] at h3 h4
      rw [if_neg (not_lt.2 h3.le), if_pos h4]
      exact zero_ne_one
  have hcov := encard_le_of_cover (K.level z) (A.disjSum B)
    (Sum.elim (fun j => {t | t ∈ Icc (P.a j) (P.b j) ∧ K.height t = z})
      (fun j => {t | t ∈ Icc (P.b j) (P.a (j + 1)) ∧ K.height t = z}))
    (by
      rintro t ⟨ht, htz⟩
      obtain ⟨j, hj, h1, h2⟩ := P.cover ht
      rcases le_total t (P.b j) with h3 | h3
      · refine ⟨Sum.inl j, Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩), ⟨h1, h3⟩, htz⟩
        exact piece _ _ (P.a_lt_b j hj) (P.pour j hj) (hz j hj).1 (hz j hj).2 t ⟨h1, h3⟩ htz
      · refine ⟨Sum.inr j, Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩), ⟨h3, h2.le⟩, htz⟩
        exact piece _ _ (P.b_lt_a j hj) (P.joint j hj) (hz j hj).2 (hza (j + 1) hj) t ⟨h3, h2.le⟩ htz)
    (by
      rintro (j | j) hj s ⟨hs, hsz⟩ t ⟨ht, htz⟩
      · have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hj)).1
        rcases P.pour j hj' with hm | hm <;> exact hm.injOn hs ht (hsz.trans htz.symm)
      · have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hj)).1
        rcases P.joint j hj' with hm | hm <;> exact hm.injOn hs ht (hsz.trans htz.symm))
  refine hcov.trans ?_
  rw [Finset.card_disjSum]
  -- counting
  have hα : ∀ j, α j = 0 ∨ α j = 1 := fun j => by simp only [α]; split_ifs <;> simp
  have hβ : ∀ j, β j = 0 ∨ β j = 1 := fun j => by simp only [β]; split_ifs <;> simp
  have hA : A.card = ∑ j ∈ Finset.range k, (if α j ≠ β j then 1 else 0) := Finset.card_filter _ _
  have hB : B.card = ∑ j ∈ Finset.range k, (if β j ≠ α (j + 1) then 1 else 0) := Finset.card_filter _ _
  have hshift : ∑ j ∈ Finset.range k, α (j + 1) = ∑ j ∈ Finset.range k, α j := by
    have h1 := Finset.sum_range_succ α k
    have h2 := Finset.sum_range_succ' α k
    omega
  have hpar : ∑ j ∈ Finset.range k, α j + ∑ j ∈ Finset.range k, β j =
      2 * ∑ j ∈ Finset.range k, α j * β j + A.card := by
    rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hα j with h1 | h1 <;> rcases hβ j with h2 | h2 <;> simp [h1, h2]
  have hB1 : B.card ≤ ∑ j ∈ Finset.range k, β j + ∑ j ∈ Finset.range k, α (j + 1) := by
    rw [hB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases hα (j + 1) with h1 | h1 <;> rcases hβ j with h2 | h2 <;> simp [h1, h2]
  have hB2 : B.card + (∑ j ∈ Finset.range k, β j + ∑ j ∈ Finset.range k, α (j + 1)) ≤ 2 * k := by
    have h3 : 2 * k = ∑ _j ∈ Finset.range k, 2 := by simp [mul_comm]
    rw [h3, hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases hα (j + 1) with h1 | h1 <;> rcases hβ j with h2 | h2 <;> simp [h1, h2]
  have hA1 : A.card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    have between : ∀ i ∈ A, i < k ∧ (P.label i : ℝ) < z ∧ z < P.label i + 1 := by
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      have h1 := Finset.mem_range.1 h1
      have sa := P.slab i h1 _ (P.a_mem_Icc h1)
      have sb := P.slab i h1 _ (P.b_mem_Icc h1)
      refine ⟨h1, ?_⟩
      simp only [α, β] at h2
      split_ifs at h2 with h3 h4 h4
      · exact absurd rfl h2
      · exact ⟨by linarith, by linarith [not_lt.1 h4]⟩
      · exact ⟨by linarith, by linarith [not_lt.1 h3]⟩
      · exact absurd rfl h2
    obtain ⟨hi1, hi2, hi3⟩ := between i hi
    obtain ⟨hj1, hj2, hj3⟩ := between j hj
    apply P.label_inj i hi1 j hj1
    have h1 : (P.label i : ℝ) < P.label j + 1 := by linarith
    have h2 : (P.label j : ℝ) < P.label i + 1 := by linarith
    have h1' : P.label i < P.label j + 1 := by exact_mod_cast h1
    have h2' : P.label j < P.label i + 1 := by exact_mod_cast h2
    omega
  have : A.card + B.card ≤ 2 * ((k + 1) / 2) := by omega
  exact_mod_cast this

/-- All but finitely many level planes meet `k` pours in at most `2⌊(k+1)/2⌋` points. -/
theorem levels_finite : {z | ((2 * ((k + 1) / 2) : ℕ) : ℕ∞) < (K.level z).encard}.Finite := by
  refine (((finite_lt_nat k).image fun j => K.height (P.a j)).union
    ((finite_lt_nat k).image fun j => K.height (P.b j))).subset fun z hz => ?_
  by_contra h
  refine absurd (P.level_encard_le (z := z) fun j hj => ⟨fun h1 => h (Or.inl ⟨j, hj, h1⟩), fun h1 => h (Or.inr ⟨j, hj, h1⟩)⟩) ?_
  exact not_le.2 hz

/-! ### A poured curve is a position -/

theorem isPosition : K.IsPosition := by
  refine ⟨⟨2 * k, fun i => if i % 2 = 0 then P.a (i / 2) else P.b (i / 2), by simpa using P.a_zero, ?_, ?_⟩, ?_⟩
  · simpa using P.a_last
  · intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h1 : (i + 1) % 2 ≠ 0 := by omega
      have h2 : (i + 1) / 2 = i / 2 := by omega
      simp only [h, h1, h2, if_true, if_false]
      exact ⟨P.a_lt_b _ (by omega), P.pour _ (by omega)⟩
    · have h0 : i % 2 ≠ 0 := by omega
      have h1 : (i + 1) % 2 = 0 := by omega
      have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
      simp only [h0, h1, h2, if_true, if_false]
      exact ⟨P.b_lt_a _ (by omega), P.joint _ (by omega)⟩
  · intro x hx y hy hxy
    have loc : ∀ x ∈ K.highs ∪ K.lows, ∃ j < k, x = P.top j ∨ x = P.bot j := by
      rintro x (h | h)
      · obtain ⟨j, hj, h⟩ := P.high_at_top h; exact ⟨j, hj, Or.inl h⟩
      · obtain ⟨j, hj, h⟩ := P.low_at_bot h; exact ⟨j, hj, Or.inr h⟩
    obtain ⟨i, hi, h1⟩ := loc x hx
    obtain ⟨j, hj, h2⟩ := loc y hy
    have hij : i = j := by
      refine P.eq_of_height_eq hi hj ?_ ?_ hxy
      · rcases h1 with rfl | rfl; exacts [P.top_mem hi, P.bot_mem hi]
      · rcases h2 with rfl | rfl; exacts [P.top_mem hj, P.bot_mem hj]
    subst hij
    have := P.bot_lt_top hi
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · exact absurd hxy this.ne'
    · exact absurd hxy this.ne
    · rfl

end Pouring

end ClosedCurve
end PouringKnots
