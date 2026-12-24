import PouringKnots.Pours

/-!
# The upper half of the formula

Lows and highs are moved until every chosen strand joins two critical points that are next to each other in height.
-/

namespace PouringKnots

open Set Filter Topology

namespace ClosedCurve

variable {K : ClosedCurve} {n : ℕ}

lemma CanPour.of_same {K L : ClosedCurve} {k : ℕ} (h : SameKnot K L) (hL : L.CanPour k) : K.CanPour k := by
  obtain ⟨M, h1, h2⟩ := hL
  exact ⟨M, h.trans h1, h2⟩

namespace Strands

lemma exists_below (S : K.Strands n) (z : ℝ) : ∃ w < z, ∀ b, S.H b < z → S.H b < w := by
  have h1 : ∀ᶠ w in 𝓝[<] z, ∀ x ∈ range S.H, x < z → x < w := by
    refine (S.finite_H.eventually_all).2 fun x _ => ?_
    by_cases h : x < z
    · filter_upwards [Ioo_mem_nhdsLT h] with w hw _ using hw.1
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨w, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨w, h3, fun b => h2 _ ⟨b, rfl⟩⟩

lemma exists_above (S : K.Strands n) (z : ℝ) : ∃ w > z, ∀ b, z < S.H b → w < S.H b := by
  have h1 : ∀ᶠ w in 𝓝[>] z, ∀ x ∈ range S.H, z < x → w < x := by
    refine (S.finite_H.eventually_all).2 fun x _ => ?_
    by_cases h : z < x
    · filter_upwards [Ioo_mem_nhdsGT h] with w hw _ using hw.2
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨w, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨w, h3, fun b => h2 _ ⟨b, rfl⟩⟩

lemma exists_rep_H (S : K.Strands n) (b : ℤ) : ∃ b' ∈ Finset.Ico (0 : ℤ) n, (n : ℤ) ∣ b' - b ∧ S.H b' = S.H b := by
  obtain ⟨m, h1, h2⟩ := S.exists_rep 0 b
  exact ⟨b + m * n, Finset.mem_Ico.2 ⟨h1, by linarith⟩, ⟨m, by ring⟩, S.H_per b m⟩

/-- A low and a high have different heights. -/
lemma H_ne (S : K.Strands n) {a b : ℤ} (ha : Even a) (hb : Odd b) : S.H a ≠ S.H b := fun h =>
  Int.not_even_iff_odd.2 hb (S.even_of_dvd (S.inj b a h.symm) ha)

lemma H_lo_of_dvd (S : K.Strands n) {i j : ℤ} (h : (n : ℤ) ∣ i - j) : S.H (S.lo i) = S.H (S.lo j) := by
  apply S.H_eq_of_dvd
  have h' : (n : ℤ) ∣ j - i := by rw [← neg_sub]; exact (dvd_neg).2 h
  unfold lo
  split_ifs with h1 h2 h2
  · exact h
  · exact absurd (S.even_of_dvd h' h1) h2
  · exact absurd (S.even_of_dvd h h2) h1
  · rwa [add_sub_add_right_eq_sub]

lemma H_hi_of_dvd (S : K.Strands n) {i j : ℤ} (h : (n : ℤ) ∣ i - j) : S.H (S.hi i) = S.H (S.hi j) := by
  apply S.H_eq_of_dvd
  have h' : (n : ℤ) ∣ j - i := by rw [← neg_sub]; exact (dvd_neg).2 h
  unfold hi
  split_ifs with h1 h2 h2
  · rwa [add_sub_add_right_eq_sub]
  · exact absurd (S.even_of_dvd h' h1) h2
  · exact absurd (S.even_of_dvd h h2) h1
  · exact h

/-- A set of strands that can become pours: between the ends of a chosen strand all lows are below all highs, and the
height intervals of two chosen strands are disjoint. -/
structure Sel (S : K.Strands n) (A : Finset ℤ) : Prop where
  range : ∀ j ∈ A, 0 ≤ j ∧ j < n
  run : ∀ j ∈ A, ∀ a b, Even a → Odd b → S.H (S.lo j) < S.H b → S.H b < S.H a → S.H a < S.H (S.hi j) → False
  disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → S.H (S.hi i) < S.H (S.lo j) ∨ S.H (S.hi j) < S.H (S.lo i)

open Classical in
/-- The critical points between the ends of a strand. -/
noncomputable def btw (S : K.Strands n) (j : ℤ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) n).filter fun b => S.H (S.lo j) < S.H b ∧ S.H b < S.H (S.hi j)

/-- Moving one critical point out of all the intervals. -/
lemma Sel.move {S : K.Strands n} {A : Finset ℤ} (h : S.Sel A) {L : ClosedCurve} {S' : L.Strands n} {a j : ℤ}
    (hj : j ∈ A) (ha : S.H (S.lo j) < S.H a ∧ S.H a < S.H (S.hi j))
    (hother : ∀ b, ¬ (n : ℤ) ∣ b - a → S'.H b = S.H b)
    (hout : ∀ i ∈ A, S'.H a < S.H (S.lo i) ∨ S.H (S.hi i) < S'.H a) :
    S'.Sel A ∧ ∑ i ∈ A, (S'.btw i).card < ∑ i ∈ A, (S.btw i).card := by
  have ends : ∀ i ∈ A, S.H (S.lo i) ≠ S.H a ∧ S.H (S.hi i) ≠ S.H a := by
    intro i hi
    have h1 := S.H_lo_lt_hi i
    by_cases hij : i = j
    · subst hij
      exact ⟨ha.1.ne, ha.2.ne'⟩
    · rcases h.disj i hi j hj hij with h2 | h2
      · exact ⟨by linarith [ha.1] |> ne_of_lt, by linarith [ha.1] |> ne_of_lt⟩
      · exact ⟨by linarith [ha.2] |> ne_of_gt, by linarith [ha.2] |> ne_of_gt⟩
  have elo : ∀ i ∈ A, S'.H (S'.lo i) = S.H (S.lo i) := fun i hi =>
    hother (S.lo i) fun hd => (ends i hi).1 (S.H_eq_of_dvd hd)
  have ehi : ∀ i ∈ A, S'.H (S'.hi i) = S.H (S.hi i) := fun i hi =>
    hother (S.hi i) fun hd => (ends i hi).2 (S.H_eq_of_dvd hd)
  have inn : ∀ i ∈ A, ∀ b, S'.H (S'.lo i) < S'.H b → S'.H b < S'.H (S'.hi i) → ¬ (n : ℤ) ∣ b - a := by
    intro i hi b h1 h2 hd
    rw [elo i hi, S'.H_eq_of_dvd hd] at h1
    rw [ehi i hi, S'.H_eq_of_dvd hd] at h2
    rcases hout i hi with h3 | h3 <;> linarith
  have hsub : ∀ i ∈ A, S'.btw i ⊆ S.btw i := by
    intro i hi b hb
    unfold btw at hb ⊢
    rw [Finset.mem_filter] at hb ⊢
    have h1 := hother b (inn i hi b hb.2.1 hb.2.2)
    rw [elo i hi, ehi i hi, h1] at hb
    exact hb
  refine ⟨⟨h.range, fun i hi x y hx hy h1 h2 h3 => ?_, fun i hi i' hi' hii => ?_⟩,
    Finset.sum_lt_sum (fun i hi => Finset.card_le_card (hsub i hi)) ⟨j, hj, Finset.card_lt_card ?_⟩⟩
  · have e1 := hother y (inn i hi y h1 (h2.trans h3))
    have e2 := hother x (inn i hi x (h1.trans h2) h3)
    rw [elo i hi, e1] at h1
    rw [e1, e2] at h2
    rw [e2, ehi i hi] at h3
    exact h.run i hi x y hx hy h1 h2 h3
  · rw [elo i hi, ehi i hi, elo i' hi', ehi i' hi']
    exact h.disj i hi i' hi' hii
  · obtain ⟨a', ha1, ha2, ha3⟩ := S.exists_rep_H a
    refine (Finset.ssubset_iff_of_subset (hsub j hj)).2 ⟨a', ?_, fun hcon => ?_⟩
    · unfold btw
      exact Finset.mem_filter.2 ⟨ha1, by rw [ha3]; exact ha⟩
    · unfold btw at hcon
      have := (Finset.mem_filter.1 hcon).2
      exact inn j hj a' this.1 this.2 ha2

/-- Every chosen strand can be made to join two critical points that are next to each other in height. -/
theorem Sel.reach : ∀ (N : ℕ) {K : ClosedCurve} (S : K.Strands n) (A : Finset ℤ), S.Sel A →
    ∑ i ∈ A, (S.btw i).card ≤ N → ∃ (L : ClosedCurve) (S' : L.Strands n), SameKnot K L ∧ S'.Sel A ∧
      ∀ j ∈ A, ∀ b, ¬ (S'.H (S'.lo j) < S'.H b ∧ S'.H b < S'.H (S'.hi j)) := by
  intro N
  induction N with
  | zero =>
    intro K S A h hN
    refine ⟨K, S, sameKnot_refl K, h, fun j hj b hb => ?_⟩
    obtain ⟨b', h1, -, h2⟩ := S.exists_rep_H b
    have h3 : b' ∈ S.btw j := by
      unfold btw
      exact Finset.mem_filter.2 ⟨h1, by rw [h2]; exact hb⟩
    have h4 := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hN)) j hj
    rw [Finset.card_eq_zero] at h4
    rw [h4] at h3
    exact absurd h3 (Finset.notMem_empty b')
  | succ N ih =>
    intro K S A h hN
    by_cases hall : ∀ j ∈ A, ∀ b, ¬ (S.H (S.lo j) < S.H b ∧ S.H b < S.H (S.hi j))
    · exact ⟨K, S, sameKnot_refl K, h, hall⟩
    push Not at hall
    obtain ⟨j, hj, b₀, hb₀⟩ := hall
    have hmem : ∀ b, S.H (S.lo j) < S.H b → S.H b < S.H (S.hi j) → ∃ b' ∈ S.btw j, S.H b' = S.H b := by
      intro b h1 h2
      obtain ⟨b', h3, -, h4⟩ := S.exists_rep_H b
      refine ⟨b', ?_, h4⟩
      unfold btw
      exact Finset.mem_filter.2 ⟨h3, by rw [h4]; exact ⟨h1, h2⟩⟩
    have hof : ∀ b ∈ S.btw j, S.H (S.lo j) < S.H b ∧ S.H b < S.H (S.hi j) := by
      intro b hb
      unfold btw at hb
      exact (Finset.mem_filter.1 hb).2
    obtain ⟨b₁, hb₁, -⟩ := hmem b₀ hb₀.1 hb₀.2
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (S.btw j) S.H ⟨b₁, hb₁⟩
    have finish : ∀ (L : ClosedCurve) (S' : L.Strands n), SameKnot K L → S'.Sel A ∧
        ∑ i ∈ A, (S'.btw i).card < ∑ i ∈ A, (S.btw i).card → ∃ (L : ClosedCurve) (S' : L.Strands n), SameKnot K L ∧
        S'.Sel A ∧ ∀ j ∈ A, ∀ b, ¬ (S'.H (S'.lo j) < S'.H b ∧ S'.H b < S'.H (S'.hi j)) := by
      intro L S' hKL h'
      obtain ⟨M, S'', h1, h2, h3⟩ := ih S' A h'.1 (by omega)
      exact ⟨M, S'', hKL.trans h1, h2, h3⟩
    rcases Int.even_or_odd a with hae | hao
    · obtain ⟨w, hw, hw'⟩ := S.exists_below (S.H (S.lo j))
      obtain ⟨L, S', hKL, -, h1, h2, h3⟩ := exists_sink S hae (hof a ha).1 (fun b hb => by
        obtain ⟨b', hb1, hb2⟩ := hmem b hb.1 (hb.2.trans (hof a ha).2)
        have := hmin b' hb1
        rw [hb2] at this
        linarith [hb.2]) hw
      refine finish L S' hKL (h.move hj (hof a ha) h1 fun i hi => ?_)
      by_cases hij : i = j
      · rw [hij]; exact Or.inl h3
      · rcases h.disj i hi j hj hij with h4 | h4
        · exact Or.inr ((hw' _ h4).trans h2)
        · left; linarith [S.H_lo_lt_hi j]
    · obtain ⟨a', ha', hmax⟩ := Finset.exists_max_image (S.btw j) S.H ⟨b₁, hb₁⟩
      have hao' : Odd a' := by
        by_contra hcon
        have hae := Int.not_odd_iff_even.1 hcon
        exact h.run j hj a' a hae hao (hof a ha).1 (lt_of_le_of_ne (hmin a' ha') (S.H_ne hae hao).symm) (hof a' ha').2
      obtain ⟨w, hw, hw'⟩ := S.exists_above (S.H (S.hi j))
      obtain ⟨L, S', hKL, -, h1, h2, h3⟩ := exists_rise S hao' (hof a' ha').2 (fun b hb => by
        obtain ⟨b', hb1, hb2⟩ := hmem b ((hof a' ha').1.trans hb.1) hb.2
        have := hmax b' hb1
        rw [hb2] at this
        linarith [hb.1]) hw
      refine finish L S' hKL (h.move hj (hof a' ha') h1 fun i hi => ?_)
      by_cases hij : i = j
      · rw [hij]; exact Or.inr h3
      · rcases h.disj i hi j hj hij with h4 | h4
        · right; linarith [S.H_lo_lt_hi j]
        · exact Or.inl (h2.trans (hw' _ h4))

/-- **Pours from a selection.** -/
theorem Sel.canPour {S : K.Strands n} {A : Finset ℤ} (h : S.Sel A) : K.CanPour (n - A.card) := by
  classical
  obtain ⟨L, S', hKL, hS, hgood⟩ := Sel.reach _ S A h le_rfl
  have hn : (0 : ℤ) < n := by exact_mod_cast S.pos
  let G : ℤ → Prop := fun j => ∃ i ∈ A, (n : ℤ) ∣ j - i
  have hper : ∀ j m : ℤ, G (j + m * n) ↔ G j := by
    intro j m
    have e : ∀ i, (n : ℤ) ∣ j + m * n - i ↔ (n : ℤ) ∣ j - i := fun i => by
      rw [show j + m * n - i = j - i + m * n by ring]
      exact dvd_add_left (Dvd.intro_left m rfl)
    simp only [G, e]
  have hadj : ∀ j, G j → ¬ G (j + 1) := by
    rintro j ⟨i, hi, hd⟩ ⟨i', hi', hd'⟩
    by_cases hii : i = i'
    · subst hii
      have h1 : (n : ℤ) ∣ 1 := by
        have := dvd_sub hd' hd
        rwa [show j + 1 - i - (j - i) = 1 by ring] at this
      have h2 := Int.le_of_dvd one_pos h1
      have h3 := S.even
      have h4 : n = 1 := by omega
      rw [h4] at h3
      exact absurd h3 (by decide)
    · have h1 := S'.height_mem (j := j) (s := S'.t (j + 1)) ⟨(S'.lt j).le, le_rfl⟩
      have h2 := S'.height_mem (j := j + 1) (s := S'.t (j + 1)) ⟨le_rfl, (S'.lt _).le⟩
      rw [S'.H_lo_of_dvd hd, S'.H_hi_of_dvd hd] at h1
      rw [S'.H_lo_of_dvd hd', S'.H_hi_of_dvd hd'] at h2
      rcases hS.disj i hi i' hi' hii with h3 | h3
      · linarith [h1.2, h2.1]
      · linarith [h1.1, h2.2]
  obtain ⟨k, j₀, hk, hkc⟩ := S'.canPour G hper hadj (by
    rintro j ⟨i, hi, hd⟩ b
    rw [S'.H_lo_of_dvd hd, S'.H_hi_of_dvd hd]
    exact hgood i hi b)
  have hcard : A.card = ((Finset.range n).filter fun i : ℕ => G (j₀ + i)).card := by
    have hm : ∀ i : ℤ, (((i - j₀) % n).toNat : ℤ) = (i - j₀) % n := fun i =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
    have hd : ∀ i : ℤ, i - j₀ = (i - j₀) % n + (i - j₀) / n * n := fun i => by
      have := Int.emod_add_mul_ediv (i - j₀) n
      linarith [mul_comm (n : ℤ) ((i - j₀) / n)]
    refine Finset.card_bij (fun i _ => ((i - j₀) % n).toNat) (fun i hi => ?_) (fun i hi i' hi' hii => ?_) fun x hx => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, i, hi, ?_⟩
      · have := Int.emod_lt_of_pos (i - j₀) hn
        have := hm i
        omega
      · rw [hm]
        exact ⟨-((i - j₀) / n), by linarith [hd i, mul_comm (n : ℤ) ((i - j₀) / n)]⟩
    · have h1 : (i - j₀) % n = (i' - j₀) % n := by
        have h2 := congrArg (fun x : ℕ => (x : ℤ)) hii
        rwa [hm, hm] at h2
      have h3 : i = i' + ((i - j₀) / n - (i' - j₀) / n) * n := by linarith [hd i, hd i']
      exact rep_unique (h.range i hi).1 (h.range i hi).2 (h.range i' hi').1 (h.range i' hi').2 h3
    · obtain ⟨hx1, i, hi, m, hm'⟩ := Finset.mem_filter.1 hx
      refine ⟨i, hi, ?_⟩
      have h1 : i - j₀ = x + (-m) * n := by linarith [mul_comm (n : ℤ) m]
      have h2 : (i - j₀) % n = x := by
        rw [h1, Int.add_mul_emod_self_right]
        have := Finset.mem_range.1 hx1
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [h2, Int.toNat_natCast]
  have hk' : k = n - A.card := by omega
  rw [← hk']
  exact CanPour.of_same hKL hk

/-! ### The linked levels -/

lemma exists_linked_strand (S : K.Strands n) {p : ℝ × ℝ} (hp : p ∈ K.linked) : ∃ i : ℤ, (0 ≤ i ∧ i < n) ∧
    S.H (S.lo i) ≤ p.1 ∧ p.2 ≤ S.H (S.hi i) ∧ (∀ y, Odd y → ¬ (S.H (S.lo i) ≤ S.H y ∧ S.H y ≤ p.1)) ∧
      ∀ x, Even x → ¬ (p.2 ≤ S.H x ∧ S.H x ≤ S.H (S.hi i)) := by
  obtain ⟨-, s, t, hs, ht, hst, h1, h2, h3, h4⟩ := hp
  obtain ⟨js, hjs, rfl⟩ := S.exists_of_isMin hs
  obtain ⟨jt, hjt, rfl⟩ := S.exists_of_isMax ht
  obtain ⟨i, hi1, hi2⟩ : ∃ i, S.lo i = js ∧ S.hi i = jt := by
    rcases hst with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
    · have h5 := S.strictMono.lt_iff_lt.1 hlt
      have h6 : jt = js + 1 := by
        by_contra hcon
        have h7 : S.t (js + 1) < S.t jt := S.strictMono (by omega)
        refine not_max_right h7 (fun x hx => ?_) (S.isMax hjs.add_one)
        exact hm ⟨(S.lt js).le, h7.le⟩ ⟨((S.lt js).trans hx.1).le, hx.2.le⟩ hx.1
      exact ⟨js, if_pos hjs, by rw [h6]; exact if_pos hjs⟩
    · have h5 := S.strictMono.lt_iff_lt.1 hlt
      have hne := Int.not_even_iff_odd.2 hjt
      have h6 : js = jt + 1 := by
        by_contra hcon
        have h7 : S.t (jt + 1) < S.t js := S.strictMono (by omega)
        refine not_min_right h7 (fun x hx => ?_) (S.isMin hjt.add_one)
        exact hm ⟨(S.lt jt).le, h7.le⟩ ⟨((S.lt jt).trans hx.1).le, hx.2.le⟩ hx.1
      exact ⟨jt, by rw [h6]; exact if_neg hne, if_neg hne⟩
  obtain ⟨i', hi', hd, -⟩ := S.exists_rep_H i
  refine ⟨i', Finset.mem_Ico.1 hi', ?_⟩
  rw [S.H_lo_of_dvd hd, S.H_hi_of_dvd hd, hi1, hi2]
  refine ⟨h1, h2, fun y hy hy' => h3 _ (fract_mem_highs (S.isMax hy)) ?_, fun x hx hx' =>
    h4 _ (fract_mem_lows (S.isMin hx)) ?_⟩
  · rw [K.height_fract]; exact hy'
  · rw [K.height_fract]; exact hx'

lemma thick_facts (S : K.Strands n) {p : ℝ × ℝ} (hp : p ∈ K.linked) : p.1 < p.2 ∧ (∃ x, Even x ∧ p.1 = S.H x) ∧
    (∃ y, Odd y ∧ p.2 = S.H y) ∧ ∀ b, ¬ (p.1 < S.H b ∧ S.H b < p.2) := by
  obtain ⟨⟨h1, ⟨s, hs, hs'⟩, ⟨t, ht, ht'⟩, h4⟩, -⟩ := hp
  obtain ⟨x, hx, rfl⟩ := S.exists_of_isMin hs.2
  obtain ⟨y, hy, rfl⟩ := S.exists_of_isMax ht.2
  refine ⟨h1, ⟨x, hx, hs'.symm⟩, ⟨y, hy, ht'.symm⟩, fun b hb => ?_⟩
  have h5 : Int.fract (S.t b) ∈ K.highs ∪ K.lows := by
    rcases Int.even_or_odd b with h | h
    · exact Or.inr (fract_mem_lows (S.isMin h))
    · exact Or.inl (fract_mem_highs (S.isMax h))
  refine h4 _ h5 ?_
  rw [K.height_fract]; exact hb

/-- The linked levels give a selection. -/
theorem exists_sel_linked (S : K.Strands n) : ∃ A, S.Sel A ∧ A.card = K.linked.ncard := by
  classical
  choose! g hg1 hg2 hg3 hg4 hg5 using fun p (hp : p ∈ K.linked) => S.exists_linked_strand hp
  have hlt : ∀ p ∈ K.linked, ∀ p' ∈ K.linked, p.1 < p'.1 → S.H (S.hi (g p)) < S.H (S.lo (g p')) := by
    intro p hp p' hp' h
    obtain ⟨a1, -, ⟨y, hy, hy'⟩, a4⟩ := S.thick_facts hp
    obtain ⟨-, ⟨x, hx, hx'⟩, -, -⟩ := S.thick_facts hp'
    have h1 : p.2 < p'.1 := by
      rcases lt_trichotomy p.2 p'.1 with h2 | h2 | h2
      · exact h2
      · rw [hy', hx'] at h2; exact absurd h2.symm (S.H_ne hx hy)
      · rw [hx'] at h h2; exact absurd ⟨h, h2⟩ (a4 x)
    have h2 : S.H (S.hi (g p)) < p'.1 := by
      by_contra hcon
      rw [hx'] at hcon h1
      exact hg5 p hp x hx ⟨h1.le, not_lt.1 hcon⟩
    by_contra hcon
    exact hg4 p' hp' _ (S.hi_odd _) ⟨not_lt.1 hcon, h2.le⟩
  have heq : ∀ p ∈ K.linked, ∀ p' ∈ K.linked, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    obtain ⟨a1, -, ⟨y, hy, hy'⟩, a4⟩ := S.thick_facts hp
    obtain ⟨b1, -, ⟨y', hy2, hy2'⟩, b4⟩ := S.thick_facts hp'
    refine Prod.ext h ?_
    rcases lt_trichotomy p.2 p'.2 with h2 | h2 | h2
    · exact absurd ⟨by rw [← hy', ← h]; exact a1, by rw [← hy']; exact h2⟩ (b4 y)
    · exact h2
    · exact absurd ⟨by rw [← hy2', h]; exact b1, by rw [← hy2']; exact h2⟩ (a4 y')
  have hinj : InjOn g K.linked := by
    intro p hp p' hp' h
    rcases lt_trichotomy p.1 p'.1 with h2 | h2 | h2
    · have := hlt p hp p' hp' h2
      rw [h] at this
      exact absurd (S.H_lo_lt_hi _) (not_lt.2 this.le)
    · exact heq p hp p' hp' h2
    · have := hlt p' hp' p hp h2
      rw [h] at this
      exact absurd (S.H_lo_lt_hi _) (not_lt.2 this.le)
  have hfin : (g '' K.linked).Finite := (finite_Ico (0 : ℤ) n).subset (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hg1 p hp).1, (hg1 p hp).2⟩)
  refine ⟨hfin.toFinset, ⟨fun j hj => ?_, fun j hj a b ha hb h1 h2 h3 => ?_, fun i hi j hj hij => ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hfin.mem_toFinset.1 hj
    exact hg1 p hp
  · obtain ⟨p, hp, rfl⟩ := hfin.mem_toFinset.1 hj
    obtain ⟨-, -, -, a4⟩ := S.thick_facts hp
    have h4 : p.1 < S.H b := by
      by_contra hcon
      exact hg4 p hp b hb ⟨h1.le, not_lt.1 hcon⟩
    have h5 : S.H a < p.2 := by
      by_contra hcon
      exact hg5 p hp a ha ⟨not_lt.1 hcon, h3.le⟩
    exact a4 a ⟨h4.trans h2, h5⟩
  · obtain ⟨p, hp, rfl⟩ := hfin.mem_toFinset.1 hi
    obtain ⟨p', hp', rfl⟩ := hfin.mem_toFinset.1 hj
    rcases lt_trichotomy p.1 p'.1 with h2 | h2 | h2
    · exact Or.inl (hlt p hp p' hp' h2)
    · exact absurd (congrArg g (heq p hp p' hp' h2)) hij
    · exact Or.inr (hlt p' hp' p hp h2)
  · rw [← ncard_coe_finset, hfin.coe_toFinset, hinj.ncard_image]

/-! ### All lows below all highs -/

open Classical in
/-- The pairs of a high and a low above it. -/
noncomputable def bad (S : K.Strands n) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n).filter fun x => Even x.1 ∧ Odd x.2 ∧ S.H x.2 < S.H x.1

/-- All lows can be pushed below all highs. -/
theorem exists_bridge : ∀ (N : ℕ) {K : ClosedCurve} (S : K.Strands n), S.bad.card ≤ N →
    ∃ (L : ClosedCurve) (S' : L.Strands n), SameKnot K L ∧ ∀ a b, Even a → Odd b → S'.H a < S'.H b := by
  classical
  intro N
  induction N with
  | zero =>
    intro K S hN
    refine ⟨K, S, sameKnot_refl K, fun a b ha hb => ?_⟩
    by_contra hcon
    obtain ⟨a', h1, h2, h3⟩ := S.exists_rep_H a
    obtain ⟨b', h4, h5, h6⟩ := S.exists_rep_H b
    have hb' : Odd b' := by
      by_contra h7
      have h8 : (n : ℤ) ∣ b - b' := by rw [← neg_sub]; exact (dvd_neg).2 h5
      exact Int.not_even_iff_odd.2 hb (S.even_of_dvd h8 (Int.not_odd_iff_even.1 h7))
    have h7 : (a', b') ∈ S.bad := by
      unfold bad
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h4⟩, S.even_of_dvd h2 ha, hb', ?_⟩
      dsimp only
      rw [h3, h6]
      exact lt_of_le_of_ne (not_lt.1 hcon) (S.H_ne ha hb).symm
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hN)] at h7
    exact absurd h7 (Finset.notMem_empty _)
  | succ N ih =>
    intro K S hN
    by_cases hall : ∀ a b, Even a → Odd b → S.H a < S.H b
    · exact ⟨K, S, sameKnot_refl K, hall⟩
    push Not at hall
    obtain ⟨a₀, b₀, ha₀, hb₀, hab⟩ := hall
    -- the lowest low above some high
    let U := (Finset.Ico (0 : ℤ) n).filter fun a => Even a ∧ ∃ b, Odd b ∧ S.H b < S.H a
    have hU : ∀ a b, Even a → Odd b → S.H b < S.H a → ∃ a' ∈ U, S.H a' = S.H a := by
      intro a b ha hb h
      obtain ⟨a', h1, h2, h3⟩ := S.exists_rep_H a
      exact ⟨a', Finset.mem_filter.2 ⟨h1, S.even_of_dvd h2 ha, b, hb, by rw [h3]; exact h⟩, h3⟩
    obtain ⟨a₁, ha₁, -⟩ := hU a₀ b₀ ha₀ hb₀ (lt_of_le_of_ne hab (S.H_ne ha₀ hb₀).symm)
    obtain ⟨a, haU, hmin⟩ := Finset.exists_min_image U S.H ⟨a₁, ha₁⟩
    obtain ⟨haI, hae, b, hb, hba⟩ := Finset.mem_filter.1 haU
    -- the critical point just below it
    let V := (Finset.Ico (0 : ℤ) n).filter fun c => S.H c < S.H a
    obtain ⟨b', hb1, -, hb2⟩ := S.exists_rep_H b
    obtain ⟨c, hcV, hmax⟩ := Finset.exists_max_image V S.H ⟨b', Finset.mem_filter.2 ⟨hb1, by rw [hb2]; exact hba⟩⟩
    obtain ⟨hcI, hca⟩ := Finset.mem_filter.1 hcV
    have hmax' : ∀ d, S.H d < S.H a → S.H d ≤ S.H c := by
      intro d hd
      obtain ⟨d', hd1, -, hd2⟩ := S.exists_rep_H d
      rw [← hd2]
      exact hmax d' (Finset.mem_filter.2 ⟨hd1, by rw [hd2]; exact hd⟩)
    have hco : Odd c := by
      by_contra hcon
      have hce := Int.not_odd_iff_even.1 hcon
      obtain ⟨c', hc1, hc2⟩ := hU c b hce hb (lt_of_le_of_ne (hmax' b hba) (S.H_ne hce hb).symm)
      have := hmin c' hc1
      rw [hc2] at this
      linarith
    obtain ⟨L, S', hKL, -, h1, -, h3⟩ := exists_sink S hae hca (fun d hd => absurd (hmax' d hd.2) (not_le.2 hd.1))
      (w := S.H c - 1) (by linarith)
    have hodd : ∀ y, Odd y → S'.H y = S.H y := fun y hy =>
      h1 y fun hd => Int.not_even_iff_odd.2 hy (S.even_of_dvd hd hae)
    have hss : S'.bad ⊂ S.bad := by
      have hsub : S'.bad ⊆ S.bad := by
        rintro ⟨x, y⟩ hxy
        unfold bad at hxy ⊢
        rw [Finset.mem_filter] at hxy ⊢
        obtain ⟨h4, h5, h6, h7⟩ := hxy
        refine ⟨h4, h5, h6, ?_⟩
        dsimp only at h5 h6 h7 ⊢
        rw [hodd y h6] at h7
        by_cases hd : (n : ℤ) ∣ x - a
        · rw [S'.H_eq_of_dvd hd] at h7
          rw [S.H_eq_of_dvd hd]
          linarith
        · rwa [h1 x hd] at h7
      refine (Finset.ssubset_iff_of_subset hsub).2 ⟨(a, c), ?_, fun hcon => ?_⟩
      · unfold bad
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haI, hcI⟩, hae, hco, hca⟩
      · unfold bad at hcon
        have h4 := (Finset.mem_filter.1 hcon).2.2.2
        dsimp only at h4
        rw [hodd c hco] at h4
        linarith
    have := Finset.card_lt_card hss
    obtain ⟨M, S'', h4, h5⟩ := ih S' (by omega)
    exact ⟨M, S'', hKL.trans h4, h5⟩

/-- One pour can always be saved. -/
theorem canPour_sub_one (S : K.Strands n) : K.CanPour (n - 1) := by
  obtain ⟨L, S', hKL, h⟩ := exists_bridge _ S le_rfl
  have hsel : S'.Sel {0} := by
    refine ⟨fun j hj => ?_, fun j _ a b ha hb _ h2 _ => ?_, fun i hi j hj hij => ?_⟩
    · rw [Finset.mem_singleton.1 hj]
      exact ⟨le_rfl, by exact_mod_cast S.pos⟩
    · exact absurd (h a b ha hb) (not_lt.2 h2.le)
    · exact absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm) hij
  have := hsel.canPour
  rw [Finset.card_singleton] at this
  exact CanPour.of_same hKL this

end Strands

/-! ### The theorems -/

/-- A position with `M` highs and `r` linked levels can be laid down in `2M - r` pours. -/
theorem IsPosition.canPour (h : K.IsPosition) : K.CanPour (2 * K.highs.ncard - K.linked.ncard) := by
  obtain ⟨n, ⟨S⟩⟩ := h.exists_strands
  obtain ⟨A, hA, hc⟩ := S.exists_sel_linked
  have := hA.canPour
  rwa [hc, ← S.two_mul_highs.2] at this

lemma IsPosition.finite_highs (h : K.IsPosition) : K.highs.Finite := by
  obtain ⟨n, ⟨S⟩⟩ := h.exists_strands
  exact S.two_mul_highs.1

/-- A knot can be poured if and only if it has a position. -/
theorem exists_canPour_iff : (∃ k, K.CanPour k) ↔ ∃ L, SameKnot K L ∧ L.IsPosition := by
  constructor
  · rintro ⟨k, L, hL, ⟨P⟩⟩
    exact ⟨L, hL, P.isPosition⟩
  · rintro ⟨L, hL, hp⟩
    exact ⟨_, CanPour.of_same hL hp.canPour⟩

/-- **Theorem A.** The pour number is the least value of `2M - r` over all positions of the knot. -/
theorem pourNumber_eq_linkedCount (h : ∃ L, SameKnot K L ∧ L.IsPosition) : K.pourNumber = K.linkedCount := by
  refine le_antisymm ?_ (linkedCount_le_pourNumber (exists_canPour_iff.2 h))
  obtain ⟨L, hL, hp⟩ := h
  have hne : {n | ∃ L, SameKnot K L ∧ L.IsPosition ∧ L.highs.Finite ∧
      n = 2 * L.highs.ncard - L.linked.ncard}.Nonempty := ⟨_, L, hL, hp, hp.finite_highs, rfl⟩
  obtain ⟨M, hM, hMp, -, he⟩ := Nat.sInf_mem hne
  have h1 := CanPour.of_same hM hMp.canPour
  rw [← he] at h1
  exact Nat.sInf_le h1

lemma bridgeNumber_spec (h : ∃ L, SameKnot K L ∧ L.IsPosition) :
    ∃ L, SameKnot K L ∧ L.IsPosition ∧ L.highs.encard = K.bridgeNumber := by
  obtain ⟨L, hL, hp⟩ := h
  have hne : {n : ℕ | ∃ L, SameKnot K L ∧ L.IsPosition ∧ L.highs.encard = n}.Nonempty :=
    ⟨L.highs.ncard, L, hL, hp, hp.finite_highs.cast_ncard_eq.symm⟩
  exact Nat.sInf_mem hne

/-- **Theorem B(1), upper bound.** -/
theorem pourNumber_le (h : ∃ L, SameKnot K L ∧ L.IsPosition) : K.pourNumber ≤ 2 * K.bridgeNumber - 1 := by
  obtain ⟨L, hL, hp, hb⟩ := bridgeNumber_spec h
  obtain ⟨n, ⟨S⟩⟩ := hp.exists_strands
  have h1 := S.two_mul_highs
  rw [← h1.1.cast_ncard_eq] at hb
  have h2 : L.highs.ncard = K.bridgeNumber := by exact_mod_cast hb
  rw [← h2, h1.2]
  exact Nat.sInf_le (CanPour.of_same hL S.canPour_sub_one)

/-- **Theorem B(1).** -/
theorem pourNumber_bounds (h : ∃ L, SameKnot K L ∧ L.IsPosition) (hb : 2 ≤ K.bridgeNumber) :
    K.bridgeNumber + 1 ≤ K.pourNumber ∧ K.pourNumber ≤ 2 * K.bridgeNumber - 1 :=
  ⟨bridgeNumber_lt_pourNumber (exists_canPour_iff.2 h) hb, pourNumber_le h⟩

/-- Three pours are enough exactly for the knots with bridge number two. -/
theorem pourNumber_eq_three_iff (h : ∃ L, SameKnot K L ∧ L.IsPosition) (hb : 2 ≤ K.bridgeNumber) :
    K.pourNumber = 3 ↔ K.bridgeNumber = 2 := by
  have := pourNumber_bounds h hb
  omega

/-- **Theorem C(1), last step.** If the trunk is twice the bridge number, then `2b - 1` pours are needed. The hypothesis
is Ozawa's theorem for meridionally small knots. -/
theorem pourNumber_eq_of_trunk (h : ∃ L, SameKnot K L ∧ L.IsPosition) (htrunk : K.trunk = 2 * K.bridgeNumber) :
    K.pourNumber = 2 * K.bridgeNumber - 1 :=
  pourNumber_eq_of_trunk_eq (exists_canPour_iff.2 h) htrunk (pourNumber_le h)

end ClosedCurve
end PouringKnots
