import Mathlib

/-!
# Continuous families of homeomorphisms, and straightening of strands

The main result is `exists_track`: finitely many points that move in a normed space without meeting are carried along by
a continuous family of homeomorphisms.
-/

namespace PouringKnots

open Set Filter Topology

/-- A family of homeomorphisms of `X` that depends continuously on a parameter in `A`, together with the inverses. -/
structure Fam (A X : Type*) [TopologicalSpace A] [TopologicalSpace X] where
  f : A → X → X
  g : A → X → X
  cf : Continuous fun p : A × X => f p.1 p.2
  cg : Continuous fun p : A × X => g p.1 p.2
  gf : ∀ a x, g a (f a x) = x
  fg : ∀ a x, f a (g a x) = x

namespace Fam

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

lemma cont_f (F : Fam A X) {u : B → A} {v : B → X} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun b => F.f (u b) (v b) := F.cf.comp (hu.prodMk hv)

lemma cont_g (F : Fam A X) {u : B → A} {v : B → X} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun b => F.g (u b) (v b) := F.cg.comp (hu.prodMk hv)

/-- The inverse family. -/
def inv (F : Fam A X) : Fam A X := ⟨F.g, F.f, F.cg, F.cf, F.fg, F.gf⟩

/-- First `G`, then `F`. -/
def comp (F G : Fam A X) : Fam A X where
  f a x := F.f a (G.f a x)
  g a x := G.g a (F.g a x)
  cf := F.cont_f continuous_fst G.cf
  cg := G.cont_g continuous_fst F.cg
  gf a x := by rw [F.gf, G.gf]
  fg a x := by rw [G.fg, F.fg]

/-- Change of the parameter. -/
def reparam (F : Fam A X) (u : B → A) (hu : Continuous u) : Fam B X where
  f b x := F.f (u b) x
  g b x := F.g (u b) x
  cf := F.cont_f (hu.comp continuous_fst) continuous_snd
  cg := F.cont_g (hu.comp continuous_fst) continuous_snd
  gf _ x := F.gf _ x
  fg _ x := F.fg _ x

lemma inj (F : Fam A X) (a : A) : Function.Injective (F.f a) := fun x y h => by
  rw [← F.gf a x, h, F.gf]

lemma inj_g (F : Fam A X) (a : A) : Function.Injective (F.g a) := fun x y h => by
  rw [← F.fg a x, h, F.fg]

/-- A continuous family of increasing bijections of the line. -/
noncomputable def ofMono (u : A → ℝ → ℝ) (hu : Continuous fun p : A × ℝ => u p.1 p.2) (hm : ∀ a, StrictMono (u a))
    (hs : ∀ a, Function.Surjective (u a)) : Fam A ℝ where
  f := u
  g a y := (hs a y).choose
  cf := hu
  cg := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, y⟩
    have key : ∀ b z, u b (hs b z).choose = z := fun b z => (hs b z).choose_spec
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · have h1 : u a l < y := by rw [← key a y]; exact hm a hl
      have h2 : ∀ᶠ p : A × ℝ in 𝓝 (a, y), u p.1 l < p.2 :=
        (hu.comp (continuous_fst.prodMk continuous_const)).continuousAt.eventually_lt continuousAt_snd h1
      filter_upwards [h2] with p hp
      rw [← key p.1 p.2] at hp
      exact (hm p.1).lt_iff_lt.1 hp
    · have h1 : y < u a l := by rw [← key a y]; exact hm a hl
      have h2 : ∀ᶠ p : A × ℝ in 𝓝 (a, y), p.2 < u p.1 l :=
        continuousAt_snd.eventually_lt (hu.comp (continuous_fst.prodMk continuous_const)).continuousAt h1
      filter_upwards [h2] with p hp
      rw [← key p.1 p.2] at hp
      exact (hm p.1).lt_iff_lt.1 hp
  gf a x := (hm a).injective (hs a (u a x)).choose_spec
  fg a y := (hs a y).choose_spec

section Lip

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma contr {d : E → E} (hl : LipschitzWith (1 / 2) d) (y : E) : ContractingWith (1 / 2) fun x => y - d x := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  rw [dist_sub_left]
  exact hl.dist_le_mul x z

omit [CompleteSpace E] in
lemma expand {d : E → E} (hl : LipschitzWith (1 / 2) d) (x y : E) : ‖x - y‖ ≤ 2 * ‖(x + d x) - (y + d y)‖ := by
  have h1 := hl.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 : ‖x - y‖ ≤ ‖(x + d x) - (y + d y)‖ + ‖d x - d y‖ := by
    have : x - y = ((x + d x) - (y + d y)) - (d x - d y) := by abel
    calc ‖x - y‖ = ‖((x + d x) - (y + d y)) - (d x - d y)‖ := by rw [← this]
      _ ≤ _ := norm_sub_le _ _
  push_cast at h1
  linarith

/-- A continuous family of small Lipschitz perturbations of the identity. -/
noncomputable def ofLip (d : A → E → E) (hd : Continuous fun p : A × E => d p.1 p.2)
    (hl : ∀ a, LipschitzWith (1 / 2) (d a)) : Fam A E where
  f a x := x + d a x
  g a y := (contr (hl a) y).fixedPoint
  cf := continuous_snd.add hd
  cg := by
    have key : ∀ a y, (contr (hl a) y).fixedPoint + d a (contr (hl a) y).fixedPoint = y := fun a y => by
      have h : y - d a (contr (hl a) y).fixedPoint = _ := (contr (hl a) y).fixedPoint_isFixedPt
      rw [← h]; rw [h]; exact (eq_sub_iff_add_eq.1 h.symm)
    rw [continuous_iff_continuousAt]
    rintro ⟨a, y⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    set x := (contr (hl a) y).fixedPoint with hx
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun p : A × E => 2 * ‖p.2 - (x + d p.1 x)‖) (fun p => ?_) ?_
    · have h := expand (hl p.1) (contr (hl p.1) p.2).fixedPoint x
      rwa [key] at h
    · have h1 : Continuous fun p : A × E => 2 * ‖p.2 - (x + d p.1 x)‖ :=
        continuous_const.mul (continuous_snd.sub (continuous_const.add
          (hd.comp (continuous_fst.prodMk continuous_const)))).norm
      have h2 := h1.tendsto (a, y)
      simp only [hx, key, sub_self, norm_zero, mul_zero] at h2
      exact h2
  gf a x := by
    refine ((contr (hl a) (x + d a x)).fixedPoint_unique ?_).symm
    exact add_sub_cancel_right x (d a x)
  fg a y := by
    have h : y - d a (contr (hl a) y).fixedPoint = _ := (contr (hl a) y).fixedPoint_isFixedPt
    exact eq_sub_iff_add_eq.1 h.symm

end Lip

end Fam

/-! ### Straightening -/

section Track

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] (γ : ι → ℝ → E) (u v : ι → ℝ)

/-- On the heights in `[a,b]` some family of homeomorphisms makes every strand constant. -/
def Tr (a b : ℝ) : Prop := ∃ F : Fam ℝ E, ∀ i, ∀ h ∈ Icc a b, ∀ h' ∈ Icc a b, h ∈ Icc (u i) (v i) →
  h' ∈ Icc (u i) (v i) → F.g h (γ i h) = F.g h' (γ i h')

variable {γ u v}

omit [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι] in
lemma Tr.trans {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h1 : Tr γ u v a b) (h2 : Tr γ u v b c) : Tr γ u v a c := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨G, hG⟩ := h2
  let F' := F.reparam (fun h => min h b) (by fun_prop)
  let G' := G.reparam (fun h => max h b) (by fun_prop)
  let G₀ : Fam ℝ E := G.reparam (fun _ => b) continuous_const
  have e : ∀ h x, (G'.comp (G₀.inv.comp F')).g h x = F.g (min h b) (G.f b (G.g (max h b) x)) := fun _ _ => rfl
  refine ⟨G'.comp (G₀.inv.comp F'), fun i => ?_⟩
  have low : ∀ h ∈ Icc a b, (G'.comp (G₀.inv.comp F')).g h (γ i h) = F.g h (γ i h) := by
    intro h hh
    rw [e, min_eq_left hh.2, max_eq_right hh.2, G.fg]
  have high : ∀ h ∈ Icc b c, h ∈ Icc (u i) (v i) → b ∈ Icc (u i) (v i) →
      (G'.comp (G₀.inv.comp F')).g h (γ i h) = F.g b (γ i b) := by
    intro h hh hi hb
    rw [e, min_eq_right hh.1, max_eq_left hh.1, hG i h hh b ⟨le_rfl, hbc⟩ hi hb, G.fg]
  have high' : ∀ h ∈ Icc b c, ∀ h' ∈ Icc b c, h ∈ Icc (u i) (v i) → h' ∈ Icc (u i) (v i) →
      (G'.comp (G₀.inv.comp F')).g h (γ i h) = (G'.comp (G₀.inv.comp F')).g h' (γ i h') := by
    intro h hh h' hh' hi hi'
    rw [e, e, min_eq_right hh.1, max_eq_left hh.1, min_eq_right hh'.1, max_eq_left hh'.1, hG i h hh h' hh' hi hi']
  intro h hh h' hh' hi hi'
  rcases le_total h b with h1 | h1 <;> rcases le_total h' b with h2 | h2
  · rw [low h ⟨hh.1, h1⟩, low h' ⟨hh'.1, h2⟩]
    exact hF i h ⟨hh.1, h1⟩ h' ⟨hh'.1, h2⟩ hi hi'
  · have hb : b ∈ Icc (u i) (v i) := ⟨hi.1.trans h1, h2.trans hi'.2⟩
    rw [low h ⟨hh.1, h1⟩, high h' ⟨h2, hh'.2⟩ hi' hb]
    exact hF i h ⟨hh.1, h1⟩ b ⟨hab, le_rfl⟩ hi hb
  · have hb : b ∈ Icc (u i) (v i) := ⟨hi'.1.trans h2, h1.trans hi.2⟩
    rw [low h' ⟨hh'.1, h2⟩, high h ⟨h1, hh.2⟩ hi hb]
    exact hF i b ⟨hab, le_rfl⟩ h' ⟨hh'.1, h2⟩ hb hi'
  · exact high' h ⟨h1, hh.2⟩ h' ⟨h2, hh'.2⟩ hi hi'

omit [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι] in
lemma Tr.mono {a b a' b' : ℝ} (h : Tr γ u v a b) (ha : a ≤ a') (hb : b' ≤ b) : Tr γ u v a' b' := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun i h hh h' hh' => hF i h ⟨ha.trans hh.1, hh.2.trans hb⟩ h' ⟨ha.trans hh'.1, hh'.2.trans hb⟩⟩

/-- Two strands that are present together on an interval of positive length do not meet. -/
def Apart (γ : ι → ℝ → E) (u v : ι → ℝ) : Prop := ∀ i j, i ≠ j → u j < v i → u i < v j →
  ∀ h, h ∈ Icc (u i) (v i) → h ∈ Icc (u j) (v j) → γ i h ≠ γ j h

/-- Straightening near one height. -/
lemma exists_local (hc : ∀ i, Continuous (γ i)) (hd : Apart γ u v) (z : ℝ) :
    ∃ ε > 0, Tr γ u v (z - ε) (z + ε) := by
  classical
  let Act : Finset ι := Finset.univ.filter fun i => z ∈ Icc (u i) (v i)
  -- a distance between the different points at height `z`
  obtain ⟨ρ, hρ, hρd⟩ : ∃ ρ > 0, ∀ i j, γ i z ≠ γ j z → ρ ≤ ‖γ i z - γ j z‖ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, γ i z ≠ γ j z → ρ ≤ ‖γ i z - γ j z‖ := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases h : γ i z = γ j z
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have h2 : 0 < ‖γ i z - γ j z‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
        filter_upwards [Ioo_mem_nhdsGT h2] with ρ hρ _ using hρ.2.le
    obtain ⟨ρ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h2⟩
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let cl : ι → ℝ → ℝ := fun i h => max (u i) (min (v i) h)
  have hcl : ∀ i, Continuous (cl i) := fun i => by fun_prop
  have clz : ∀ i ∈ Act, cl i z = z := by
    intro i hi
    have := (Finset.mem_filter.1 hi).2
    simp only [cl]
    rw [min_eq_right this.2, max_eq_right this.1]
  let κ : ℝ := ρ / (2 * (N + 1))
  have hκ : 0 < κ := by positivity
  have ev : ∀ᶠ h in 𝓝 z, (∀ i, h ∈ Icc (u i) (v i) → z ∈ Icc (u i) (v i)) ∧
      ∀ i, i ∈ Act → ‖γ i (cl i h) - γ i z‖ ≤ κ := by
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => ?_)
    · by_cases h : z ∈ Icc (u i) (v i)
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with h' h1 h2 using absurd h2 h1
    · by_cases hi : i ∈ Act
      · have h1 : Continuous fun h => ‖γ i (cl i h) - γ i z‖ := (((hc i).comp (hcl i)).sub continuous_const).norm
        have h2 : ‖γ i (cl i z) - γ i z‖ < κ := by rw [clz i hi, sub_self, norm_zero]; exact hκ
        filter_upwards [h1.continuousAt.eventually_lt continuousAt_const h2] with h h3 _ using h3.le
      · exact Eventually.of_forall fun _ h => absurd h hi
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ev
  let ε := δ / 2
  have hε : 0 < ε := by positivity
  let q : ℝ → ℝ := fun h => max (z - ε) (min (z + ε) h)
  have hq : Continuous q := by fun_prop
  have hq1 : ∀ h, dist (q h) z < δ := by
    intro h
    rw [Real.dist_eq, abs_lt]
    have h1 : z - ε ≤ q h := le_max_left _ _
    have h2 : q h ≤ z + ε := max_le (by linarith) (min_le_left _ _)
    constructor <;> simp only [ε] at * <;> linarith
  let β : ι → E → ℝ := fun i x => max 0 (1 - ‖x - γ i z‖ / ρ)
  have hβc : ∀ i, Continuous (β i) := fun i => by fun_prop
  have hβl : ∀ i x y, |β i x - β i y| ≤ ‖x - y‖ / ρ := by
    intro i x y
    have h1 : |β i x - β i y| ≤ |(1 - ‖x - γ i z‖ / ρ) - (1 - ‖y - γ i z‖ / ρ)| := by
      simpa only [β, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (1 - ‖x - γ i z‖ / ρ) (1 - ‖y - γ i z‖ / ρ) 0
    refine h1.trans ?_
    have h2 : (1 - ‖x - γ i z‖ / ρ) - (1 - ‖y - γ i z‖ / ρ) = (‖y - γ i z‖ - ‖x - γ i z‖) / ρ := by ring
    rw [h2, abs_div, abs_of_pos hρ]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
  let d : ℝ → E → E := fun h x => ∑ i ∈ Act, β i x • (γ i (cl i (q h)) - γ i z)
  have hdc : Continuous fun p : ℝ × E => d p.1 p.2 := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hβc i).comp continuous_snd).smul
      ((((hc i).comp (hcl i)).comp (hq.comp continuous_fst)).sub continuous_const)
  have hdl : ∀ h, LipschitzWith (1 / 2) (d h) := by
    intro h
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : d h x - d h y = ∑ i ∈ Act, (β i x - β i y) • (γ i (cl i (q h)) - γ i z) := by
      simp only [d, ← Finset.sum_sub_distrib, sub_smul]
    rw [e1]
    have e2 : ∀ i ∈ Act, ‖(β i x - β i y) • (γ i (cl i (q h)) - γ i z)‖ ≤ ‖x - y‖ / ρ * κ := by
      intro i hi
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hβl i x y) ((hδ' (hq1 h)).2 i hi) (norm_nonneg _) (by positivity)
    refine (norm_sum_le_of_le _ e2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e3 : (Act.card : ℝ) ≤ N := Nat.cast_le.2 (Finset.card_le_univ _)
    have e4 : ‖x - y‖ / ρ * κ = ‖x - y‖ / (2 * (N + 1)) := by
      simp only [κ]; field_simp
    rw [e4]
    have e5 : (Act.card : ℝ) * (‖x - y‖ / (2 * (N + 1))) ≤ (N + 1) * (‖x - y‖ / (2 * (N + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine e5.trans (le_of_eq ?_)
    push_cast
    field_simp
  let F := Fam.ofLip d hdc hdl
  refine ⟨ε, hε, F, ?_⟩
  have key : ∀ i, ∀ h ∈ Icc (z - ε) (z + ε), h ∈ Icc (u i) (v i) → F.g h (γ i h) = γ i z := by
    intro i h hh hi
    have hqh : q h = h := by simp only [q]; rw [min_eq_right hh.2, max_eq_right hh.1]
    have hz : z ∈ Icc (u i) (v i) := (hδ' (by rw [← hqh]; exact hq1 h)).1 i hi
    have hact : i ∈ Act := Finset.mem_filter.2 ⟨Finset.mem_univ i, hz⟩
    have hf : F.f h (γ i z) = γ i h := by
      change γ i z + ∑ j ∈ Act, β j (γ i z) • (γ j (cl j (q h)) - γ j z) = γ i h
      rw [Finset.sum_eq_single i, hqh]
      · have h1 : cl i h = h := by simp only [cl]; rw [min_eq_right hi.2, max_eq_right hi.1]
        have h2 : β i (γ i z) = 1 := by simp [β]
        rw [h1, h2, one_smul, add_sub_cancel]
      · intro j hj hji
        have hzj := (Finset.mem_filter.1 hj).2
        by_cases heq : γ i z = γ j z
        · have h1 : v i ≤ u j ∨ v j ≤ u i := by
            by_contra hcon
            push Not at hcon
            exact hd i j (Ne.symm hji) hcon.1 hcon.2 z hz hzj heq
          have h2 : cl j (q h) = z := by
            rw [hqh]
            simp only [cl]
            rcases h1 with h1 | h1
            · have e1 : u j = z := le_antisymm hzj.1 (hz.2.trans h1)
              have e2 : h ≤ u j := hi.2.trans h1
              rw [max_eq_left ((min_le_right _ _).trans e2), e1]
            · have e1 : v j = z := le_antisymm (h1.trans hz.1) hzj.2
              have e2 : v j ≤ h := h1.trans hi.1
              rw [min_eq_left e2, max_eq_right (hzj.1.trans hzj.2), e1]
          rw [h2, sub_self, smul_zero]
        · have h1 : β j (γ i z) = 0 := by
            refine max_eq_left ?_
            have := (one_le_div hρ).2 (hρd i j heq)
            linarith
          rw [h1, zero_smul]
      · exact fun h => absurd hact h
    rw [← hf, F.gf]
  intro i h hh h' hh' hi hi'
  rw [key i h hh hi, key i h' hh' hi']

theorem tr_all (hc : ∀ i, Continuous (γ i)) (hd : Apart γ u v) {a b : ℝ} (hab : a ≤ b) : Tr γ u v a b := by
  choose ε hε hT using exists_local hc hd
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun z : ℝ => {x : Icc a b | (x : ℝ) ∈ Ioo (z - ε z) (z + ε z)})
    (fun z => isOpen_Ioo.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.2 ⟨x, by constructor <;> linarith [hε x]⟩)
  have step : ∀ n, Tr γ u v (t n) (t (n + 1)) := by
    intro n
    obtain ⟨z, hz⟩ := ht n
    have h1 := hz (left_mem_Icc.2 (htm (Nat.le_succ n)))
    have h2 := hz (right_mem_Icc.2 (htm (Nat.le_succ n)))
    exact (hT z).mono (le_of_lt h1.1) (le_of_lt h2.2)
  have all : ∀ n, Tr γ u v a (t n) := by
    intro n
    induction n with
    | zero => exact (step 0).mono (le_of_eq ht0) (htm (Nat.le_succ 0))
    | succ n ih => exact ih.trans (t n).2.1 (htm (Nat.le_succ n)) (step n)
  have := all m
  rwa [hm m le_rfl] at this

/-- **Straightening.** Finitely many strands that do not meet are carried along by a continuous family of
homeomorphisms. -/
theorem exists_track (hc : ∀ i, Continuous (γ i)) (hd : Apart γ u v) {a b : ℝ} (hab : a ≤ b) :
    ∃ (F : Fam ℝ E) (c : ι → E), ∀ i, ∀ h ∈ Icc a b, h ∈ Icc (u i) (v i) → F.g h (γ i h) = c i := by
  classical
  obtain ⟨F, hF⟩ := tr_all hc hd hab
  refine ⟨F, fun i => if h : ∃ h, h ∈ Icc a b ∧ h ∈ Icc (u i) (v i) then F.g h.choose (γ i h.choose) else 0, ?_⟩
  intro i h hh hi
  have hex : ∃ h, h ∈ Icc a b ∧ h ∈ Icc (u i) (v i) := ⟨h, hh, hi⟩
  dsimp only
  rw [dif_pos hex]
  exact hF i h hh _ hex.choose_spec.1 hi hex.choose_spec.2

end Track

end PouringKnots
