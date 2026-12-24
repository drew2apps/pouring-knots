import PouringKnots.Moves

/-!
# Pushing a low below the critical point under it
-/

namespace PouringKnots

open Set Filter Topology

namespace ClosedCurve

variable {K : ClosedCurve} {n : ℕ}

/-- First step. By a motion that keeps all heights we can clear the space straight below a low, down past the next
critical height. -/
theorem exists_pull (S : K.Strands n) {a c : ℤ} (ha : Even a) (hca : S.H c < S.H a)
    (hno : ∀ b, ¬ (S.H c < S.H b ∧ S.H b < S.H a)) {w : ℝ} (hw : w < S.H c) :
    ∃ (L : ClosedCurve) (y : ℝ), SameKnot K L ∧ (∀ s, L.height s = K.height s) ∧ w ≤ y ∧ y < S.H c ∧
      ∀ s, K.height s ∈ Icc y (S.H a) → L.toFun s ≠ L.toFun (S.t a) → L.xy s ≠ L.xy (S.t a) := by
  classical
  choose γ hγc hγ using S.exists_path
  set z := S.H c with hz
  set z' := S.H a with hz'
  let ι := {x // x ∈ Finset.Ico (0 : ℤ) n}
  have hι : ∀ i : ι, 0 ≤ (i : ℤ) ∧ (i : ℤ) < n := fun i => Finset.mem_Ico.1 i.2
  -- a free point `q` at the height `z`
  obtain ⟨q, hq⟩ := (finite_range fun i : ι => γ i z).exists_notMem
  have hq' : (q, z) ∉ range K.toFun := by
    rintro ⟨s, hs⟩
    obtain ⟨j, m, h1, h2, h3⟩ := S.exists_strand_rep 0 s
    refine hq ⟨⟨j, Finset.mem_Ico.2 ⟨h1, by linarith⟩⟩, ?_⟩
    have h4 := hγ j _ h3
    rw [K.height_add_int, K.xy_add_int] at h4
    have h5 : K.height s = z := by have := congrArg Prod.snd hs; exact this
    have h6 : K.xy s = q := by have := congrArg Prod.fst hs; exact this
    rw [h5, h6] at h4
    exact h4
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.isOpen_iff.1 K.isCompact_range.isClosed.isOpen_compl (q, z) hq'
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε < ε₀ ∧ ε ≤ z - w ∧ z + ε < z' := by
    refine ⟨min (ε₀ / 2) (min (z - w) ((z' - z) / 2)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (ε₀ / 2) _).trans (min_le_right (z - w) ((z' - z) / 2))
      linarith
  have hne : ∀ s, |K.height s - z| ≤ ε → K.xy s ≠ q := by
    intro s hs h
    suffices h' : K.toFun s ∈ Metric.ball (q, z) ε₀ from hb h' ⟨s, rfl⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · change dist (K.xy s) q < ε₀
      rw [h, dist_self]; exact hε₀
    · change dist (K.height s) z < ε₀
      rw [Real.dist_eq]; exact hs.trans_lt hε1
  have hcr : ∀ b, S.H b ≤ z ∨ z' ≤ S.H b := by
    intro b
    by_contra h
    push Not at h
    exact hno b h
  set lo := z + ε with hlo
  -- straighten all strands between `lo` and `z'`
  have hap : Apart (fun i : ι => γ i) (fun i => max (S.H (S.lo i)) lo) (fun i => min (S.H (S.hi i)) z') := by
    intro i j hij _ h2 h hi hj heq
    have hi' : h ∈ Icc (S.H (S.lo i)) (S.H (S.hi i)) :=
      ⟨(le_max_left _ _).trans hi.1, hi.2.trans (min_le_left _ _)⟩
    have hj' : h ∈ Icc (S.H (S.lo j)) (S.H (S.hi j)) :=
      ⟨(le_max_left _ _).trans hj.1, hj.2.trans (min_le_left _ _)⟩
    obtain ⟨s, hs, hsh⟩ := S.exists_height hi'
    obtain ⟨s', hs', hsh'⟩ := S.exists_height hj'
    have e1 := hγ i s hs
    have e2 := hγ j s' hs'
    rw [hsh] at e1
    rw [hsh'] at e2
    obtain ⟨m, hm⟩ := K.eq_add_int (K.ext_point (e1.symm.trans (heq.trans e2)) (hsh.trans hsh'.symm))
    have h4 := S.shift_mem (m := m) hs'
    rw [← hm] at h4
    have h5 : (i : ℤ) ≠ j + m * n := fun h =>
      hij (Subtype.ext (Strands.rep_unique (hι i).1 (hι i).2 (hι j).1 (hι j).2 h))
    obtain ⟨k, hk⟩ : ∃ k, s = S.t k := by
      rcases S.share hs h4 h5 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
    have h6 : S.H k = z' := by
      have h7 : S.H k = h := by rw [← hsh, hk]; rfl
      rcases hcr k with h8 | h8
      · have := (le_max_right _ _).trans hi.1
        linarith
      · have := hi.2.trans (min_le_right _ _)
        linarith
    have h7 : S.lo i = k := S.lo_eq_of_even (S.even_of_dvd (S.inj k a h6) ha) (hk ▸ hs)
    dsimp only at h2
    rw [h7, h6] at h2
    have := h2.trans_le (min_le_right _ _)
    exact absurd ((le_max_left _ _).trans_lt this) (lt_irrefl _)
  obtain ⟨F₁, c₁, hF₁⟩ := exists_track (fun i : ι => hγc i) hap hε3.le
  let Good : Set ι := {i | S.H (S.lo i) ≤ z ∧ z' ≤ S.H (S.hi i)}
  have hgood : ∀ i ∈ Good, ∀ h ∈ Icc lo z', F₁.g h (γ i h) = c₁ i := by
    intro i hi h hh
    exact hF₁ i h hh ⟨max_le (hi.1.trans (by linarith [hh.1])) hh.1, le_min (hh.2.trans hi.2) hh.2⟩
  have hon : ∀ s, K.height s ∈ Icc lo z' → K.toFun s ≠ K.toFun (S.t a) →
      ∃ i ∈ Good, F₁.g (K.height s) (K.xy s) = c₁ i := by
    intro s hs hsa
    obtain ⟨j, m, h1, h2, h3⟩ := S.exists_strand_rep 0 s
    have h4 := S.height_mem h3
    rw [K.height_add_int] at h4
    have hg : S.H (S.lo j) ≤ z ∧ z' ≤ S.H (S.hi j) := by
      constructor
      · rcases hcr (S.lo j) with h | h
        · exact h
        · exfalso
          have h5 : K.height s = z' := le_antisymm hs.2 (h.trans h4.1)
          have h6 : S.H (S.lo j) = z' := le_antisymm (h4.1.trans hs.2) h
          have h7 : s + m = S.t (S.lo j) := S.injOn_strand j h3 (S.lo_mem j)
            (by rw [K.height_add_int, h5]; exact h6.symm)
          apply hsa
          rw [← S.toFun_eq_of_dvd (S.inj _ a h6), ← h7, K.add_int]
      · rcases hcr (S.hi j) with h | h
        · exfalso; linarith [hs.1, h4.2]
        · exact h
    refine ⟨⟨j, Finset.mem_Ico.2 ⟨h1, by linarith⟩⟩, hg, ?_⟩
    have h5 := hγ j _ h3
    rw [K.height_add_int, K.xy_add_int] at h5
    rw [← h5]
    exact hgood ⟨j, _⟩ hg _ hs
  have hgs : ∀ i ∈ Good, ∀ h ∈ Icc lo z', ∃ s ∈ Icc (S.t i) (S.t (i + 1)), K.height s = h ∧
      F₁.g h (K.xy s) = c₁ i := by
    intro i hi h hh
    obtain ⟨s, hs, hsh⟩ := S.exists_height (j := i) (z := h) ⟨hi.1.trans (by linarith [hh.1]), hh.2.trans hi.2⟩
    refine ⟨s, hs, hsh, ?_⟩
    rw [← hgood i hi h hh, ← hγ i s hs, hsh]
  have hlo1 : lo ∈ Icc lo z' := ⟨le_rfl, hε3.le⟩
  have hz1 : z' ∈ Icc lo z' := ⟨hε3.le, le_rfl⟩
  let X : Set (ℝ × ℝ) := c₁ '' Good
  have hX : X.Finite := (toFinite Good).image c₁
  have hx' : F₁.g z' (K.xy (S.t a)) ∈ Xᶜ := by
    rintro ⟨i, hi, he⟩
    obtain ⟨s, hs, hsh, hsx⟩ := hgs i hi z' hz1
    have h1 : K.xy s = K.xy (S.t a) := F₁.inj_g z' (hsx.trans he)
    obtain ⟨m, hm⟩ := K.eq_add_int (K.ext_point h1 (hsh.trans hz'))
    rw [← S.per_mul] at hm
    have h2 : S.lo i = a + m * n := S.lo_eq_of_even
      (S.even_of_dvd (j := a) ⟨m, by ring⟩ ha) (hm ▸ hs)
    have h3 := hi.1
    rw [h2, S.H_per] at h3
    linarith
  have hq0 : F₁.g lo q ∈ Xᶜ := by
    rintro ⟨i, hi, he⟩
    obtain ⟨s, hs, hsh, hsx⟩ := hgs i hi lo hlo1
    refine hne s ?_ (F₁.inj_g lo (hsx.trans he))
    rw [hsh, hlo, add_sub_cancel_left, abs_of_pos hε]
  -- a path at the straightened heights
  have hpc : IsPathConnected Xᶜ := hX.countable.isPathConnected_compl_of_one_lt_rank
    (Module.lt_rank_of_lt_finrank (by simp))
  obtain ⟨σ, hσ⟩ := hpc.joinedIn _ hq0 _ hx'
  let σ' : ℝ → ℝ × ℝ := fun h => σ (projIcc 0 1 zero_le_one ((h - lo) / (z' - lo)))
  have hσc : Continuous σ' := σ.continuous.comp (continuous_projIcc.comp (by fun_prop))
  have hσX : ∀ h, σ' h ∉ X := fun h => hσ _
  have hσ0 : σ' lo = F₁.g lo q := by
    simp only [σ', sub_self, zero_div]
    rw [projIcc_left]; exact σ.source
  have hσ1 : σ' z' = F₁.g z' (K.xy (S.t a)) := by
    have : (z' - lo) / (z' - lo) = 1 := div_self (by linarith)
    simp only [σ', this]
    rw [projIcc_right]; exact σ.target
  have : Fintype X := hX.fintype
  let γ₂ : Option X → ℝ → ℝ × ℝ := fun o h => o.elim (σ' h) fun x => x
  have hγ₂ : ∀ o, Continuous (γ₂ o) := by
    rintro (_ | x)
    · exact hσc
    · exact continuous_const
  have hap₂ : Apart γ₂ (fun _ => lo) (fun _ => z') := by
    rintro (_ | x) (_ | y) hxy _ _ h _ _ heq
    · exact hxy rfl
    · exact hσX h (by rw [show σ' h = y from heq]; exact y.2)
    · exact hσX h (by rw [← show (x : ℝ × ℝ) = σ' h from heq]; exact x.2)
    · exact hxy (congrArg some (Subtype.ext heq))
  obtain ⟨F₂, c₂, hF₂⟩ := exists_track hγ₂ hap₂ hε3.le
  have hnone : ∀ h ∈ Icc lo z', F₂.g h (σ' h) = c₂ none := fun h hh => hF₂ none h hh hh
  have hsome : ∀ x : X, ∀ h ∈ Icc lo z', F₂.g h x = c₂ (some x) := fun x h hh => hF₂ (some x) h hh hh
  have hc₂ : ∀ x : X, c₂ (some x) ≠ c₂ none := by
    intro x h
    rw [← hsome x lo hlo1, ← hnone lo hlo1] at h
    exact hσX lo (by rw [← F₂.inj_g lo h]; exact x.2)
  -- the motion
  let κ : ℝ → ℝ := fun h => max lo (min z' h)
  have hκ : Continuous κ := by fun_prop
  have hκ1 : ∀ h ∈ Icc lo z', κ h = h := fun h hh => by
    simp only [κ]; rw [min_eq_right hh.2, max_eq_right hh.1]
  have hκ2 : ∀ h ≤ lo, κ h = lo := fun h hh => max_eq_left ((min_le_right _ _).trans hh)
  let F := F₁.comp F₂
  let G : Fam ℝ (ℝ × ℝ) := (F.reparam (fun _ : ℝ => lo) continuous_const).comp (F.inv.reparam κ hκ)
  have hG : ∀ h x, G.f h x = F₁.f lo (F₂.f lo (F₂.g (κ h) (F₁.g (κ h) x))) := fun _ _ => rfl
  have hGlo : ∀ h ≤ lo, ∀ x, G.f h x = x := by
    intro h hh x
    rw [hG, hκ2 h hh, F₂.fg, F₁.fg]
  obtain ⟨L, hKL, hLh, hLx⟩ := K.exists_horiz G lo (hGlo lo le_rfl)
  have hLa : L.xy (S.t a) = F₁.f lo (F₂.f lo (c₂ none)) := by
    rw [hLx, hG, show K.height (S.t a) = z' from rfl, hκ1 z' hz1, ← hσ1, hnone z' hz1]
  have hLq : F₁.f lo (F₂.f lo (c₂ none)) = q := by
    rw [← hnone lo hlo1, hσ0, F₂.fg, F₁.fg]
  refine ⟨L, z - ε, hKL, hLh, by linarith, by linarith, fun s hs hsa => ?_⟩
  have hsa' : K.toFun s ≠ K.toFun (S.t a) := by
    intro h
    obtain ⟨m, hm⟩ := K.eq_add_int h
    exact hsa (by rw [hm, L.add_int])
  rw [hLa]
  rcases le_total (K.height s) lo with h1 | h1
  · rw [hLq, hLx, hGlo _ h1]
    exact hne s (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)
  · obtain ⟨i, hi, he⟩ := hon s ⟨h1, hs.2⟩ hsa'
    rw [hLx, hG, hκ1 _ ⟨h1, hs.2⟩, he, hsome ⟨c₁ i, i, hi, rfl⟩ _ ⟨h1, hs.2⟩]
    exact fun h => hc₂ _ (F₂.inj lo (F₁.inj lo h))

/-- Second step. If the space straight below a low is clear, the low can be pushed down there. -/
theorem exists_push (S : K.Strands n) {a : ℤ} (ha : Even a) {y z₂ : ℝ} (h1 : y < z₂) (h2 : z₂ < S.H a)
    (hq : ∀ s, K.height s ∈ Icc y (S.H a) → K.toFun s ≠ K.toFun (S.t a) → K.xy s ≠ K.xy (S.t a)) :
    ∃ (L : ClosedCurve) (N : ℝ → ℝ), SameKnot K L ∧ StrictMono N ∧ N (S.H a) = z₂ ∧
      (∀ s ∈ Icc (S.t (a - 1)) (S.t (a + 1)), L.height s = N (K.height s)) ∧
      ∀ s ∈ Icc (S.t (a + 1)) (S.t (a - 1) + 1), L.height s = K.height s := by
  set z' := S.H a with hz'
  set q := K.xy (S.t a) with hqd
  have hta : S.t (a - 1) < S.t a := S.strictMono (by omega)
  have hta' : S.t a < S.t (a + 1) := S.lt a
  have hodd : Odd (a - 1) := ha.sub_odd odd_one
  have hdown : StrictAntiOn K.height (Icc (S.t (a - 1)) (S.t a)) := by
    have := S.down (a - 1) hodd
    rwa [sub_add_cancel] at this
  have hup := S.up a ha
  -- the rest of the curve keeps a distance from the segment below the low
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ s ∈ Icc (S.t (a + 1)) (S.t (a - 1) + 1), y ≤ K.height s →
      K.height s ≤ z' + ρ → ρ < ‖K.xy s - q‖ := by
    let A : Set Space := {q} ×ˢ Icc y z'
    let B : Set Space := K.toFun '' Icc (S.t (a + 1)) (S.t (a - 1) + 1)
    have hA : IsCompact A := isCompact_singleton.prod isCompact_Icc
    have hB : IsClosed B := (isCompact_Icc.image K.continuous_toFun).isClosed
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro x ⟨hx1, hx2⟩ ⟨s, hs, rfl⟩
      refine hq s hx2 (fun h => ?_) hx1
      obtain ⟨m, hm⟩ := K.eq_add_int h
      have h3 : (0 : ℝ) < m := by linarith [hs.1]
      have h4 : (m : ℝ) < 1 := by linarith [hs.2]
      have h5 : 0 < m := by exact_mod_cast h3
      have h6 : m < 1 := by exact_mod_cast h4
      omega
    obtain ⟨δ, hδ, hd⟩ := hAB.exists_thickenings hA hB
    refine ⟨δ / 2, by positivity, fun s hs hs1 hs2 => ?_⟩
    by_contra hcon
    suffices h' : K.toFun s ∈ Metric.thickening δ A from
      Set.disjoint_left.1 hd h' (Metric.self_subset_thickening hδ B ⟨s, hs, rfl⟩)
    refine Metric.mem_thickening_iff.2 ⟨(q, min (K.height s) z'), ⟨rfl, le_min hs1 (h1.trans h2).le, min_le_right _ _⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · change dist (K.xy s) q < δ
      rw [dist_eq_norm]; linarith [not_lt.1 hcon]
    · change dist (K.height s) (min (K.height s) z') < δ
      rw [Real.dist_eq, abs_lt]
      rcases le_total (K.height s) z' with h | h
      · rw [min_eq_left h]; constructor <;> linarith
      · rw [min_eq_right h]; constructor <;> linarith
  -- near the low the curve stays close to it
  obtain ⟨b, hb, hbn⟩ : ∃ b > z', (∀ s ∈ Icc (S.t (a - 1)) (S.t (a + 1)), K.height s < b → ‖K.xy s - q‖ ≤ ρ / 2) ∧
      b ≤ z' + ρ := by
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (K.continuous_xy.continuousAt (x := S.t a)) (ρ / 2) (by positivity)
    let s₁ := max (S.t (a - 1)) (S.t a - η / 2)
    let s₂ := min (S.t (a + 1)) (S.t a + η / 2)
    have hs₁ : s₁ ∈ Icc (S.t (a - 1)) (S.t a) := ⟨le_max_left _ _, max_le hta.le (by linarith)⟩
    have hs₁' : s₁ < S.t a := max_lt hta (by linarith)
    have hs₂ : s₂ ∈ Icc (S.t a) (S.t (a + 1)) := ⟨le_min hta'.le (by linarith), min_le_left _ _⟩
    have hs₂' : S.t a < s₂ := lt_min hta' (by linarith)
    have e1 : z' < K.height s₁ := hdown hs₁ ⟨hta.le, le_rfl⟩ hs₁'
    have e2 : z' < K.height s₂ := hup ⟨le_rfl, hta'.le⟩ hs₂ hs₂'
    refine ⟨min (z' + ρ) (min (K.height s₁) (K.height s₂)), lt_min (by linarith) (lt_min e1 e2), fun s hs hsb => ?_,
      min_le_left _ _⟩
    have h3 : K.height s < K.height s₁ := hsb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : K.height s < K.height s₂ := hsb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h5 : dist s (S.t a) < η := by
      rw [Real.dist_eq, abs_lt]
      rcases le_total s (S.t a) with h | h
      · have h6 : s₁ < s := by
          by_contra hcon
          exact absurd (hdown.antitoneOn ⟨hs.1, h⟩ hs₁ (not_lt.1 hcon)) (not_le.2 h3)
        have := (le_max_right (S.t (a - 1)) (S.t a - η / 2)).trans_lt h6
        constructor <;> linarith
      · have h6 : s < s₂ := by
          by_contra hcon
          exact absurd (hup.monotoneOn hs₂ ⟨h, hs.2⟩ (not_lt.1 hcon)) (not_le.2 h4)
        have := h6.trans_le (min_le_right (S.t (a + 1)) (S.t a + η / 2))
        constructor <;> linarith
    have h6 := hη' h5
    rw [dist_eq_norm] at h6
    exact h6.le
  -- the change of height
  let α := (z₂ - y) / (z' - y)
  let β := (b - z₂) / (b - z')
  have hyz : 0 < z' - y := by linarith
  have hbz : 0 < b - z' := by linarith
  have hα : 0 < α := div_pos (by linarith) hyz
  have hα1 : α ≤ 1 := (div_le_one hyz).2 (by linarith)
  have hβ1 : 1 ≤ β := (one_le_div hbz).2 (by linarith)
  let l₁ : ℝ → ℝ := fun h => y + (h - y) * α
  let l₂ : ℝ → ℝ := fun h => b - (b - h) * β
  let N : ℝ → ℝ := fun h => min h (max (l₁ h) (l₂ h))
  have hNc : Continuous N := by fun_prop
  have hNm : StrictMono N := by
    intro h h' hlt
    refine min_lt_min hlt (max_lt_max ?_ ?_)
    · have := mul_lt_mul_of_pos_right (sub_lt_sub_right hlt y) hα
      simp only [l₁]; linarith
    · have := mul_lt_mul_of_pos_right (sub_lt_sub_left hlt b) (zero_lt_one.trans_le hβ1)
      simp only [l₂]; linarith
  have hNs : Function.Surjective N := by
    intro x
    have e1 : N x ≤ x := min_le_left _ _
    have e2 : x ≤ N (y + |x - y| / α) := by
      have h3 : |x - y| ≤ |x - y| / α := by
        rw [le_div_iff₀ hα]
        exact mul_le_of_le_one_right (abs_nonneg _) hα1
      refine le_min (by linarith [le_abs_self (x - y)]) ((?_ : x ≤ l₁ _).trans (le_max_left _ _))
      have h4 : l₁ (y + |x - y| / α) = y + |x - y| := by
        simp only [l₁]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hα.ne']
      rw [h4]; linarith [le_abs_self (x - y)]
    obtain ⟨p, -, hp⟩ := intermediate_value_uIcc hNc.continuousOn (Icc_subset_uIcc ⟨e1, e2⟩)
    exact ⟨p, hp⟩
  have hN1 : ∀ h ≤ y, N h = h := by
    intro h hh
    refine min_eq_left ((?_ : h ≤ l₁ h).trans (le_max_left _ _))
    simp only [l₁]; nlinarith
  have hN2 : ∀ h, b ≤ h → N h = h := by
    intro h hh
    refine min_eq_left ((?_ : h ≤ l₂ h).trans (le_max_right _ _))
    simp only [l₂]; nlinarith
  have hN3 : N z' = z₂ := by
    have e1 : l₁ z' = z₂ := by simp only [l₁, α]; rw [mul_div_cancel₀ _ hyz.ne']; ring
    have e2 : l₂ z' = z₂ := by simp only [l₂, β]; rw [mul_div_cancel₀ _ hbz.ne']; ring
    simp only [N]; rw [e1, e2, max_self, min_eq_right h2.le]
  let μ : ℝ × ℝ → ℝ := fun x => max 0 (min 1 (2 - 2 * ‖x - q‖ / ρ))
  have hμc : Continuous μ := by fun_prop
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => le_max_left _ _
  have hμ1 : ∀ x, μ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hμn : ∀ x, ‖x - q‖ ≤ ρ / 2 → μ x = 1 := by
    intro x hx
    have : 2 * ‖x - q‖ / ρ ≤ 1 := (div_le_one hρ).2 (by linarith)
    simp only [μ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hμf : ∀ x, ρ < ‖x - q‖ → μ x = 0 := by
    intro x hx
    have : 2 ≤ 2 * ‖x - q‖ / ρ := (le_div_iff₀ hρ).2 (by linarith)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  obtain ⟨L, hKL, hLh, -⟩ := K.exists_vert (fun x h => (1 - μ x) * h + μ x * N h)
    (((continuous_const.sub (hμc.comp continuous_fst)).mul continuous_snd).add
      ((hμc.comp continuous_fst).mul (hNc.comp continuous_snd)))
    (fun x => (convex_mono hNc hNm hNs (hμ0 x) (hμ1 x)).1) (fun x => (convex_mono hNc hNm hNs (hμ0 x) (hμ1 x)).2)
  refine ⟨L, N, hKL, hNm, hN3, fun s hs => ?_, fun s hs => ?_⟩
  · rw [hLh]
    rcases lt_or_ge (K.height s) b with h | h
    · rw [hμn _ (hbn.1 s hs h)]; ring
    · rw [hN2 _ h]; ring
  · rw [hLh]
    rcases lt_or_ge (K.height s) y with h | h
    · rw [hN1 _ h.le]; ring
    · rcases lt_or_ge (K.height s) b with h' | h'
      · rw [hμf _ (hfar s hs h (h'.le.trans hbn.2))]; ring
      · rw [hN2 _ h']; ring

/-- **Sinking.** A low can be pushed below the critical point just below it. Nothing else changes: the critical points
and the strands between them are the same, and all other critical heights are the same. -/
theorem exists_sink (S : K.Strands n) {a c : ℤ} (ha : Even a) (hca : S.H c < S.H a)
    (hno : ∀ b, ¬ (S.H c < S.H b ∧ S.H b < S.H a)) {w : ℝ} (hw : w < S.H c) :
    ∃ (L : ClosedCurve) (S' : L.Strands n), SameKnot K L ∧ S'.t = S.t ∧
      (∀ b, ¬ (n : ℤ) ∣ b - a → S'.H b = S.H b) ∧ w < S'.H a ∧ S'.H a < S.H c := by
  obtain ⟨K₁, y, hK₁, hh₁, hwy, hyc, hcl⟩ := exists_pull S ha hca hno hw
  let S₁ := S.congr hh₁
  have hS₁ : ∀ b, S₁.H b = S.H b := fun b => hh₁ _
  obtain ⟨z₂, ⟨hz1, hz2⟩, hz3⟩ := ((Ioo_infinite hyc).sdiff S.finite_H).nonempty
  obtain ⟨L, N, hKL, hN, hNa, hL1, hL2⟩ := exists_push S₁ (a := a) ha (y := y) (z₂ := z₂) hz1
    (by rw [hS₁]; exact hz2.trans hca) (fun s hs hsa => hcl s (by rw [hS₁, hh₁] at hs; exact hs) hsa)
  rw [hS₁] at hNa
  have hreg : ∀ j, (∀ s ∈ Icc (S.t j) (S.t (j + 1)), L.height s = N (K.height s)) ∨
      ∀ s ∈ Icc (S.t j) (S.t (j + 1)), L.height s = K.height s := by
    intro j
    obtain ⟨m, h1, h2⟩ := S.exists_rep (a - 1) j
    rcases le_or_gt (j + m * n) a with h | h
    · left
      intro s hs
      have h3 := S.shift_mem (m := m) hs
      have h4 := hL1 (s + m) ⟨(S.strictMono.monotone h1).trans h3.1, h3.2.trans (S.strictMono.monotone (by omega))⟩
      rwa [L.height_add_int, hh₁, K.height_add_int] at h4
    · right
      intro s hs
      have h3 := S.shift_mem (m := m) hs
      have h5 : S.t (j + m * n + 1) ≤ S.t (a - 1) + 1 := by
        rw [← S.per]; exact S.strictMono.monotone (by omega)
      have h4 := hL2 (s + m) ⟨(S.strictMono.monotone (by omega : a + 1 ≤ j + m * n)).trans h3.1, h3.2.trans h5⟩
      rwa [L.height_add_int, hh₁, K.height_add_int] at h4
  have hne : ∀ b, ¬ (n : ℤ) ∣ b - a → L.height (S.t b) = S.H b := by
    intro b hb
    obtain ⟨m, h1, h2⟩ := S.exists_rep a b
    have h3 : b + m * n ≠ a := fun h => hb ⟨-m, by linarith [mul_comm m (n : ℤ)]⟩
    have h5 : S.t (b + m * n) ≤ S.t (a - 1) + 1 := by
      rw [← S.per]; exact S.strictMono.monotone (by omega)
    have h4 := hL2 (S.t (b + m * n)) ⟨S.strictMono.monotone (by omega), h5⟩
    rwa [S.per_mul, L.height_add_int, hh₁, K.height_add_int] at h4
  have hLa : L.height (S.t a) = z₂ := by
    rw [hL1 _ ⟨S.strictMono.monotone (by omega), (S.lt a).le⟩, hh₁]; exact hNa
  have hdvd : ∀ b, (n : ℤ) ∣ b - a → L.height (S.t b) = z₂ := by
    rintro b ⟨m, hm⟩
    rw [show b = a + m * n by rw [mul_comm]; linarith, S.per_mul, L.height_add_int, hLa]
  let S' : L.Strands n :=
    { t := S.t
      pos := S.pos
      even := S.even
      lt := S.lt
      per := S.per
      up := fun j hj x hx y hy hxy => by
        rcases hreg j with h | h
        · rw [h x hx, h y hy]; exact hN (S.up j hj hx hy hxy)
        · rw [h x hx, h y hy]; exact S.up j hj hx hy hxy
      down := fun j hj x hx y hy hxy => by
        rcases hreg j with h | h
        · rw [h x hx, h y hy]; exact hN (S.down j hj hx hy hxy)
        · rw [h x hx, h y hy]; exact S.down j hj hx hy hxy
      inj := fun i j h => by
        by_cases hi : (n : ℤ) ∣ i - a <;> by_cases hj : (n : ℤ) ∣ j - a
        · have := dvd_sub hi hj
          rwa [sub_sub_sub_cancel_right] at this
        · rw [hdvd i hi, hne j hj] at h
          exact absurd ⟨j, h.symm⟩ hz3
        · rw [hdvd j hj, hne i hi] at h
          exact absurd ⟨i, h⟩ hz3
        · rw [hne i hi, hne j hj] at h
          exact S.inj i j h }
  exact ⟨L, S', hK₁.trans hKL, rfl, hne, by change w < L.height (S.t a); rw [hLa]; linarith,
    by change L.height (S.t a) < _; rw [hLa]; exact hz2⟩

/-- The strands of the mirror image. The numbers are moved by an odd number. -/
def Strands.flip (S : K.Strands n) (e : ℤ) (he : Odd e) : K.flip.Strands n where
  t j := S.t (j + e)
  pos := S.pos
  even := S.even
  lt j := by rw [add_right_comm]; exact S.lt _
  per j := by rw [add_right_comm]; exact S.per _
  up j hj := by rw [add_right_comm]; exact (S.down _ (hj.add_odd he)).neg
  down j hj := by rw [add_right_comm]; exact (S.up _ (hj.add_odd he)).neg
  inj i j h := by
    have := S.inj _ _ (neg_injective h)
    rwa [add_sub_add_right_eq_sub] at this

/-- **Rising.** A high can be pushed above the critical point just above it. -/
theorem exists_rise (S : K.Strands n) {a c : ℤ} (ha : Odd a) (hca : S.H a < S.H c)
    (hno : ∀ b, ¬ (S.H a < S.H b ∧ S.H b < S.H c)) {w : ℝ} (hw : S.H c < w) :
    ∃ (L : ClosedCurve) (S' : L.Strands n), SameKnot K L ∧ S'.t = S.t ∧
      (∀ b, ¬ (n : ℤ) ∣ b - a → S'.H b = S.H b) ∧ S'.H a < w ∧ S.H c < S'.H a := by
  let T := S.flip 1 odd_one
  have hT : ∀ b, T.H (b - 1) = -S.H b := fun b => by
    change -K.height (S.t (b - 1 + 1)) = _
    rw [sub_add_cancel]; rfl
  obtain ⟨L, T', hKL, hTt, h1, h2, h3⟩ := exists_sink T (a := a - 1) (c := c - 1) (ha.sub_odd odd_one)
    (by rw [hT, hT]; linarith) (fun b hb => hno (b + 1) (by
      have := hT (b + 1)
      rw [add_sub_cancel_right] at this
      rw [this, hT, hT] at hb
      constructor <;> linarith [hb.1, hb.2])) (w := -w) (by rw [hT]; linarith)
  let S' := T'.flip (-1) (by decide)
  have hS' : ∀ b, S'.H b = -T'.H (b - 1) := fun b => rfl
  refine ⟨L.flip, S', hKL.of_flip, ?_, fun b hb => ?_, ?_, ?_⟩
  · funext j
    change T'.t (j + -1) = S.t j
    rw [hTt]
    change S.t (j + -1 + 1) = _
    rw [neg_add_cancel_right]
  · rw [hS', h1 _ (by rwa [sub_sub_sub_cancel_right]), hT, neg_neg]
  · rw [hS']; linarith
  · rw [hS']
    rw [hT] at h3
    linarith

end ClosedCurve
end PouringKnots
