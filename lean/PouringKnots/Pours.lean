import PouringKnots.NormalForm

/-!
# From a position to a curve with pours

If some strands join critical points that are next to each other in height, each of them becomes one pour, and every
other critical point gets a short pour of its own.
-/

namespace PouringKnots

open Set Filter Topology

/-- Beyond `y` the line is stretched by the factor `c`. -/
def stretch (y c x : ℝ) : ℝ := min x y + c * max (x - y) 0

lemma stretch_of_le {y c x : ℝ} (h : x ≤ y) : stretch y c x = x := by
  unfold stretch; rw [min_eq_left h, max_eq_right (by linarith)]; ring

lemma stretch_of_ge {y c x : ℝ} (h : y ≤ x) : stretch y c x = y + c * (x - y) := by
  unfold stretch; rw [min_eq_right h, max_eq_left (by linarith)]

lemma continuous_stretch (y c : ℝ) : Continuous (stretch y c) := by unfold stretch; fun_prop

lemma strictMono_stretch (y : ℝ) {c : ℝ} (hc : 0 < c) : StrictMono (stretch y c) := by
  intro a b hab
  rcases le_total b y with h | h
  · rw [stretch_of_le h, stretch_of_le (hab.le.trans h)]; exact hab
  · rcases le_total a y with h' | h'
    · rw [stretch_of_le h', stretch_of_ge h]
      rcases h'.eq_or_lt with h2 | h2
      · have := mul_pos hc (by linarith : 0 < b - y); linarith
      · have := mul_nonneg hc.le (by linarith : 0 ≤ b - y); linarith
    · rw [stretch_of_ge h', stretch_of_ge h]
      have := mul_lt_mul_of_pos_left (by linarith : a - y < b - y) hc
      linarith

lemma surjective_stretch (y : ℝ) {c : ℝ} (hc : 0 < c) : Function.Surjective (stretch y c) := by
  intro z
  rcases le_total z y with h | h
  · exact ⟨z, stretch_of_le h⟩
  · refine ⟨y + (z - y) / c, ?_⟩
    rw [stretch_of_ge (by have := div_nonneg (by linarith : 0 ≤ z - y) hc.le; linarith), add_sub_cancel_left,
      mul_div_cancel₀ _ hc.ne']
    ring

/-- Disjoint intervals can be moved into the layers `(l, l+1)` by an increasing bijection of the line. -/
lemma exists_layers {ι : Type*} [DecidableEq ι] (A : Finset ι) (u v : ι → ℝ) (huv : ∀ i ∈ A, u i ≤ v i)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → v i < u j ∨ v j < u i) :
    ∃ N : ℝ → ℝ, Continuous N ∧ StrictMono N ∧ Function.Surjective N ∧ ∃ l : ι → ℕ, (∀ i ∈ A, l i < A.card) ∧
      (∀ i ∈ A, ∀ j ∈ A, l i = l j → i = j) ∧ ∀ i ∈ A, (l i : ℝ) < N (u i) ∧ N (v i) < l i + 1 := by
  induction A using Finset.induction_on_max_value u with
  | empty => exact ⟨id, continuous_id, strictMono_id, Function.surjective_id, fun _ => 0, by simp, by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨N, hNc, hNm, hNs, l, hl1, hl2, hl3⟩ := ih (fun i hi => huv i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have hne : ∀ x ∈ s, x ≠ a := fun x hx e => ha (e ▸ hx)
    have hua := huv a (Finset.mem_insert_self a s)
    have hlt : ∀ x ∈ s, v x < u a := by
      intro x hx
      rcases hd x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (fun h => ha (h ▸ hx)) with h | h
      · exact h
      · exact absurd (hua.trans_lt (h.trans_le (hmax x hx))) (lt_irrefl _)
    let m : ℝ := s.card
    have hvm : ∀ x ∈ s, N (v x) < min (N (u a)) m := by
      intro x hx
      refine lt_min (hNm (hlt x hx)) ((hl3 x hx).2.trans_le ?_)
      have h1 : l x + 1 ≤ s.card := hl1 x hx
      have h2 : (l x : ℝ) + 1 ≤ (s.card : ℝ) := by exact_mod_cast h1
      exact h2
    obtain ⟨y, hy1, hy2⟩ : ∃ y < min (N (u a)) m, ∀ x ∈ s, N (v x) ≤ y := by
      have h1 : ∀ᶠ y in 𝓝[<] (min (N (u a)) m), ∀ x ∈ s, N (v x) ≤ y := by
        refine (Finset.eventually_all s).2 fun x hx => ?_
        filter_upwards [Ioo_mem_nhdsLT (hvm x hx)] with y hy using hy.1.le
      obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨y, h3, h2⟩
    have hyu := hy1.trans_le (min_le_left _ _)
    have hym := hy1.trans_le (min_le_right _ _)
    let c₁ := (m + 1 / 3 - y) / (N (u a) - y)
    have hc₁ : 0 < c₁ := div_pos (by linarith) (by linarith)
    let N₁ : ℝ → ℝ := fun x => stretch y c₁ (N x)
    have hN₁ : StrictMono N₁ := (strictMono_stretch y hc₁).comp hNm
    have e1 : N₁ (u a) = m + 1 / 3 := by
      simp only [N₁]; rw [stretch_of_ge hyu.le, div_mul_cancel₀ _ (by linarith)]; ring
    have e2 : m + 1 / 3 ≤ N₁ (v a) := e1 ▸ hN₁.monotone hua
    let V := N₁ (v a) - (m + 1 / 3)
    have hV : 0 ≤ V := by simp only [V]; linarith
    let c₂ := 1 / (3 * (1 + V))
    have hc₂ : 0 < c₂ := by positivity
    have hc₂V : c₂ * V < 1 / 2 := by
      simp only [c₂]
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    let N₂ : ℝ → ℝ := fun x => stretch (m + 1 / 3) c₂ (N₁ x)
    have old : ∀ x, N x ≤ y → N₂ x = N x := by
      intro x hx
      have h1 : N₁ x = N x := stretch_of_le hx
      simp only [N₂]; rw [h1]; exact stretch_of_le (by linarith)
    refine ⟨N₂, (continuous_stretch _ _).comp ((continuous_stretch _ _).comp hNc), (strictMono_stretch _ hc₂).comp hN₁,
      (surjective_stretch _ hc₂).comp ((surjective_stretch _ hc₁).comp hNs), Function.update l a s.card, ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.card_insert_of_notMem ha]
      rcases Finset.mem_insert.1 hi with rfl | h
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne (hne _ h)]
        have := hl1 i h
        omega
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with rfl | h <;> rcases Finset.mem_insert.1 hj with rfl | h'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (hne _ h')] at hij
        have := hl1 j h'
        omega
      · rw [Function.update_self, Function.update_of_ne (hne _ h)] at hij
        have := hl1 i h
        omega
      · rw [Function.update_of_ne (hne _ h), Function.update_of_ne (hne _ h')] at hij
        exact hl2 i h j h' hij
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | h
      · rw [Function.update_self]
        constructor
        · change m < stretch (m + 1 / 3) c₂ (N₁ (u i))
          rw [e1, stretch_of_le le_rfl]; linarith
        · change stretch (m + 1 / 3) c₂ (N₁ (v i)) < m + 1
          rw [stretch_of_ge e2]
          change m + 1 / 3 + c₂ * V < m + 1
          linarith
      · rw [Function.update_of_ne (hne _ h), old _ (hy2 i h),
          old _ ((hNm.monotone (huv i (Finset.mem_insert_of_mem h))).trans (hy2 i h))]
        exact hl3 i h

namespace ClosedCurve

variable {K : ClosedCurve} {n : ℕ}

/-- Different critical heights keep a distance. -/
lemma Strands.exists_gap (S : K.Strands n) : ∃ δ > 0, ∀ i j, S.H i < S.H j → S.H i + 3 * δ ≤ S.H j := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ range S.H, ∀ y ∈ range S.H, x < y → x + 3 * δ ≤ y := by
    refine (S.finite_H.eventually_all).2 fun x _ => (S.finite_H.eventually_all).2 fun y _ => ?_
    by_cases h : x < y
    · filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (y - x) / 3)] with δ hδ _
      linarith [hδ.2]
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, fun i j => h2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩⟩

/-- The walk along the curve from pour to pour. -/
lemma exists_walk (G : ℤ → Prop) [DecidablePred G] (j₀ : ℤ) (hadj : ∀ j, G j → ¬ G (j + 1)) (h0 : ¬ G (j₀ - 1))
    (e : ℕ → ℤ) (he0 : e 0 = j₀) (he : ∀ i, e (i + 1) = e i + if G (e i) then 2 else 1) :
    ∀ d : ℕ, ¬ G (j₀ + d - 1) → ∃ k, e k = j₀ + d ∧ k + ((Finset.range d).filter fun i : ℕ => G (j₀ + i)).card = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    rcases d with _ | d
    · exact ⟨0, by simpa using he0, by simp⟩
    have hd' : ¬ G (j₀ + d) := by
      have : j₀ + ((d + 1 : ℕ) : ℤ) - 1 = j₀ + d := by push_cast; ring
      rwa [this] at hd
    have hc : ((Finset.range (d + 1)).filter fun i : ℕ => G (j₀ + i)).card =
        ((Finset.range d).filter fun i : ℕ => G (j₀ + i)).card := by
      rw [Finset.range_add_one, Finset.filter_insert, if_neg hd']
    by_cases h : G (j₀ + d - 1)
    · rcases d with _ | d
      · exact absurd h (by simpa using h0)
      have h1 : j₀ + ((d + 1 : ℕ) : ℤ) - 1 = j₀ + d := by push_cast; ring
      rw [h1] at h
      have h2 : ¬ G (j₀ + d - 1) := fun h3 => by
        have := hadj _ h3
        rw [sub_add_cancel] at this
        exact this h
      obtain ⟨k, hk, hk'⟩ := ih d (by omega) h2
      refine ⟨k + 1, ?_, ?_⟩
      · rw [he, hk, if_pos h]; push_cast; ring
      · rw [hc, Finset.range_add_one, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp)]
        omega
    · obtain ⟨k, hk, hk'⟩ := ih d (by omega) h
      refine ⟨k + 1, ?_, ?_⟩
      · rw [he, hk, if_neg hd']; push_cast; ring
      · rw [hc]; omega

/-- **From a position to pours.** Let `G` be a set of strands such that no critical height lies between the two ends of a
strand in `G`, and no two strands in `G` have a common end. Then `n - |G|` pours are enough. -/
theorem Strands.canPour (S : K.Strands n) (G : ℤ → Prop) [DecidablePred G] (hper : ∀ j m : ℤ, G (j + m * n) ↔ G j)
    (hadj : ∀ j, G j → ¬ G (j + 1)) (hgood : ∀ j, G j → ∀ b, ¬ (S.H (S.lo j) < S.H b ∧ S.H b < S.H (S.hi j))) :
    ∃ (k : ℕ) (j₀ : ℤ), K.CanPour k ∧ k + ((Finset.range n).filter fun i : ℕ => G (j₀ + i)).card = n := by
  classical
  obtain ⟨j₀, h0⟩ : ∃ j₀, ¬ G (j₀ - 1) := by
    by_cases h : G 0
    · exact ⟨2, by simpa using hadj 0 h⟩
    · exact ⟨1, by simpa using h⟩
  let e : ℕ → ℤ := fun i => (fun x => x + if G x then 2 else 1)^[i] j₀
  have he0 : e 0 = j₀ := rfl
  have he : ∀ i, e (i + 1) = e i + if G (e i) then 2 else 1 := fun i => Function.iterate_succ_apply' _ _ _
  obtain ⟨k, hk, hkc⟩ := exists_walk G j₀ hadj h0 e he0 he n (by
    have := hper (j₀ - 1) 1
    rw [show j₀ - 1 + 1 * (n : ℤ) = j₀ + n - 1 by ring] at this
    rwa [this])
  refine ⟨k, j₀, ?_, hkc⟩
  have hem : StrictMono e := strictMono_nat_of_lt_succ fun i => by rw [he]; split_ifs <;> omega
  have heG : ∀ i, ¬ G (e i - 1) := by
    intro i
    cases i with
    | zero => exact h0
    | succ i =>
      rw [he]
      split_ifs with h
      · rw [show e i + 2 - 1 = e i + 1 by ring]; exact hadj _ h
      · rwa [add_sub_cancel_right]
  have hrange : ∀ i < k, j₀ ≤ e i ∧ e i < j₀ + n := fun i hi =>
    ⟨by rw [← he0]; exact hem.monotone (Nat.zero_le i), by rw [← hk]; exact hem hi⟩
  obtain ⟨δ, hδ, hgap⟩ := S.exists_gap
  -- the ends of the short pours
  have hf : ∀ j, ∃ s ∈ Ioo (S.t j) (S.t (j + 1)), |K.height s - S.H j| ≤ δ := by
    intro j
    have h1 : ∀ᶠ s in 𝓝[>] (S.t j), K.height s ∈ Metric.ball (S.H j) δ :=
      ((K.continuous_height.tendsto (S.t j)).eventually (Metric.ball_mem_nhds _ hδ)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (S.lt j))).exists
    rw [Metric.mem_ball, Real.dist_eq] at h2
    exact ⟨s, h3, h2.le⟩
  choose f hf1 hf2 using hf
  let bb : ℤ → ℝ := fun j => if G j then S.t (j + 1) else f j
  have hbb : ∀ j, bb j ∈ Ioc (S.t j) (S.t (j + 1)) := by
    intro j
    simp only [bb]; split_ifs
    · exact ⟨S.lt j, le_rfl⟩
    · exact ⟨(hf1 j).1, (hf1 j).2.le⟩
  -- straighten everything else
  let g : ℤ → ℝ := fun j => if G (j - 1) then S.t j else f j
  have hg : ∀ j, g j ∈ Ico (S.t j) (S.t (j + 1)) := by
    intro j
    simp only [g]; split_ifs
    · exact ⟨le_rfl, S.lt j⟩
    · exact ⟨(hf1 j).1.le, (hf1 j).2⟩
  choose γ hγc hγ using S.exists_path
  let ι := {x // x ∈ (Finset.Ico j₀ (j₀ + n)).filter fun j => ¬ G j}
  have hι : ∀ i : ι, (j₀ ≤ (i : ℤ) ∧ (i : ℤ) < j₀ + n) ∧ ¬ G i := fun i => by
    have h := Finset.mem_filter.1 i.2
    exact ⟨Finset.mem_Ico.1 h.1, h.2⟩
  have hex : ∀ j : ℤ, ∀ h ∈ Icc (min (K.height (g j)) (K.height (S.t (j + 1))))
      (max (K.height (g j)) (K.height (S.t (j + 1)))), ∃ s ∈ Icc (g j) (S.t (j + 1)), K.height s = h := by
    intro j h hh
    obtain ⟨s, hs, hsh⟩ := intermediate_value_uIcc (K.continuous_height.continuousOn (s := uIcc (g j) (S.t (j + 1)))) hh
    rw [uIcc_of_le (hg j).2.le] at hs
    exact ⟨s, hs, hsh⟩
  have hap : Apart (fun i : ι => γ i) (fun i => min (K.height (g i)) (K.height (S.t (i + 1))))
      (fun i => max (K.height (g i)) (K.height (S.t (i + 1)))) := by
    intro i j hij _ _ h hi hj heq
    obtain ⟨s, hs, hsh⟩ := hex i h hi
    obtain ⟨s', hs', hsh'⟩ := hex j h hj
    have hs1 : s ∈ Icc (S.t i) (S.t (i + 1)) := ⟨(hg i).1.trans hs.1, hs.2⟩
    have hs1' : s' ∈ Icc (S.t j) (S.t (j + 1)) := ⟨(hg j).1.trans hs'.1, hs'.2⟩
    have e1 := hγ i s hs1
    have e2 := hγ j s' hs1'
    rw [hsh] at e1
    rw [hsh'] at e2
    obtain ⟨m, hm⟩ := K.eq_add_int (K.ext_point (e1.symm.trans (heq.trans e2)) (hsh.trans hsh'.symm))
    have h4 := S.shift_mem (m := m) hs1'
    rw [← hm] at h4
    have h5 : (i : ℤ) ≠ j + m * n := by
      intro h6
      have h7 : (i : ℤ) - j₀ = (j - j₀) + m * n := by rw [h6]; ring
      have h8 := rep_unique (n := n) (by linarith [(hι i).1.1]) (by linarith [(hι i).1.2]) (by linarith [(hι j).1.1])
        (by linarith [(hι j).1.2]) h7
      exact hij (Subtype.ext (by linarith))
    -- a strand that is straightened from its start follows a strand in `G`
    have start : ∀ j, g j ≤ S.t j → G (j - 1) := by
      intro j hj
      by_contra h
      have : g j = f j := if_neg h
      rw [this] at hj
      exact absurd (hf1 j).1 (not_lt.2 hj)
    rcases S.share hs1 h4 h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · have h8 : s' = S.t j := by
        have : s = S.t j + m := by rw [h7, ← h6, S.per_mul]
        linarith
      have h9 := start j (h8 ▸ hs'.1)
      have h10 : (i : ℤ) = j - 1 + m * n := by linarith
      exact (hι i).2 (by rw [h10, hper]; exact h9)
    · have h9 := start i (h7 ▸ hs.1)
      have h10 : (i : ℤ) - 1 = j + m * n := by linarith
      rw [h10, hper] at h9
      exact (hι j).2 h9
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ s, |K.height s| ≤ B := by
    obtain ⟨B, hB⟩ := (K.isCompact_range.image continuous_snd).isBounded.exists_norm_le
    exact ⟨B, fun s => hB _ ⟨K.toFun s, ⟨s, rfl⟩, rfl⟩⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨F, c, hF⟩ := exists_track (fun i : ι => hγc i) hap (by linarith : -B ≤ B)
  let F' : Fam ℝ (ℝ × ℝ) := (F.reparam (fun _ : ℝ => 0) continuous_const).comp F.inv
  obtain ⟨L₁, hL₁, hh₁, hx₁⟩ := K.exists_horiz F' 0 (fun x => F.fg 0 x)
  have hvert : ∀ i : ι, ∀ s ∈ Icc (g i) (S.t (i + 1)), L₁.xy s = F.f 0 (c i) := by
    intro i s hs
    rw [hx₁]
    change F.f 0 (F.g (K.height s) (K.xy s)) = _
    have hs1 : s ∈ Icc (S.t i) (S.t (i + 1)) := ⟨(hg i).1.trans hs.1, hs.2⟩
    rw [← hγ i s hs1]
    have hmem : K.height s ∈ Icc (min (K.height (g i)) (K.height (S.t (i + 1))))
        (max (K.height (g i)) (K.height (S.t (i + 1)))) := by
      have a1 : g i ∈ Icc (S.t i) (S.t (i + 1)) := ⟨(hg i).1, (hg i).2.le⟩
      have a2 : S.t (i + 1) ∈ Icc (S.t i) (S.t (i + 1)) := ⟨(S.lt i).le, le_rfl⟩
      rcases Int.even_or_odd (i : ℤ) with h | h
      · exact ⟨(min_le_left _ _).trans ((S.up i h).monotoneOn a1 hs1 hs.1),
          ((S.up i h).monotoneOn hs1 a2 hs.2).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans ((S.down i h).antitoneOn hs1 a2 hs.2),
          ((S.down i h).antitoneOn a1 hs1 hs.1).trans (le_max_left _ _)⟩
    rw [hF i _ (abs_le.1 (hB s)) hmem]
  -- the layers
  let uu : ℤ → ℝ := fun j => min (K.height (S.t j)) (K.height (bb j))
  let vv : ℤ → ℝ := fun j => max (K.height (S.t j)) (K.height (bb j))
  have hslab : ∀ j, ∀ s ∈ Icc (S.t j) (bb j), uu j ≤ K.height s ∧ K.height s ≤ vv j := by
    intro j s hs
    have a1 : S.t j ∈ Icc (S.t j) (S.t (j + 1)) := ⟨le_rfl, (S.lt j).le⟩
    have a2 : bb j ∈ Icc (S.t j) (S.t (j + 1)) := ⟨(hbb j).1.le, (hbb j).2⟩
    have a3 : s ∈ Icc (S.t j) (S.t (j + 1)) := ⟨hs.1, hs.2.trans (hbb j).2⟩
    rcases Int.even_or_odd j with h | h
    · exact ⟨(min_le_left _ _).trans ((S.up j h).monotoneOn a1 a3 hs.1),
        ((S.up j h).monotoneOn a3 a2 hs.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans ((S.down j h).antitoneOn a3 a2 hs.2),
        ((S.down j h).antitoneOn a1 a3 hs.1).trans (le_max_left _ _)⟩
  have hends : ∀ j, ∃ p q, S.H p ≤ S.H q ∧ S.H p - δ ≤ uu j ∧ vv j ≤ S.H q + δ ∧
      (∀ b, ¬ (S.H p < S.H b ∧ S.H b < S.H q)) ∧ (p = j ∨ (G j ∧ p = j + 1)) ∧ (q = j ∨ (G j ∧ q = j + 1)) := by
    intro j
    by_cases h : G j
    · have hbj : bb j = S.t (j + 1) := if_pos h
      have h1 := S.H_lo_lt_hi j
      refine ⟨S.lo j, S.hi j, h1.le, ?_, ?_, hgood j h, ?_, ?_⟩
      · have : S.H (S.lo j) ≤ uu j := le_min (S.height_mem ⟨le_rfl, (S.lt j).le⟩).1
          (by rw [hbj]; exact (S.height_mem ⟨(S.lt j).le, le_rfl⟩).1)
        linarith
      · have : vv j ≤ S.H (S.hi j) := max_le (S.height_mem ⟨le_rfl, (S.lt j).le⟩).2
          (by rw [hbj]; exact (S.height_mem ⟨(S.lt j).le, le_rfl⟩).2)
        linarith
      · unfold lo; split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨h, rfl⟩
      · unfold hi; split_ifs
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl rfl
    · have hbj : bb j = f j := if_neg h
      have h1 := abs_le.1 (hf2 j)
      refine ⟨j, j, le_rfl, ?_, ?_, fun b hb => absurd (hb.1.trans hb.2) (lt_irrefl _), Or.inl rfl, Or.inl rfl⟩
      · refine le_min ?_ ?_
        · change S.H j - δ ≤ S.H j; linarith
        · rw [hbj]; linarith [h1.1]
      · refine max_le ?_ ?_
        · change S.H j ≤ S.H j + δ; linarith
        · rw [hbj]; linarith [h1.2]
  have hdis : ∀ i j, ¬ G (i - 1) → ¬ G (j - 1) → ¬ (n : ℤ) ∣ i - j → vv i < uu j ∨ vv j < uu i := by
    intro i j hGi hGj hij
    obtain ⟨p, q, a1, a2, a3, a4, a5, a6⟩ := hends i
    obtain ⟨p', q', b1, b2, b3, b4, b5, b6⟩ := hends j
    have aux : ∀ i j x y, ¬ G (i - 1) → ¬ G (j - 1) → ¬ (n : ℤ) ∣ i - j → (x = i ∨ (G i ∧ x = i + 1)) →
        (y = j ∨ (G j ∧ y = j + 1)) → S.H x ≠ S.H y := by
      intro i j x y hGi hGj hij hx hy h
      obtain ⟨m, hm⟩ := S.inj x y h
      have hm' : x = y + m * n := by linarith [mul_comm m (n : ℤ)]
      rcases hx with rfl | ⟨h1, rfl⟩ <;> rcases hy with rfl | ⟨h2, rfl⟩
      · exact hij ⟨m, hm⟩
      · refine hGi ?_
        rw [show x - 1 = j + m * n by linarith, hper]; exact h2
      · refine hGj ?_
        rw [← hper _ m, show y - 1 + m * n = i by linarith]; exact h1
      · exact hij ⟨m, by linarith⟩
    have c1 := aux i j p p' hGi hGj hij a5 b5
    have c2 := aux i j q p' hGi hGj hij a6 b5
    have c3 := aux i j p q' hGi hGj hij a5 b6
    rcases lt_or_gt_of_ne c1 with h | h
    · left
      have h1 : S.H q < S.H p' := by
        rcases lt_or_gt_of_ne c2 with h2 | h2
        · exact h2
        · exact absurd ⟨h, h2⟩ (a4 p')
      linarith [hgap _ _ h1]
    · right
      have h1 : S.H q' < S.H p := by
        rcases lt_or_gt_of_ne c3 with h2 | h2
        · exact absurd ⟨h, h2⟩ (b4 p)
        · exact h2
      linarith [hgap _ _ h1]
  obtain ⟨N, hNc, hNm, hNs, l, hl1, hl2, hl3⟩ := exists_layers (Finset.range k) (fun i => uu (e i)) (fun i => vv (e i))
    (fun i _ => min_le_max) (fun i hi j hj hij => hdis _ _ (heG i) (heG j) fun hd => by
      have h1 := hrange i (Finset.mem_range.1 hi)
      have h2 := hrange j (Finset.mem_range.1 hj)
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
      exact hij (hem.injective (by linarith)))
  rw [Finset.card_range] at hl1
  obtain ⟨L₂, hL₂, hh₂, hx₂⟩ := L₁.exists_vert (fun _ h => N h) (hNc.comp continuous_snd) (fun _ => hNm) (fun _ => hNs)
  let L := L₂.shift (S.t j₀)
  have hLh : ∀ s, L.height s = N (K.height (s + S.t j₀)) := fun s => by
    change L₂.height (s + S.t j₀) = _
    rw [hh₂, hh₁]
  have hLx : ∀ s, (L.toFun s).1 = L₁.xy (s + S.t j₀) := fun s => hx₂ _
  have hmono : ∀ j x y, S.t j ≤ x → y ≤ S.t (j + 1) →
      StrictMonoOn L.height (Icc (x - S.t j₀) (y - S.t j₀)) ∨ StrictAntiOn L.height (Icc (x - S.t j₀) (y - S.t j₀)) := by
    intro j x y hx hy
    have hm : ∀ s ∈ Icc (x - S.t j₀) (y - S.t j₀), s + S.t j₀ ∈ Icc (S.t j) (S.t (j + 1)) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases Int.even_or_odd j with h | h
    · left
      intro s hs s' hs' hss
      rw [hLh, hLh]
      exact hNm (S.up j h (hm s hs) (hm s' hs') (by linarith))
    · right
      intro s hs s' hs' hss
      rw [hLh, hLh]
      exact hNm (S.down j h (hm s hs) (hm s' hs') (by linarith))
  -- the segment after a pour lies on one straightened strand
  have hnext : ∀ i, ∃ j, ¬ G j ∧ g j = bb (e i) ∧ S.t (j + 1) = S.t (e (i + 1)) ∧ e i ≤ j ∧ j < e (i + 1) := by
    intro i
    by_cases h : G (e i)
    · refine ⟨e i + 1, hadj _ h, ?_, ?_, by omega, ?_⟩
      · have h1 : g (e i + 1) = S.t (e i + 1) := if_pos (by rwa [add_sub_cancel_right])
        rw [h1]; exact (if_pos h).symm
      · rw [he, if_pos h]; congr 1; ring
      · rw [he, if_pos h]; omega
    · refine ⟨e i, h, ?_, ?_, le_rfl, ?_⟩
      · have h1 : g (e i) = f (e i) := if_neg (heG i)
        rw [h1]; exact (if_neg h).symm
      · rw [he, if_neg h]
      · rw [he, if_neg h]; omega
  have P : L.Pouring k :=
    { a := fun i => S.t (e i) - S.t j₀
      b := fun i => bb (e i) - S.t j₀
      label := l
      a_zero := by rw [he0, sub_self]
      a_last := by
        have := S.per_mul j₀ 1
        rw [one_mul] at this
        rw [hk, this]; push_cast; ring
      a_lt_b := fun i _ => by linarith [(hbb (e i)).1]
      b_lt_a := fun i _ => by
        obtain ⟨j, -, h2, h3, -⟩ := hnext i
        have := (hg j).2
        rw [h2, h3] at this
        linarith
      label_lt := fun i hi => hl1 i (Finset.mem_range.2 hi)
      label_inj := fun i hi j hj => hl2 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)
      pour := fun i _ => hmono (e i) _ _ le_rfl (hbb (e i)).2
      slab := fun i hi s hs => by
        have h1 := hslab (e i) (s + S.t j₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h2 := hl3 i (Finset.mem_range.2 hi)
        rw [hLh]
        exact ⟨h2.1.trans_le (hNm.monotone h1.1), (hNm.monotone h1.2).trans_lt h2.2⟩
      vertical := fun i hi s hs => by
        obtain ⟨j, h1, h2, h3, h4, h5⟩ := hnext i
        have h6 : e (i + 1) ≤ j₀ + n := by rw [← hk]; exact hem.monotone hi
        let j' : ι := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(hrange i hi).1.trans h4, by omega⟩, h1⟩⟩
        have h7 := hvert j'
        have h8 : bb (e i) ≤ S.t (e (i + 1)) := by rw [← h2, ← h3]; exact (hg j).2.le
        rw [hLx, hLx, h7 _ ⟨by change g j ≤ _; rw [h2]; linarith [hs.1], by change _ ≤ S.t (j + 1); rw [h3]; linarith [hs.2]⟩,
          h7 _ ⟨by change g j ≤ _; rw [h2]; linarith, by change _ ≤ S.t (j + 1); rw [h3]; linarith⟩]
      joint := fun i _ => by
        obtain ⟨j, h1, h2, h3, h4, h5⟩ := hnext i
        exact hmono j _ _ (by rw [← h2]; exact (hg j).1) (by rw [h3]) }
  exact ⟨L, (hL₁.trans hL₂).trans (L₂.shift_same _), ⟨P⟩⟩

end ClosedCurve
end PouringKnots
