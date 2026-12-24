import PouringKnots.Knots
import PouringKnots.Sink

/-!
# Every position consists of strands between its lows and highs
-/

namespace PouringKnots

open Set Filter Topology

namespace ClosedCurve

variable {K : ClosedCurve} {n : ℕ}

lemma isLocalMax_add_int {s : ℝ} (h : IsLocalMax K.height s) (m : ℤ) : IsLocalMax K.height (s + m) := by
  have h1 : Tendsto (fun x : ℝ => x - m) (𝓝 (s + m)) (𝓝 s) := by
    have h2 : Continuous fun x : ℝ => x - m := by fun_prop
    have h3 := h2.tendsto (s + m)
    rwa [add_sub_cancel_right] at h3
  have h4 : ∀ᶠ x in 𝓝 (s + m), K.height (x - m) ≤ K.height s := h1.eventually h
  filter_upwards [h4] with x hx
  have h5 := K.height_add_int (x - m) m
  rw [sub_add_cancel] at h5
  rwa [K.height_add_int, h5]

lemma isLocalMin_add_int {s : ℝ} (h : IsLocalMin K.height s) (m : ℤ) : IsLocalMin K.height (s + m) := by
  have h1 : Tendsto (fun x : ℝ => x - m) (𝓝 (s + m)) (𝓝 s) := by
    have h2 : Continuous fun x : ℝ => x - m := by fun_prop
    have h3 := h2.tendsto (s + m)
    rwa [add_sub_cancel_right] at h3
  have h4 : ∀ᶠ x in 𝓝 (s + m), K.height s ≤ K.height (x - m) := h1.eventually h
  filter_upwards [h4] with x hx
  have h5 := K.height_add_int (x - m) m
  rw [sub_add_cancel] at h5
  rwa [K.height_add_int, h5]

lemma fract_eq (s : ℝ) : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
  rw [Int.cast_neg, ← sub_eq_add_neg]; rfl

lemma height_fract (K : ClosedCurve) (s : ℝ) : K.height (Int.fract s) = K.height s := by
  rw [fract_eq, K.height_add_int]

lemma fract_mem_highs {s : ℝ} (h : IsLocalMax K.height s) : Int.fract s ∈ K.highs :=
  ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by rw [fract_eq]; exact isLocalMax_add_int h _⟩

lemma fract_mem_lows {s : ℝ} (h : IsLocalMin K.height s) : Int.fract s ∈ K.lows :=
  ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by rw [fract_eq]; exact isLocalMin_add_int h _⟩

/-- Monotone pieces, numbered by all whole numbers. -/
structure Pieces (K : ClosedCurve) (n : ℕ) where
  t : ℤ → ℝ
  pos : 0 < n
  lt : ∀ j, t j < t (j + 1)
  per : ∀ j m : ℤ, t (j + m * n) = t j + m
  dir : ∀ j, StrictMonoOn K.height (Icc (t j) (t (j + 1))) ∨ StrictAntiOn K.height (Icc (t j) (t (j + 1)))

lemma mono_shift {x y : ℝ} (h : StrictMonoOn K.height (Icc x y)) (m : ℤ) :
    StrictMonoOn K.height (Icc (x + m) (y + m)) := by
  intro s hs t ht hst
  have := h (a := s - m) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (b := t - m) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by linarith)
  have e : ∀ s, K.height (s - m) = K.height s := fun s => by
    have := K.height_add_int (s - m) m
    rw [sub_add_cancel] at this; exact this.symm
  rwa [e, e] at this

lemma anti_shift {x y : ℝ} (h : StrictAntiOn K.height (Icc x y)) (m : ℤ) :
    StrictAntiOn K.height (Icc (x + m) (y + m)) := by
  intro s hs t ht hst
  have := h (a := s - m) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (b := t - m) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by linarith)
  have e : ∀ s, K.height (s - m) = K.height s := fun s => by
    have := K.height_add_int (s - m) m
    rw [sub_add_cancel] at this; exact this.symm
  rwa [e, e] at this

lemma IsPosition.exists_pieces (h : K.IsPosition) : ∃ n, Nonempty (K.Pieces n) := by
  obtain ⟨n, T, h0, h1, hT⟩ := h.pieces
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (h0.symm.trans h1) zero_ne_one
    · exact h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let t : ℤ → ℝ := fun j => T (j % n).toNat + ((j / n : ℤ) : ℝ)
  have key : ∀ b < n, ∀ q : ℤ, t (b + q * n) = T b + q := by
    intro b hb q
    have e1 : ((b : ℤ) + q * n) % n = b := by
      rw [Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : ((b : ℤ) + q * n) / n = q := by
      rw [Int.add_mul_ediv_right _ _ hn'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    simp only [t]
    rw [e1, e2, Int.toNat_natCast]
  have key' : ∀ b < n, ∀ q : ℤ, t (b + q * n + 1) = T (b + 1) + q := by
    intro b hb q
    rcases (by omega : b + 1 < n ∨ b + 1 = n) with h | h
    · rw [← key (b + 1) h q]; congr 1; push_cast; ring
    · have e : (b : ℤ) + q * n + 1 = (0 : ℕ) + (q + 1) * n := by
        rw [← h]; push_cast; ring
      rw [e, key 0 hn, h, h0, h1]; push_cast; ring
  have rep : ∀ j : ℤ, ∃ b < n, ∃ q : ℤ, j = b + q * n := by
    intro j
    refine ⟨(j % n).toNat, ?_, j / n, ?_⟩
    · have := Int.emod_lt_of_pos j hn'
      have := Int.emod_nonneg j hn'.ne'
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg j hn'.ne')]
      have := Int.emod_add_mul_ediv j n
      linarith [mul_comm (n : ℤ) (j / n)]
  refine ⟨n, ⟨t, hn, fun j => ?_, fun j m => ?_, fun j => ?_⟩⟩
  · obtain ⟨b, hb, q, rfl⟩ := rep j
    rw [key b hb, key' b hb]
    linarith [(hT b hb).1]
  · obtain ⟨b, hb, q, rfl⟩ := rep j
    rw [show (b : ℤ) + q * n + m * n = b + (q + m) * n by ring, key b hb, key b hb]
    push_cast; ring
  · obtain ⟨b, hb, q, rfl⟩ := rep j
    rw [key b hb, key' b hb]
    rcases (hT b hb).2 with h | h
    · exact Or.inl (mono_shift h q)
    · exact Or.inr (anti_shift h q)

/-- Two neighbouring pieces with the same direction can be joined. -/
lemma Pieces.merge (P : K.Pieces n) (hn : 2 ≤ n) (i : ℤ)
    (h : (StrictMonoOn K.height (Icc (P.t (i - 1)) (P.t i)) ∧ StrictMonoOn K.height (Icc (P.t i) (P.t (i + 1)))) ∨
      (StrictAntiOn K.height (Icc (P.t (i - 1)) (P.t i)) ∧ StrictAntiOn K.height (Icc (P.t i) (P.t (i + 1))))) :
    Nonempty (K.Pieces (n - 1)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Nat.add_sub_cancel]
  let ix : ℤ → ℤ := fun j => i + 1 + j + j / N
  have key : ∀ j, ix (j + 1) = ix j + 1 ∨ ∃ q : ℤ, ix j = i - 1 + q * (N + 1 : ℕ) ∧ ix (j + 1) = i + 1 + q * (N + 1 : ℕ) := by
    intro j
    have h1 := Int.emod_nonneg j hN.ne'
    have h2 := Int.emod_lt_of_pos j hN
    have h3 := Int.emod_add_mul_ediv j N
    set r := j % N
    set q := j / N
    rcases (by omega : r + 1 < N ∨ r + 1 = N) with h4 | h4
    · left
      have h5 : (j + 1) / N = q := by
        rw [← h3, show r + (N : ℤ) * q + 1 = (r + 1) + q * N by ring, Int.add_mul_ediv_right _ _ hN.ne',
          Int.ediv_eq_zero_of_lt (by omega) h4, zero_add]
      simp only [ix]; rw [h5]; ring
    · right
      have h5 : (j + 1) / N = q + 1 := by
        rw [← h3, show r + (N : ℤ) * q + 1 = (q + 1) * N by rw [show r = N - 1 by omega]; ring,
          Int.mul_ediv_cancel _ hN.ne']
      refine ⟨q + 1, ?_, ?_⟩
      · simp only [ix]; push_cast; linarith [mul_comm (N : ℤ) q]
      · simp only [ix]; rw [h5]; push_cast; linarith [mul_comm (N : ℤ) q]
  have e1 : ∀ q : ℤ, P.t (i - 1 + q * (N + 1 : ℕ)) = P.t (i - 1) + q := fun q => P.per _ _
  have e2 : ∀ q : ℤ, P.t (i + 1 + q * (N + 1 : ℕ)) = P.t (i + 1) + q := fun q => P.per _ _
  have h1 : P.t (i - 1) < P.t i := by simpa using P.lt (i - 1)
  have h2 := P.lt i
  refine ⟨fun j => P.t (ix j), by omega, fun j => ?_, fun j m => ?_, fun j => ?_⟩
  · rcases key j with h | ⟨q, h, h'⟩
    · rw [h]; exact P.lt _
    · rw [h, h', e1, e2]; linarith
  · have h3 : ix (j + m * N) = ix j + m * (N + 1 : ℕ) := by
      simp only [ix]; rw [Int.add_mul_ediv_right _ _ hN.ne']; push_cast; ring
    rw [h3, P.per]
  · rcases key j with h' | ⟨q, h', h''⟩
    · rw [h']; exact P.dir _
    · rw [h', h'', e1, e2]
      have h3 : Icc (P.t (i - 1)) (P.t (i + 1)) = Icc (P.t (i - 1)) (P.t i) ∪ Icc (P.t i) (P.t (i + 1)) :=
        (Icc_union_Icc_eq_Icc h1.le h2.le).symm
      rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · left
        refine mono_shift ?_ q
        rw [h3]; exact a1.union a2 (isGreatest_Icc h1.le) (isLeast_Icc h2.le)
      · right
        refine anti_shift ?_ q
        rw [h3]; exact a1.union a2 (isGreatest_Icc h1.le) (isLeast_Icc h2.le)

/-- **Normal form.** A position consists of strands that go up and down in turn. -/
theorem IsPosition.exists_strands (h : K.IsPosition) : ∃ n, Nonempty (K.Strands n) := by
  classical
  have hex := h.exists_pieces
  let n := Nat.find hex
  obtain ⟨P⟩ : Nonempty (K.Pieces n) := Nat.find_spec hex
  have hmin : ∀ m < n, ¬ Nonempty (K.Pieces m) := fun m hm => Nat.find_min hex hm
  have hn : 2 ≤ n := by
    have h0 := P.pos
    by_contra hcon
    have h1 : n = 1 := by omega
    have h2 := P.per 0 1
    have h1' : (n : ℤ) = 1 := by exact_mod_cast h1
    rw [show (0 : ℤ) + 1 * (n : ℤ) = 1 by omega, Int.cast_one] at h2
    have h3 : K.height (P.t 1) = K.height (P.t 0) := by
      rw [h2]; exact K.height_periodic _
    have h4 := P.lt 0
    have h5 := P.dir 0
    rw [zero_add] at h4 h5
    rcases h5 with h5 | h5
    · exact absurd h3 (h5 ⟨le_rfl, h4.le⟩ ⟨h4.le, le_rfl⟩ h4).ne'
    · exact absurd h3 (h5 ⟨le_rfl, h4.le⟩ ⟨h4.le, le_rfl⟩ h4).ne
  let D : ℤ → Prop := fun j => StrictMonoOn K.height (Icc (P.t j) (P.t (j + 1)))
  have hD : ∀ j, ¬ D j → StrictAntiOn K.height (Icc (P.t j) (P.t (j + 1))) := fun j hj => (P.dir j).resolve_left hj
  have hstep : ∀ j, D (j + 1) ↔ ¬ D j := by
    intro j
    constructor
    · intro h1 h2
      refine hmin (n - 1) (by omega) (P.merge hn (j + 1) (Or.inl ⟨?_, h1⟩))
      rw [add_sub_cancel_right]; exact h2
    · intro h1
      by_contra h2
      refine hmin (n - 1) (by omega) (P.merge hn (j + 1) (Or.inr ⟨?_, hD _ h2⟩))
      rw [add_sub_cancel_right]; exact hD _ h1
  have hall : ∀ j : ℤ, D j ↔ (Even j ↔ D 0) := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep, ih, Int.even_add_one]; tauto
    | pred k ih =>
      have h1 := hstep (-(k : ℤ) - 1)
      have h2 : Even (-(k : ℤ)) ↔ ¬ Even (-(k : ℤ) - 1) := by
        have := Int.even_add_one (n := -(k : ℤ) - 1)
        rwa [sub_add_cancel] at this
      rw [sub_add_cancel] at h1
      tauto
  have hper : D n ↔ D 0 := by
    have h1 := P.per 0 1
    have h2 := P.per 1 1
    rw [one_mul] at h1 h2
    rw [zero_add] at h1
    rw [add_comm (1 : ℤ)] at h2
    constructor
    · intro h3
      have h4 : StrictMonoOn K.height (Icc (P.t n) (P.t (n + 1))) := h3
      rw [h1, h2] at h4
      have h5 := mono_shift h4 (-1)
      push_cast at h5
      rw [add_neg_cancel_right, add_neg_cancel_right] at h5
      change StrictMonoOn K.height (Icc (P.t 0) (P.t (0 + 1)))
      rwa [zero_add]
    · intro h3
      have h4 : StrictMonoOn K.height (Icc (P.t 0) (P.t (0 + 1))) := h3
      rw [zero_add] at h4
      change StrictMonoOn K.height (Icc (P.t n) (P.t (n + 1)))
      rw [h1, h2]
      exact mono_shift h4 1
  have heven : Even n := by
    have h1 := hall n
    rw [Int.even_coe_nat] at h1
    tauto
  obtain ⟨o, ho⟩ : ∃ o, D o := by
    by_cases h0 : D 0
    · exact ⟨0, h0⟩
    · exact ⟨0 + 1, (hstep 0).2 h0⟩
  have ho' := (hall o).1 ho
  have hup : ∀ j, Even j → D (j + o) := fun j hj => by
    rw [hall, Int.even_add]; tauto
  have hdn : ∀ j, Odd j → StrictAntiOn K.height (Icc (P.t (j + o)) (P.t (j + o + 1))) := fun j hj => by
    refine hD _ fun h1 => ?_
    rw [hall, Int.even_add] at h1
    have := Int.not_even_iff_odd.2 hj
    tauto
  let t : ℤ → ℝ := fun j => P.t (j + o)
  have ht1 : ∀ j, t (j + 1) = P.t (j + o + 1) := fun j => by simp only [t]; congr 1; ring
  have hlt : ∀ j, t j < t (j + 1) := fun j => by rw [ht1]; exact P.lt _
  have hpm : ∀ j m : ℤ, t (j + m * n) = t j + m := fun j m => by
    simp only [t]; rw [show j + m * n + o = j + o + m * n by ring, P.per]
  have hloc : ∀ j, Int.fract (t j) ∈ K.highs ∪ K.lows := by
    intro j
    have e : j - 1 + 1 = j := sub_add_cancel j 1
    have h1 := hlt (j - 1)
    rw [e] at h1
    rcases Int.even_or_odd j with hj | hj
    · right
      refine fract_mem_lows (isLocalMin_of_sides h1 (hlt j) ?_ ?_)
      · have := hdn (j - 1) (hj.sub_odd odd_one)
        rwa [← ht1, e] at this
      · have : StrictMonoOn K.height (Icc (P.t (j + o)) (P.t (j + o + 1))) := hup j hj
        rwa [← ht1] at this
    · left
      refine fract_mem_highs (isLocalMax_of_sides h1 (hlt j) ?_ ?_)
      · have : StrictMonoOn K.height (Icc (P.t (j - 1 + o)) (P.t (j - 1 + o + 1))) := hup (j - 1) (hj.sub_odd odd_one)
        rwa [← ht1, e] at this
      · have := hdn j hj
        rwa [← ht1] at this
  refine ⟨n, ⟨t, P.pos, heven, hlt, fun j => ?_, fun j hj => ?_, fun j hj => ?_, fun i j hij => ?_⟩⟩
  · simpa using hpm j 1
  · rw [ht1]; exact hup j hj
  · rw [ht1]; exact hdn j hj
  · have h1 := h.heights (hloc i) (hloc j) (by rw [K.height_fract, K.height_fract]; exact hij)
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h1
    have h2 : t i = t (j + m * n) := by rw [hpm]; linarith
    have h3 : i = j + m * n := (strictMono_int_of_lt_succ hlt).injective h2
    exact ⟨m, by rw [h3]; ring⟩

namespace Strands

variable (S : K.Strands n)

lemma isMin {j : ℤ} (hj : Even j) : IsLocalMin K.height (S.t j) := by
  have h1 := S.lt (j - 1)
  have h2 := S.down (j - 1) (hj.sub_odd odd_one)
  rw [sub_add_cancel] at h1 h2
  exact isLocalMin_of_sides h1 (S.lt j) h2 (S.up j hj)

lemma isMax {j : ℤ} (hj : Odd j) : IsLocalMax K.height (S.t j) := by
  have h1 := S.lt (j - 1)
  have h2 := S.up (j - 1) (hj.sub_odd odd_one)
  rw [sub_add_cancel] at h1 h2
  exact isLocalMax_of_sides h1 (S.lt j) h2 (S.down j hj)

lemma exists_of_isMin {s : ℝ} (h : IsLocalMin K.height s) : ∃ j, Even j ∧ s = S.t j := by
  obtain ⟨j, hj⟩ := S.exists_strand s
  have hs : s ∈ Icc (S.t j) (S.t (j + 1)) := ⟨hj.1, hj.2.le⟩
  rcases Int.even_or_odd j with h1 | h1
  · rcases hj.1.eq_or_lt with h2 | h2
    · exact ⟨j, h1, h2.symm⟩
    · refine absurd h (not_min_left h2 fun x hx => ?_)
      exact S.up j h1 ⟨hx.1.le, hx.2.le.trans hs.2⟩ hs hx.2
  · refine absurd h (not_min_right hj.2 fun x hx => ?_)
    exact S.down j h1 hs ⟨hs.1.trans hx.1.le, hx.2.le⟩ hx.1

lemma exists_of_isMax {s : ℝ} (h : IsLocalMax K.height s) : ∃ j, Odd j ∧ s = S.t j := by
  obtain ⟨j, hj⟩ := S.exists_strand s
  have hs : s ∈ Icc (S.t j) (S.t (j + 1)) := ⟨hj.1, hj.2.le⟩
  rcases Int.even_or_odd j with h1 | h1
  · refine absurd h (not_max_right hj.2 fun x hx => ?_)
    exact S.up j h1 hs ⟨hs.1.trans hx.1.le, hx.2.le⟩ hx.1
  · rcases hj.1.eq_or_lt with h2 | h2
    · exact ⟨j, h1, h2.symm⟩
    · refine absurd h (not_max_left h2 fun x hx => ?_)
      exact S.down j h1 ⟨hx.1.le, hx.2.le.trans hs.2⟩ hs hx.2

include S in
/-- There are half as many highs as strands. -/
lemma two_mul_highs : K.highs.Finite ∧ 2 * K.highs.ncard = n := by
  obtain ⟨M, hM⟩ := S.even
  have h1 : K.highs = (fun k : ℕ => Int.fract (S.t (2 * k + 1))) '' (Finset.range M : Set ℕ) := by
    ext s
    constructor
    · intro hs
      obtain ⟨j, hj, hj'⟩ := S.exists_of_isMax hs.2
      obtain ⟨m, h1, h2⟩ := S.exists_rep 0 j
      have h3 : Odd (j + m * n) := by
        refine hj.add_even (Even.mul_left ?_ m)
        exact (Int.even_coe_nat n).2 S.even
      obtain ⟨k, hk⟩ := h3
      refine ⟨k.toNat, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
      have h4 : (2 * (k.toNat : ℤ) + 1) = j + m * n := by omega
      dsimp only
      rw [h4, S.per_mul, ← hj', Int.fract_add_intCast]
      exact Int.fract_eq_self.2 hs.1
    · rintro ⟨k, -, rfl⟩
      exact fract_mem_highs (S.isMax ⟨k, rfl⟩)
  have h2 : InjOn (fun k : ℕ => Int.fract (S.t (2 * k + 1))) (Finset.range M : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hij
    have h3 : S.t (2 * i + 1) = S.t ((2 * j + 1) + m * n) := by rw [S.per_mul]; linarith
    have h4 := rep_unique (n := n) (by omega) (by omega) (by omega) (by omega) (S.strictMono.injective h3)
    omega
  refine ⟨by rw [h1]; exact (Finset.finite_toSet _).image _, ?_⟩
  rw [h1, h2.ncard_image, ncard_coe_finset, Finset.card_range]
  omega

end Strands

end ClosedCurve
end PouringKnots
