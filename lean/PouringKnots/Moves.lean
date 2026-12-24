import PouringKnots.Basic
import PouringKnots.Family

/-!
# Motions of space, and the strands of a position
-/

namespace PouringKnots

open Set Filter Topology

lemma isHomeomorph_of_inv {X : Type*} [TopologicalSpace X] {f g : X → X} (hf : Continuous f) (hg : Continuous g)
    (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) : IsHomeomorph f :=
  (Homeomorph.mk ⟨f, g, h1, h2⟩ hf hg).isHomeomorph

namespace ClosedCurve

/-- The horizontal position along the curve. -/
def xy (K : ClosedCurve) (s : ℝ) : ℝ × ℝ := (K.toFun s).1

lemma ext_point (K : ClosedCurve) {s t : ℝ} (h1 : K.xy s = K.xy t) (h2 : K.height s = K.height t) :
    K.toFun s = K.toFun t := Prod.ext h1 h2

lemma continuous_xy (K : ClosedCurve) : Continuous K.xy := continuous_fst.comp K.continuous_toFun

lemma continuous_height (K : ClosedCurve) : Continuous K.height := continuous_snd.comp K.continuous_toFun

lemma add_int (K : ClosedCurve) (s : ℝ) (m : ℤ) : K.toFun (s + m) = K.toFun s := by
  simpa using (K.periodic.int_mul m) s

lemma height_add_int (K : ClosedCurve) (s : ℝ) (m : ℤ) : K.height (s + m) = K.height s := by
  unfold height; rw [K.add_int]

lemma xy_add_int (K : ClosedCurve) (s : ℝ) (m : ℤ) : K.xy (s + m) = K.xy s := by
  unfold xy; rw [K.add_int]

lemma eq_add_int (K : ClosedCurve) {s t : ℝ} (h : K.toFun s = K.toFun t) : ∃ m : ℤ, s = t + m := by
  have h1 : ∀ s, K.toFun (Int.fract s) = K.toFun s := fun s => by
    have := K.add_int s (-⌊s⌋)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  have h2 : Int.fract s = Int.fract t := K.injOn ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (by rw [h1, h1, h])
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h2
  exact ⟨m, by linarith⟩

lemma isCompact_range (K : ClosedCurve) : IsCompact (range K.toFun) := by
  have h : range K.toFun = K.toFun '' Icc 0 1 := by
    refine subset_antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have := K.add_int s (-⌊s⌋)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  rw [h]
  exact isCompact_Icc.image K.continuous_toFun

/-! ### Isotopies -/

lemma SameKnot.of_range {K L : ClosedCurve} (h : range K.toFun = range L.toFun) : SameKnot K L :=
  ⟨fun p => p.2, continuous_snd, fun _ _ => IsHomeomorph.id, fun _ => rfl, by simpa using h⟩

lemma sameKnot_refl (K : ClosedCurve) : SameKnot K K := SameKnot.of_range rfl

lemma SameKnot.trans {K L M : ClosedCurve} (h1 : SameKnot K L) (h2 : SameKnot L M) : SameKnot K M := by
  obtain ⟨H, hc, hh, h0, h1⟩ := h1
  obtain ⟨G, gc, gh, g0, g1⟩ := h2
  refine ⟨fun p => G (p.1, H p), gc.comp (continuous_fst.prodMk hc), fun s hs => (gh s hs).comp (hh s hs), fun x => ?_, ?_⟩
  · change G (0, H (0, x)) = x
    rw [h0, g0]
  · rw [← g1, ← h1, image_image]

/-- The image of a curve under an injective continuous map of space. -/
def map (K : ClosedCurve) (e : Space → Space) (hc : Continuous e) (hi : Function.Injective e) : ClosedCurve where
  toFun s := e (K.toFun s)
  continuous_toFun := hc.comp K.continuous_toFun
  periodic s := by change e (K.toFun (s + 1)) = _; rw [K.periodic]
  injOn := fun _ hs _ ht h => K.injOn hs ht (hi h)

/-- A motion of space that keeps all heights. -/
theorem exists_horiz (K : ClosedCurve) (F : Fam ℝ (ℝ × ℝ)) (c : ℝ) (hF : ∀ x, F.f c x = x) :
    ∃ L, SameKnot K L ∧ (∀ s, L.height s = K.height s) ∧ ∀ s, L.xy s = F.f (K.height s) (K.xy s) := by
  let H : ℝ × Space → Space := fun p => (F.f (c + p.1 * (p.2.2 - c)) p.2.1, p.2.2)
  let G : ℝ × Space → Space := fun p => (F.g (c + p.1 * (p.2.2 - c)) p.2.1, p.2.2)
  have hH : Continuous H := (F.cont_f (by fun_prop) (by fun_prop)).prodMk (by fun_prop)
  have hG : Continuous G := (F.cont_g (by fun_prop) (by fun_prop)).prodMk (by fun_prop)
  have e1 : ∀ t x, G (t, H (t, x)) = x := fun t x => Prod.ext (F.gf _ _) rfl
  have e2 : ∀ t x, H (t, G (t, x)) = x := fun t x => Prod.ext (F.fg _ _) rfl
  have hh : ∀ t, IsHomeomorph fun x => H (t, x) := fun t =>
    isHomeomorph_of_inv (hH.comp (by fun_prop)) (hG.comp (by fun_prop : Continuous fun x : Space => (t, x)))
      (e1 t) (e2 t)
  refine ⟨K.map (fun x => H (1, x)) (hh 1).continuous (hh 1).injective, ⟨H, hH, fun t _ => hh t, fun x => ?_, ?_⟩,
    fun s => rfl, fun s => ?_⟩
  · refine Prod.ext ?_ rfl
    change F.f (c + 0 * (x.2 - c)) x.1 = x.1
    rw [zero_mul, add_zero, hF]
  · rw [← range_comp]; rfl
  · change F.f (c + 1 * (K.height s - c)) (K.xy s) = _
    rw [one_mul, add_sub_cancel]

/-- A convex combination of the identity and an increasing bijection of the line. -/
lemma convex_mono {N : ℝ → ℝ} (hc : Continuous N) (hm : StrictMono N) (hs : Function.Surjective N) {τ : ℝ}
    (h2 : 0 ≤ τ) (h3 : τ ≤ 1) :
    StrictMono (fun h => (1 - τ) * h + τ * N h) ∧ Function.Surjective fun h => (1 - τ) * h + τ * N h := by
  constructor
  · intro h h' hlt
    have h1 := hm hlt
    dsimp only
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]; linarith
    · have := mul_lt_mul_of_pos_left h1 h4
      have := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 h3)
      linarith
  · intro y
    obtain ⟨p, hp⟩ := hs y
    have hc' : Continuous fun h => (1 - τ) * h + τ * N h := by fun_prop
    have lo : (1 - τ) * (min p y) + τ * N (min p y) ≤ y := by
      have h4 : N (min p y) ≤ y := by rw [← hp]; exact hm.monotone (by rw [hp]; exact min_le_left _ _)
      have := mul_le_mul_of_nonneg_left (min_le_right p y) (sub_nonneg.2 h3)
      have := mul_le_mul_of_nonneg_left h4 h2
      linarith
    have hi : y ≤ (1 - τ) * (max p y) + τ * N (max p y) := by
      have h4 : y ≤ N (max p y) := by rw [← hp]; exact hm.monotone (by rw [hp]; exact le_max_left _ _)
      have := mul_le_mul_of_nonneg_left (le_max_right p y) (sub_nonneg.2 h3)
      have := mul_le_mul_of_nonneg_left h4 h2
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc ((min_le_left p y).trans (le_max_left p y)) hc'.continuousOn ⟨lo, hi⟩
    exact ⟨x, hx⟩

/-- A motion of space that moves every point vertically. -/
theorem exists_vert (K : ClosedCurve) (w : ℝ × ℝ → ℝ → ℝ) (hw : Continuous fun p : (ℝ × ℝ) × ℝ => w p.1 p.2)
    (hm : ∀ x, StrictMono (w x)) (hs : ∀ x, Function.Surjective (w x)) :
    ∃ L, SameKnot K L ∧ (∀ s, L.height s = w (K.xy s) (K.height s)) ∧ ∀ s, L.xy s = K.xy s := by
  let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => le_max_left _ _
  have hτ1 : ∀ t, τ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  let u : ℝ × (ℝ × ℝ) → ℝ → ℝ := fun a h => (1 - τ a.1) * h + τ a.1 * w a.2 h
  have hτc : Continuous τ := by fun_prop
  have hu : Continuous fun p : (ℝ × (ℝ × ℝ)) × ℝ => u p.1 p.2 := by
    refine ((continuous_const.sub (hτc.comp (by fun_prop))).mul continuous_snd).add
      ((hτc.comp (by fun_prop)).mul (hw.comp (by fun_prop : Continuous fun p : (ℝ × (ℝ × ℝ)) × ℝ => (p.1.2, p.2))))
  have hwc : ∀ x, Continuous (w x) := fun x => hw.comp (by fun_prop : Continuous fun h : ℝ => (x, h))
  have hum : ∀ a, StrictMono (u a) := fun a => (convex_mono (hwc a.2) (hm a.2) (hs a.2) (hτ0 a.1) (hτ1 a.1)).1
  have hus : ∀ a, Function.Surjective (u a) := fun a =>
    (convex_mono (hwc a.2) (hm a.2) (hs a.2) (hτ0 a.1) (hτ1 a.1)).2
  let F := Fam.ofMono u hu hum hus
  let H : ℝ × Space → Space := fun p => (p.2.1, F.f (p.1, p.2.1) p.2.2)
  let G : ℝ × Space → Space := fun p => (p.2.1, F.g (p.1, p.2.1) p.2.2)
  have hH : Continuous H := (by fun_prop : Continuous fun p : ℝ × Space => p.2.1).prodMk
    (F.cont_f (by fun_prop) (by fun_prop))
  have hG : Continuous G := (by fun_prop : Continuous fun p : ℝ × Space => p.2.1).prodMk
    (F.cont_g (by fun_prop) (by fun_prop))
  have e1 : ∀ t x, G (t, H (t, x)) = x := fun t x => Prod.ext rfl (F.gf _ _)
  have e2 : ∀ t x, H (t, G (t, x)) = x := fun t x => Prod.ext rfl (F.fg _ _)
  have hh : ∀ t, IsHomeomorph fun x => H (t, x) := fun t =>
    isHomeomorph_of_inv (hH.comp (by fun_prop)) (hG.comp (by fun_prop : Continuous fun x : Space => (t, x)))
      (e1 t) (e2 t)
  refine ⟨K.map (fun x => H (1, x)) (hh 1).continuous (hh 1).injective, ⟨H, hH, fun t _ => hh t, fun x => ?_, ?_⟩,
    fun s => ?_, fun s => rfl⟩
  · refine Prod.ext rfl ?_
    change (1 - τ 0) * x.2 + τ 0 * w x.1 x.2 = x.2
    have : τ 0 = 0 := by simp [τ]
    rw [this]; ring
  · rw [← range_comp]; rfl
  · change (1 - τ 1) * K.height s + τ 1 * w (K.xy s) (K.height s) = _
    have : τ 1 = 1 := by simp [τ]
    rw [this]; ring

/-- The mirror image in a horizontal plane. -/
def flip (K : ClosedCurve) : ClosedCurve :=
  K.map (fun x => (x.1, -x.2)) (by fun_prop) fun x y h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (neg_injective h2)

lemma flip_height (K : ClosedCurve) (s : ℝ) : K.flip.height s = -K.height s := rfl

lemma flip_xy (K : ClosedCurve) (s : ℝ) : K.flip.xy s = K.xy s := rfl

lemma SameKnot.flip {K L : ClosedCurve} (h : SameKnot K L) : SameKnot K.flip L.flip := by
  obtain ⟨H, hc, hh, h0, h1⟩ := h
  let σ : Space → Space := fun x => (x.1, -x.2)
  have hσ : Continuous σ := by fun_prop
  have σσ : ∀ x, σ (σ x) = x := fun x => Prod.ext rfl (neg_neg _)
  have hσh : IsHomeomorph σ := isHomeomorph_of_inv hσ hσ σσ σσ
  refine ⟨fun p => σ (H (p.1, σ p.2)), hσ.comp (hc.comp (continuous_fst.prodMk (hσ.comp continuous_snd))),
    fun s hs => hσh.comp ((hh s hs).comp hσh), fun x => ?_, ?_⟩
  · change σ (H (0, σ x)) = x
    rw [h0, σσ]
  · have e1 : ∀ M : ClosedCurve, range M.flip.toFun = σ '' range M.toFun := fun M => by rw [← range_comp]; rfl
    rw [e1, e1, ← h1, image_image, image_image]
    refine image_congr fun x _ => ?_
    change σ (H (1, σ (σ x))) = _
    rw [σσ]

lemma flip_flip_range (K : ClosedCurve) : range K.flip.flip.toFun = range K.toFun := by
  congr 1
  funext s
  exact Prod.ext rfl (neg_neg _)

lemma SameKnot.of_flip {K L : ClosedCurve} (h : SameKnot K.flip L) : SameKnot K L.flip :=
  (SameKnot.of_range K.flip_flip_range.symm).trans h.flip

/-- A change of the starting point. -/
def shift (K : ClosedCurve) (c : ℝ) : ClosedCurve where
  toFun s := K.toFun (s + c)
  continuous_toFun := K.continuous_toFun.comp (by fun_prop)
  periodic s := by
    change K.toFun (s + 1 + c) = K.toFun (s + c)
    rw [add_right_comm, K.periodic]
  injOn := fun s hs t ht h => by
    obtain ⟨m, hm⟩ := K.eq_add_int h
    have h1 : s = t + m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h3 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have h4 : m < 1 := by exact_mod_cast h2
    have h5 : -1 < m := by exact_mod_cast h3
    have h6 : m = 0 := by omega
    rw [h1, h6]; simp

lemma shift_same (K : ClosedCurve) (c : ℝ) : SameKnot K (K.shift c) := by
  refine SameKnot.of_range (subset_antisymm ?_ ?_)
  · rintro _ ⟨s, rfl⟩
    exact ⟨s - c, by change K.toFun (s - c + c) = _; rw [sub_add_cancel]⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨s + c, rfl⟩

/-! ### Strands -/

/-- The critical points `t j`, in the order of travel, and the `n` strands between them. Lows have even numbers and
highs have odd numbers. -/
structure Strands (K : ClosedCurve) (n : ℕ) where
  t : ℤ → ℝ
  pos : 0 < n
  even : Even n
  lt : ∀ j, t j < t (j + 1)
  per : ∀ j, t (j + n) = t j + 1
  up : ∀ j, Even j → StrictMonoOn K.height (Icc (t j) (t (j + 1)))
  down : ∀ j, Odd j → StrictAntiOn K.height (Icc (t j) (t (j + 1)))
  inj : ∀ i j, K.height (t i) = K.height (t j) → (n : ℤ) ∣ i - j

namespace Strands

variable {K : ClosedCurve} {n : ℕ} (S : K.Strands n)

/-- The critical heights. -/
def H (j : ℤ) : ℝ := K.height (S.t j)

lemma strictMono : StrictMono S.t := strictMono_int_of_lt_succ S.lt

lemma per_mul (j m : ℤ) : S.t (j + m * n) = S.t j + m := by
  have h1 : ∀ m : ℕ, ∀ j, S.t (j + m * n) = S.t j + m := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      have : j + ((m + 1 : ℕ) : ℤ) * n = (j + m * n) + n := by push_cast; ring
      rw [this, S.per, ih]
      push_cast; ring
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact_mod_cast h1 k j
  · have := h1 k (j + -(k : ℤ) * n)
    rw [show j + -(k : ℤ) * n + k * n = j by ring] at this
    rw [this]; push_cast; ring

lemma H_per (j m : ℤ) : S.H (j + m * n) = S.H j := by
  unfold H; rw [S.per_mul, K.height_add_int]

lemma H_eq_of_dvd {i j : ℤ} (h : (n : ℤ) ∣ i - j) : S.H i = S.H j := by
  obtain ⟨m, hm⟩ := h
  rw [show i = j + m * n by rw [mul_comm]; linarith, S.H_per]

/-- Every parameter lies on a strand. -/
lemma exists_strand (s : ℝ) : ∃ j, s ∈ Ico (S.t j) (S.t (j + 1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 S.pos
  have h1 : ∃ b : ℤ, ∀ z : ℤ, S.t z ≤ s → z ≤ b := by
    refine ⟨(⌈s - S.t 0⌉ + 1) * n, fun z hz => ?_⟩
    by_contra hcon
    push Not at hcon
    have h2 := S.strictMono hcon
    have h3 := S.per_mul 0 (⌈s - S.t 0⌉ + 1)
    rw [zero_add] at h3
    rw [h3] at h2
    push_cast at h2
    linarith [Int.le_ceil (s - S.t 0)]
  have h2 : ∃ z : ℤ, S.t z ≤ s := by
    refine ⟨0 + ⌊s - S.t 0⌋ * n, ?_⟩
    rw [S.per_mul]
    linarith [Int.floor_le (s - S.t 0)]
  obtain ⟨j, hj, hj'⟩ := Int.exists_greatest_of_bdd h1 h2
  refine ⟨j, hj, ?_⟩
  by_contra hcon
  have := hj' (j + 1) (not_lt.1 hcon)
  omega

include S in
/-- Every number has a representative in a given range of length `n`. -/
lemma exists_rep (a j : ℤ) : ∃ m : ℤ, a ≤ j + m * n ∧ j + m * n < a + n := by
  have hn : (0 : ℤ) < n := by exact_mod_cast S.pos
  refine ⟨-((j - a) / n), ?_, ?_⟩
  · have := Int.emod_nonneg (j - a) hn.ne'
    have h2 := Int.emod_add_mul_ediv (j - a) n
    linarith [mul_comm (n : ℤ) ((j - a) / n)]
  · have := Int.emod_lt_of_pos (j - a) hn
    have h2 := Int.emod_add_mul_ediv (j - a) n
    linarith [mul_comm (n : ℤ) ((j - a) / n)]

/-- Every parameter lies on a strand, up to a shift by a whole number, with a number in a given range. -/
lemma exists_strand_rep (a : ℤ) (s : ℝ) :
    ∃ j m : ℤ, a ≤ j ∧ j < a + n ∧ s + m ∈ Icc (S.t j) (S.t (j + 1)) := by
  obtain ⟨j, hj⟩ := S.exists_strand s
  obtain ⟨m, h1, h2⟩ := S.exists_rep a j
  refine ⟨j + m * n, m, h1, h2, ?_⟩
  rw [show j + m * n + 1 = (j + 1) + m * n by ring, S.per_mul, S.per_mul]
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

lemma shift_mem {j m : ℤ} {s : ℝ} (hs : s ∈ Icc (S.t j) (S.t (j + 1))) :
    s + m ∈ Icc (S.t (j + m * n)) (S.t (j + m * n + 1)) := by
  rw [show j + m * n + 1 = (j + 1) + m * n by ring, S.per_mul, S.per_mul]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma toFun_eq_of_dvd {i j : ℤ} (h : (n : ℤ) ∣ i - j) : K.toFun (S.t i) = K.toFun (S.t j) := by
  obtain ⟨m, hm⟩ := h
  rw [show i = j + m * n by rw [mul_comm]; linarith, S.per_mul, K.add_int]

lemma finite_H : (range S.H).Finite := by
  refine ((finite_Ico (0 : ℤ) n).image S.H).subset ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨m, h1, h2⟩ := S.exists_rep 0 j
  exact ⟨j + m * n, ⟨h1, by linarith⟩, S.H_per j m⟩

include S in
lemma even_of_dvd {i j : ℤ} (h : (n : ℤ) ∣ i - j) (hj : Even j) : Even i := by
  obtain ⟨m, hm⟩ := h
  have h1 : Even ((n : ℤ) * m) := ((Int.even_coe_nat n).2 S.even).mul_right m
  rw [← hm] at h1
  simpa using h1.add hj

lemma rep_unique {n : ℕ} {i j m : ℤ} (hi : 0 ≤ i) (hi' : i < n) (hj : 0 ≤ j) (hj' : j < n) (h : i = j + m * n) : i = j := by
  have h1 : (n : ℤ) ∣ i - j := ⟨m, by rw [h]; ring⟩
  have h2 : (i - j) = 0 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

/-- Two different strands share at most an end. -/
lemma share {i j : ℤ} {s : ℝ} (hi : s ∈ Icc (S.t i) (S.t (i + 1))) (hj : s ∈ Icc (S.t j) (S.t (j + 1)))
    (hij : i ≠ j) : (j = i + 1 ∧ s = S.t (i + 1)) ∨ (i = j + 1 ∧ s = S.t i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · left
    have h1 := S.strictMono.monotone (by omega : i + 1 ≤ j)
    have h2 : s = S.t (i + 1) := le_antisymm hi.2 (h1.trans hj.1)
    refine ⟨?_, h2⟩
    have h3 : S.t j ≤ S.t (i + 1) := hj.1.trans hi.2
    have := S.strictMono.le_iff_le.1 h3
    omega
  · right
    have h1 := S.strictMono.monotone (by omega : j + 1 ≤ i)
    have h2 : s = S.t i := le_antisymm (hj.2.trans h1) hi.1
    refine ⟨?_, h2⟩
    have h3 : S.t i ≤ S.t (j + 1) := hi.1.trans hj.2
    have := S.strictMono.le_iff_le.1 h3
    omega

/-- The number of the low end of a strand. -/
def lo (_S : K.Strands n) (j : ℤ) : ℤ := if Even j then j else j + 1

/-- The number of the high end of a strand. -/
def hi (_S : K.Strands n) (j : ℤ) : ℤ := if Even j then j + 1 else j

lemma lo_eq_of_even {i k : ℤ} (hk : Even k) (h : S.t k ∈ Icc (S.t i) (S.t (i + 1))) : S.lo i = k := by
  have h1 := S.strictMono.le_iff_le.1 h.1
  have h2 := S.strictMono.le_iff_le.1 h.2
  unfold lo
  split_ifs with h3
  · rcases (by omega : k = i ∨ k = i + 1) with h4 | h4
    · exact h4.symm
    · rw [h4] at hk
      exact absurd hk (by rw [Int.not_even_iff_odd]; exact h3.add_one)
  · rcases (by omega : k = i ∨ k = i + 1) with h4 | h4
    · exact absurd (h4 ▸ hk) h3
    · exact h4.symm

lemma lo_even (j : ℤ) : Even (S.lo j) := by
  unfold lo; split_ifs with h
  · exact h
  · exact (Int.not_even_iff_odd.1 h).add_one

lemma hi_odd (j : ℤ) : Odd (S.hi j) := by
  unfold hi; split_ifs with h
  · exact h.add_one
  · exact Int.not_even_iff_odd.1 h

/-- The heights on a strand. -/
lemma height_mem {j : ℤ} {s : ℝ} (hs : s ∈ Icc (S.t j) (S.t (j + 1))) :
    K.height s ∈ Icc (S.H (S.lo j)) (S.H (S.hi j)) := by
  have h1 : S.t j ∈ Icc (S.t j) (S.t (j + 1)) := ⟨le_rfl, (S.lt j).le⟩
  have h2 : S.t (j + 1) ∈ Icc (S.t j) (S.t (j + 1)) := ⟨(S.lt j).le, le_rfl⟩
  unfold lo hi H
  split_ifs with h
  · exact ⟨(S.up j h).monotoneOn h1 hs hs.1, (S.up j h).monotoneOn hs h2 hs.2⟩
  · have h' := Int.not_even_iff_odd.1 h
    exact ⟨(S.down j h').antitoneOn hs h2 hs.2, (S.down j h').antitoneOn h1 hs hs.1⟩

lemma injOn_strand (j : ℤ) : InjOn K.height (Icc (S.t j) (S.t (j + 1))) := by
  rcases Int.even_or_odd j with h | h
  · exact (S.up j h).injOn
  · exact (S.down j h).injOn

lemma lo_mem (j : ℤ) : S.t (S.lo j) ∈ Icc (S.t j) (S.t (j + 1)) := by
  unfold lo; split_ifs
  · exact ⟨le_rfl, (S.lt j).le⟩
  · exact ⟨(S.lt j).le, le_rfl⟩

lemma hi_mem (j : ℤ) : S.t (S.hi j) ∈ Icc (S.t j) (S.t (j + 1)) := by
  unfold hi; split_ifs
  · exact ⟨(S.lt j).le, le_rfl⟩
  · exact ⟨le_rfl, (S.lt j).le⟩

lemma lo_ne_hi (j : ℤ) : S.lo j ≠ S.hi j := by
  unfold lo hi; split_ifs <;> omega

lemma H_lo_lt_hi (j : ℤ) : S.H (S.lo j) < S.H (S.hi j) := by
  refine lt_of_le_of_ne (S.height_mem (S.lo_mem j)).2 fun h => S.lo_ne_hi j ?_
  exact S.strictMono.injective (S.injOn_strand j (S.lo_mem j) (S.hi_mem j) h)

/-- A strand passes every height between its ends. -/
lemma exists_height {j : ℤ} {z : ℝ} (hz : z ∈ Icc (S.H (S.lo j)) (S.H (S.hi j))) :
    ∃ s ∈ Icc (S.t j) (S.t (j + 1)), K.height s = z := by
  have hc := K.continuous_height.continuousOn (s := Icc (S.t j) (S.t (j + 1)))
  unfold lo hi H at hz
  split_ifs at hz
  · exact intermediate_value_Icc (S.lt j).le hc hz
  · exact intermediate_value_Icc' (S.lt j).le hc hz

end Strands

/-- The strands of a curve with the same heights. -/
def Strands.congr {K L : ClosedCurve} {n : ℕ} (S : K.Strands n) (h : ∀ s, L.height s = K.height s) : L.Strands n where
  t := S.t
  pos := S.pos
  even := S.even
  lt := S.lt
  per := S.per
  up := by rw [show L.height = K.height from funext h]; exact S.up
  down := by rw [show L.height = K.height from funext h]; exact S.down
  inj := by rw [show L.height = K.height from funext h]; exact S.inj

/-- A piece of a curve with strictly increasing height, as a function of the height. -/
lemma exists_path_up {h : ℝ → ℝ} {x : ℝ → ℝ × ℝ} (hh : Continuous h) (hx : Continuous x) {p q : ℝ} (hpq : p ≤ q)
    (hm : StrictMonoOn h (Icc p q)) : ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ ∀ s ∈ Icc p q, γ (h s) = x s := by
  let c : ℝ → ℝ := fun s => max p (min q s)
  have hc : Continuous c := by fun_prop
  have hcm : ∀ s, c s ∈ Icc p q := fun s => ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩
  let e : Unit → ℝ → ℝ := fun _ s => h (c s) + (s - c s)
  have he : Continuous fun p : Unit × ℝ => e p.1 p.2 :=
    ((hh.comp hc).add (continuous_id.sub hc)).comp continuous_snd
  have hem : ∀ a, StrictMono (e a) := by
    intro _ s s' hs
    have h1 : c s ≤ c s' := max_le_max le_rfl (min_le_min le_rfl hs.le)
    have h2 : c s' - c s ≤ s' - s := by
      simp only [c]
      rcases le_total q s with a1 | a1 <;> rcases le_total q s' with a2 | a2 <;> rcases le_total p s with a3 | a3 <;>
        rcases le_total p s' with a4 | a4 <;> simp [a1, a2, a3, a4, hpq] <;> linarith
    simp only [e]
    rcases h1.eq_or_lt with h3 | h3
    · rw [h3]; linarith
    · have := hm (hcm s) (hcm s') h3
      linarith
  have hes : ∀ a, Function.Surjective (e a) := by
    intro a y
    have h1 : e a (p - |y - h p|) ≤ y := by
      have h2 : c (p - |y - h p|) = p := by
        refine max_eq_left ((min_le_right _ _).trans ?_)
        linarith [abs_nonneg (y - h p)]
      simp only [e, h2]
      linarith [neg_abs_le (y - h p)]
    have h2 : y ≤ e a (q + |y - h q|) := by
      have h2 : c (q + |y - h q|) = q := by
        simp only [c]
        rw [min_eq_left (by linarith [abs_nonneg (y - h q)]), max_eq_right hpq]
      simp only [e, h2]
      linarith [le_abs_self (y - h q)]
    have h3 : Continuous (e a) := (hh.comp hc).add (continuous_id.sub hc)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc
      (by linarith [abs_nonneg (y - h p), abs_nonneg (y - h q)] : p - |y - h p| ≤ q + |y - h q|) h3.continuousOn ⟨h1, h2⟩
    exact ⟨s, hs⟩
  let F := Fam.ofMono e he hem hes
  refine ⟨fun z => x (F.g () z), hx.comp (F.cont_g continuous_const continuous_id), fun s hs => ?_⟩
  have h1 : F.f () s = h s := by
    change h (c s) + (s - c s) = h s
    have : c s = s := by simp only [c]; rw [min_eq_right hs.2, max_eq_right hs.1]
    rw [this]; ring
  change x (F.g () (h s)) = x s
  rw [← h1, F.gf]

/-- A strand as a function of the height. -/
lemma Strands.exists_path {K : ClosedCurve} {n : ℕ} (S : K.Strands n) (j : ℤ) :
    ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ ∀ s ∈ Icc (S.t j) (S.t (j + 1)), γ (K.height s) = K.xy s := by
  rcases Int.even_or_odd j with h | h
  · exact exists_path_up K.continuous_height K.continuous_xy (S.lt j).le (S.up j h)
  · obtain ⟨γ, h1, h2⟩ := exists_path_up K.continuous_height.neg K.continuous_xy (S.lt j).le (S.down j h).neg
    exact ⟨fun z => γ (-z), h1.comp continuous_neg, fun s hs => h2 s hs⟩

end ClosedCurve
end PouringKnots
