module

public import TopComb.MassPartition.MomentCurve.Measures

/-!
# The zeros of the interval reference map

For two nonzero polynomials `P`, `Q` and an interval `I = (a, b)`, suppose the four regions of
`I` (`refRegion`) have measure `|I|/4`. Then every region is nonempty, and between points of two
regions lies a root of `P Q`; so `I` contains at least three roots of `P Q`
(`three_le_card_rootsIn`). If it contains exactly three, the roots are the quarter points of `I`,
one of the polynomials vanishes at the midpoint and the other at the two outer quarter points
(`interval_structure`, the two `2`-bit Gray codes of arXiv:1509.02959, Section 4.3.1); conversely
these configurations are equipartitions of `I` (`measureReal_refRegion_of_structure`).

Globally, `P` and `Q` have degree at most `c` and `3m ≥ 2c` roots are needed, so all roots are
simple, lie in the intervals, and are distributed as above (`zero_structure`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory Filter Topology
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {m : ℕ}

/-! ### Signs of polynomials on intervals without roots -/

/-- A polynomial without roots on `[s, t]` has the same sign at `s` and `t`. -/
theorem eval_mul_pos_of_forall_ne {P : ℝ[X]} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ z ∈ Set.Icc s t, P.eval z ≠ 0) : 0 < P.eval s * P.eval t := by
  have hc : ContinuousOn (fun w => P.eval w) (Set.Icc s t) := P.continuous.continuousOn
  by_contra hneg
  push Not at hneg
  rcases le_total (P.eval s) 0 with hs | hs
  · have ht : 0 ≤ P.eval t := by
      by_contra ht
      push Not at ht
      rcases lt_or_eq_of_le hs with hs | hs
      · nlinarith [h t ⟨hst, le_rfl⟩]
      · exact h s ⟨le_rfl, hst⟩ hs
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hst hc ⟨hs, ht⟩
    exact h z hz hz0
  · have ht : P.eval t ≤ 0 := by
      by_contra ht
      push Not at ht
      rcases lt_or_eq_of_le hs with hs | hs
      · nlinarith [h t ⟨hst, le_rfl⟩]
      · exact h s ⟨le_rfl, hst⟩ hs.symm
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hst hc ⟨ht, hs⟩
    exact h z hz hz0

theorem pos_iff_of_mul_pos {u v : ℝ} (h : 0 < u * v) : 0 < u ↔ 0 < v := by
  constructor <;> intro h' <;> nlinarith [mul_pos_iff.mp h]

/-- Points of a region have the sign pattern of the region. -/
theorem signPattern_eq_of_mem_refRegion {a b : Fin m → ℝ} {P Q : ℝ[X]} {l : Fin m}
    {β : Fin 2 → ZMod 2} {t : ℝ} (ht : t ∈ refRegion a b P Q l β) : signPattern P Q t = β := by
  obtain ⟨-, h0, h1⟩ := ht
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  funext i
  fin_cases i
  · simp only [signPattern, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rcases h01 (β 0) with hb | hb <;> rw [hb] at h0 ⊢
    · simp only [walshSign_zero, one_mul] at h0
      simp [h0]
    · simp only [walshSign_one, neg_one_mul, neg_pos] at h0
      simp [not_lt.mpr h0.le]
  · simp only [signPattern, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases h01 (β 1) with hb | hb <;> rw [hb] at h1 ⊢
    · simp only [walshSign_zero, one_mul] at h1
      simp [h1]
    · simp only [walshSign_one, neg_one_mul, neg_pos] at h1
      simp [not_lt.mpr h1.le]

/-- Two points between which neither polynomial vanishes have the same sign pattern. -/
theorem signPattern_eq_of_forall_ne {P Q : ℝ[X]} {s t : ℝ} (hst : s ≤ t)
    (hP : ∀ z ∈ Set.Icc s t, P.eval z ≠ 0) (hQ : ∀ z ∈ Set.Icc s t, Q.eval z ≠ 0) :
    signPattern P Q s = signPattern P Q t := by
  have h1 := pos_iff_of_mul_pos (eval_mul_pos_of_forall_ne hst hP)
  have h2 := pos_iff_of_mul_pos (eval_mul_pos_of_forall_ne hst hQ)
  simp [signPattern, h1, h2]

/-! ### Roots in an interval -/

/-- The roots of `P` in the interval `(a_l, b_l)`. -/
def rootsIn (a b : Fin m → ℝ) (P : ℝ[X]) (l : Fin m) : Finset ℝ :=
  P.roots.toFinset.filter fun t => t ∈ Set.Ioo (a l) (b l)

theorem mem_rootsIn {a b : Fin m → ℝ} {P : ℝ[X]} (hP : P ≠ 0) {l : Fin m} {t : ℝ} :
    t ∈ rootsIn a b P l ↔ t ∈ Set.Ioo (a l) (b l) ∧ P.eval t = 0 := by
  simp [rootsIn, mem_roots hP, and_comm]

/-- **Three roots per equiparted interval.** If the four regions of `I_l` have positive measure,
`P Q` has at least three roots in `I_l`. -/
theorem three_le_card_rootsIn {a b : Fin m → ℝ} {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {l : Fin m} (hreg : ∀ β, 0 < volume.real (refRegion a b P Q l β)) :
    3 ≤ (rootsIn a b (P * Q) l).card := by
  classical
  have hne : ∀ β, (refRegion a b P Q l β).Nonempty := fun β =>
    Set.nonempty_iff_ne_empty.mpr fun h => by simpa [h] using hreg β
  choose t ht using hne
  set Z := rootsIn a b (P * Q) l
  let f : (Fin 2 → ZMod 2) → ℕ := fun β => (Z.filter (· < t β)).card
  have hlt : ∀ β γ, β ≠ γ → t β < t γ → f β < f γ := by
    intro β γ hβγ hlt
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ γ i := by
      by_contra h
      push Not at h
      exact hβγ (funext h)
    have hroot : ∃ z ∈ Set.Ioo (t β) (t γ), (P * Q).eval z = 0 := by
      have hsign : ∀ R : ℝ[X], 0 < walshSign (β i) * R.eval (t β) →
          0 < walshSign (γ i) * R.eval (t γ) → ∃ z ∈ Set.Ioo (t β) (t γ), R.eval z = 0 := by
        intro R h1 h2
        rw [walshSign_of_ne hi] at h2
        by_contra hno
        push Not at hno
        have := eval_mul_pos_of_forall_ne hlt.le fun z hz hz0 => by
          rcases eq_or_lt_of_le hz.1 with rfl | h1'
          · rw [hz0] at h1; simp at h1
          rcases eq_or_lt_of_le hz.2 with rfl | h2'
          · rw [hz0] at h2; simp at h2
          exact hno z ⟨h1', h2'⟩ hz0
        nlinarith [walshSign_ne_zero (β i), sq_nonneg (walshSign (β i)),
          mul_pos_iff.mp h1, mul_pos_iff.mp h2]
      fin_cases i
      · obtain ⟨z, hz, h0⟩ := hsign P (ht β).2.1 (ht γ).2.1
        exact ⟨z, hz, by rw [eval_mul, h0, zero_mul]⟩
      · obtain ⟨z, hz, h0⟩ := hsign Q (ht β).2.2 (ht γ).2.2
        exact ⟨z, hz, by rw [eval_mul, h0, mul_zero]⟩
    obtain ⟨z, hz, hz0⟩ := hroot
    have hzZ : z ∈ Z := (mem_rootsIn (mul_ne_zero hP hQ)).mpr
      ⟨⟨(ht β).1.1.trans hz.1, hz.2.trans (ht γ).1.2⟩, hz0⟩
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hlt⟩
    · have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hzZ, hz.2⟩))).2
      linarith [hz.1]
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 2 → ZMod 2)) := by
    intro β _ γ _ hfg
    by_contra hβγ
    rcases lt_trichotomy (t β) (t γ) with h | h | h
    · exact (hlt β γ hβγ h).ne hfg
    · have := disjoint_refRegion a b P Q l hβγ
      exact Set.disjoint_left.mp this (ht β) (h ▸ ht γ)
    · exact (hlt γ β (Ne.symm hβγ) h).ne' hfg
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin 2 → ZMod 2))
      (Finset.range (Z.card + 1) : Finset ℕ) := fun β _ =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)))
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Finset.card_range] at this
  omega

/-! ### Intervals with three roots -/

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Four sign patterns along an interval, changing across each of three roots at most in the
coordinate of the polynomial that vanishes there, are pairwise distinct only if the middle root
belongs to one polynomial and the outer roots to the other: the two `2`-bit Gray codes. -/
theorem gray_owner : ∀ (x0 y0 x1 y1 x2 y2 x3 y3 : ZMod 2) (o0 o1 o2 : Bool),
    (o0 = true → y0 = y1) → (o0 = false → x0 = x1) → (o1 = true → y1 = y2) →
    (o1 = false → x1 = x2) → (o2 = true → y2 = y3) → (o2 = false → x2 = x3) →
    ¬(x0 = x1 ∧ y0 = y1) → ¬(x0 = x2 ∧ y0 = y2) → ¬(x0 = x3 ∧ y0 = y3) →
    ¬(x1 = x2 ∧ y1 = y2) → ¬(x1 = x3 ∧ y1 = y3) → ¬(x2 = x3 ∧ y2 = y3) →
    (o1 = true ∧ o0 = false ∧ o2 = false) ∨ (o1 = false ∧ o0 = true ∧ o2 = true) := by
  decide

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Conversely, along a Gray code the four sign patterns are pairwise distinct. -/
theorem gray_distinct : ∀ (x0 y0 x1 y1 x2 y2 x3 y3 : ZMod 2) (o0 o1 o2 : Bool),
    (o0 = true → y0 = y1 ∧ x0 ≠ x1) → (o0 = false → x0 = x1 ∧ y0 ≠ y1) →
    (o1 = true → y1 = y2 ∧ x1 ≠ x2) → (o1 = false → x1 = x2 ∧ y1 ≠ y2) →
    (o2 = true → y2 = y3 ∧ x2 ≠ x3) → (o2 = false → x2 = x3 ∧ y2 ≠ y3) →
    o0 ≠ o1 → o1 ≠ o2 →
    ¬(x0 = x1 ∧ y0 = y1) ∧ ¬(x0 = x2 ∧ y0 = y2) ∧ ¬(x0 = x3 ∧ y0 = y3) ∧
    ¬(x1 = x2 ∧ y1 = y2) ∧ ¬(x1 = x3 ∧ y1 = y3) ∧ ¬(x2 = x3 ∧ y2 = y3) := by
  decide

/-- The left endpoints of the four gaps of `I_l` cut by `r 0 < r 1 < r 2`. -/
def gapLo (a : Fin m → ℝ) (l : Fin m) (r : Fin 3 → ℝ) : Fin 4 → ℝ := ![a l, r 0, r 1, r 2]

/-- The right endpoints of the four gaps. -/
def gapHi (b : Fin m → ℝ) (l : Fin m) (r : Fin 3 → ℝ) : Fin 4 → ℝ := ![r 0, r 1, r 2, b l]

/-- The midpoints of the four gaps. -/
def gapMid (a b : Fin m → ℝ) (l : Fin m) (r : Fin 3 → ℝ) (k : Fin 4) : ℝ :=
  (gapLo a l r k + gapHi b l r k) / 2

/-- `r 0 < r 1 < r 2` are the only roots of `P Q` in `I_l`. -/
structure ThreeRoots (a b : Fin m → ℝ) (P Q : ℝ[X]) (l : Fin m) (r : Fin 3 → ℝ) : Prop where
  lt0 : a l < r 0
  lt1 : r 0 < r 1
  lt2 : r 1 < r 2
  lt3 : r 2 < b l
  roots : ∀ z ∈ Set.Ioo (a l) (b l), (P.eval z = 0 ∨ Q.eval z = 0) →
    z = r 0 ∨ z = r 1 ∨ z = r 2

section ThreeRoots

variable {a b : Fin m → ℝ} {P Q : ℝ[X]} {l : Fin m} {r : Fin 3 → ℝ}

theorem ThreeRoots.lo_lt_hi (h : ThreeRoots a b P Q l r) (k : Fin 4) :
    gapLo a l r k < gapHi b l r k := by
  have := h.lt0; have := h.lt1; have := h.lt2; have := h.lt3
  fin_cases k <;> simpa [gapLo, gapHi]

theorem ThreeRoots.gap_sub (h : ThreeRoots a b P Q l r) (k : Fin 4) :
    Set.Ioo (gapLo a l r k) (gapHi b l r k) ⊆ Set.Ioo (a l) (b l) := by
  have := h.lt0; have := h.lt1; have := h.lt2; have := h.lt3
  intro z hz
  fin_cases k <;> simp only [gapLo, gapHi, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Fin.isValue] at hz <;> exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem ThreeRoots.ne_zero_of_mem_gap (h : ThreeRoots a b P Q l r) {k : Fin 4} {z : ℝ}
    (hz : z ∈ Set.Ioo (gapLo a l r k) (gapHi b l r k)) : P.eval z ≠ 0 ∧ Q.eval z ≠ 0 := by
  have := h.lt0; have := h.lt1; have := h.lt2; have := h.lt3
  have hmem := h.gap_sub k hz
  by_contra hno
  rw [not_and_or, not_not, not_not] at hno
  rcases h.roots z hmem hno with rfl | rfl | rfl <;>
    fin_cases k <;> simp only [gapLo, gapHi, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue, Set.mem_Ioo] at hz <;> linarith [hz.1, hz.2]

theorem ThreeRoots.mid_mem (h : ThreeRoots a b P Q l r) (k : Fin 4) :
    gapMid a b l r k ∈ Set.Ioo (gapLo a l r k) (gapHi b l r k) := by
  have := h.lo_lt_hi k
  constructor <;> simp only [gapMid] <;> linarith

/-- The sign pattern is constant on each gap. -/
theorem ThreeRoots.signPattern_eq (h : ThreeRoots a b P Q l r) {k : Fin 4} {t : ℝ}
    (ht : t ∈ Set.Ioo (gapLo a l r k) (gapHi b l r k)) :
    signPattern P Q t = signPattern P Q (gapMid a b l r k) := by
  have hm := h.mid_mem k
  have hsub : ∀ {u v}, u ∈ Set.Ioo (gapLo a l r k) (gapHi b l r k) →
      v ∈ Set.Ioo (gapLo a l r k) (gapHi b l r k) → u ≤ v →
      signPattern P Q u = signPattern P Q v := fun hu hv huv =>
    signPattern_eq_of_forall_ne huv
      (fun z hz => (h.ne_zero_of_mem_gap ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩).1)
      (fun z hz => (h.ne_zero_of_mem_gap ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩).2)
  rcases le_total t (gapMid a b l r k) with htm | htm
  · exact hsub ht hm htm
  · exact (hsub hm ht htm).symm

/-- Each gap lies in the region of its sign pattern. -/
theorem ThreeRoots.gap_sub_refRegion (h : ThreeRoots a b P Q l r) (k : Fin 4) :
    Set.Ioo (gapLo a l r k) (gapHi b l r k) ⊆
      refRegion a b P Q l (signPattern P Q (gapMid a b l r k)) := by
  intro t ht
  rw [← h.signPattern_eq ht]
  exact mem_refRegion_signPattern (h.gap_sub k ht) (h.ne_zero_of_mem_gap ht).1
    (h.ne_zero_of_mem_gap ht).2

/-- Across the root `r k`, a polynomial that does not vanish there keeps its sign. -/
theorem ThreeRoots.eval_mul_pos_across (h : ThreeRoots a b P Q l r) (k : Fin 3) {R : ℝ[X]}
    (hR : ∀ k' : Fin 4, ∀ z ∈ Set.Ioo (gapLo a l r k') (gapHi b l r k'), R.eval z ≠ 0)
    (hk : R.eval (r k) ≠ 0) :
    0 < R.eval (gapMid a b l r k.castSucc) * R.eval (gapMid a b l r k.succ) := by
  have h1 := h.mid_mem k.castSucc
  have h2 := h.mid_mem k.succ
  have hhi : gapHi b l r k.castSucc = r k := by fin_cases k <;> rfl
  have hlo : gapLo a l r k.succ = r k := by fin_cases k <;> rfl
  rw [hhi] at h1
  rw [hlo] at h2
  refine eval_mul_pos_of_forall_ne (h1.2.trans h2.1).le fun z hz => ?_
  rcases lt_trichotomy z (r k) with hz' | rfl | hz'
  · exact hR k.castSucc z ⟨h1.1.trans_le hz.1, hhi ▸ hz'⟩
  · exact hk
  · exact hR k.succ z ⟨hlo ▸ hz', hz.2.trans_lt h2.2⟩

theorem ThreeRoots.pat_zero_eq (h : ThreeRoots a b P Q l r) (k : Fin 3) (hk : P.eval (r k) ≠ 0) :
    signPattern P Q (gapMid a b l r k.castSucc) 0 = signPattern P Q (gapMid a b l r k.succ) 0 := by
  have := pos_iff_of_mul_pos (h.eval_mul_pos_across k
    (fun k' z hz => (h.ne_zero_of_mem_gap hz).1) hk)
  simp [signPattern, this]

theorem ThreeRoots.pat_one_eq (h : ThreeRoots a b P Q l r) (k : Fin 3) (hk : Q.eval (r k) ≠ 0) :
    signPattern P Q (gapMid a b l r k.castSucc) 1 = signPattern P Q (gapMid a b l r k.succ) 1 := by
  have := pos_iff_of_mul_pos (h.eval_mul_pos_across k
    (fun k' z hz => (h.ne_zero_of_mem_gap hz).2) hk)
  simp [signPattern, this]

/-- Every region of positive measure contains a gap's pattern. -/
theorem ThreeRoots.exists_pat_eq (h : ThreeRoots a b P Q l r) {β : Fin 2 → ZMod 2}
    (hβ : 0 < volume.real (refRegion a b P Q l β)) :
    ∃ k, signPattern P Q (gapMid a b l r k) = β := by
  have := h.lt0; have := h.lt1; have := h.lt2; have := h.lt3
  obtain ⟨t, htR, htr⟩ : ∃ t ∈ refRegion a b P Q l β, t ∉ ({r 0, r 1, r 2} : Set ℝ) := by
    by_contra hno
    push Not at hno
    have hfin : ({r 0, r 1, r 2} : Set ℝ).Finite := by simp
    have h0 : volume.real ({r 0, r 1, r 2} : Set ℝ) = 0 := by
      simp [measureReal_def, hfin.measure_zero]
    have := measureReal_mono (μ := volume) (s₁ := refRegion a b P Q l β)
      (s₂ := ({r 0, r 1, r 2} : Set ℝ)) hno (by rw [hfin.measure_zero volume]; simp)
    linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htr
  have hab := htR.1
  have key : ∃ k, t ∈ Set.Ioo (gapLo a l r k) (gapHi b l r k) := by
    rcases lt_or_gt_of_ne htr.1 with h0 | h0
    · exact ⟨0, hab.1, h0⟩
    rcases lt_or_gt_of_ne htr.2.1 with h1 | h1
    · exact ⟨1, h0, h1⟩
    rcases lt_or_gt_of_ne htr.2.2 with h2 | h2
    · exact ⟨2, h1, h2⟩
    · exact ⟨3, h2, hab.2⟩
  obtain ⟨k, hk⟩ := key
  exact ⟨k, (h.signPattern_eq hk).symm.trans (signPattern_eq_of_mem_refRegion htR)⟩

theorem pattern_ne_iff {p q : Fin 2 → ZMod 2} : p ≠ q ↔ ¬(p 0 = q 0 ∧ p 1 = q 1) := by
  constructor
  · rintro h ⟨h0, h1⟩
    exact h (funext fun i => by fin_cases i <;> assumption)
  · rintro h rfl
    exact h ⟨rfl, rfl⟩

end ThreeRoots

/-- The quarter points `a_l + k |I_l| / 4` of `I_l`. -/
def quarter (a b : Fin m → ℝ) (l : Fin m) (k : ℕ) : ℝ := a l + k * (b l - a l) / 4

/-- **An equiparted interval with three roots** (the `2`-bit Gray codes of arXiv:1509.02959,
Section 4.3.1). If the four regions of `I_l` have measure `|I_l|/4`, `P Q` has exactly three roots
in `I_l` and `P`, `Q` have no common root there, then the roots are the quarter points, and one
polynomial vanishes at the midpoint, the other at the outer quarter points. -/
theorem interval_structure {a b : Fin m → ℝ} {P Q : ℝ[X]} {l : Fin m} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hab : a l < b l) (hreg : ∀ β, volume.real (refRegion a b P Q l β) = (b l - a l) / 4)
    (h3 : (rootsIn a b (P * Q) l).card = 3)
    (hcommon : ∀ z ∈ Set.Ioo (a l) (b l), P.eval z = 0 → Q.eval z ≠ 0) :
    ThreeRoots a b P Q l (fun k => quarter a b l (k + 1)) ∧
      ((P.eval (quarter a b l 2) = 0 ∧ Q.eval (quarter a b l 1) = 0 ∧
          Q.eval (quarter a b l 3) = 0) ∨
        (Q.eval (quarter a b l 2) = 0 ∧ P.eval (quarter a b l 1) = 0 ∧
          P.eval (quarter a b l 3) = 0)) := by
  set Z := rootsIn a b (P * Q) l
  set r : Fin 3 → ℝ := fun k => Z.orderEmbOfFin h3 k
  have hmono : StrictMono r := (Z.orderEmbOfFin h3).strictMono
  have hrZ : ∀ k, r k ∈ Z := fun k => Z.orderEmbOfFin_mem h3 k
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hrI : ∀ k, r k ∈ Set.Ioo (a l) (b l) ∧ (P * Q).eval (r k) = 0 := fun k =>
    (mem_rootsIn hPQ).mp (hrZ k)
  have hT : ThreeRoots a b P Q l r := by
    refine ⟨(hrI 0).1.1, hmono (by decide), hmono (by decide), (hrI 2).1.2, fun z hz hz0 => ?_⟩
    have hzZ : z ∈ Z := (mem_rootsIn hPQ).mpr ⟨hz, by
      rw [eval_mul]; rcases hz0 with h | h <;> simp [h]⟩
    have hzZ' : z ∈ (Z : Set ℝ) := hzZ
    rw [← Finset.range_orderEmbOfFin Z h3] at hzZ'
    obtain ⟨k, hk⟩ := hzZ'
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr (Or.inl hk.symm)
    · exact Or.inr (Or.inr hk.symm)
  have hL : 0 < b l - a l := sub_pos.mpr hab
  set pat : Fin 4 → Fin 2 → ZMod 2 := fun k => signPattern P Q (gapMid a b l r k)
  have hsurj : Function.Surjective pat := fun β =>
    hT.exists_pat_eq (by rw [hreg β]; positivity)
  have hbij : Function.Bijective pat :=
    (Fintype.bijective_iff_surjective_and_card pat).mpr ⟨hsurj, by simp [ZMod.card]⟩
  have hlen : ∀ k, gapHi b l r k - gapLo a l r k ≤ (b l - a l) / 4 := by
    intro k
    rw [← hreg (pat k), ← Real.volume_real_Ioo_of_le (hT.lo_lt_hi k).le]
    exact measureReal_mono (hT.gap_sub_refRegion k)
      ((measure_mono (μ := volume) (s := refRegion a b P Q l (pat k))
        (t := Set.Ioo (a l) (b l)) fun t ht => ht.1).trans_lt measure_Ioo_lt_top).ne
  have h0 := hlen 0; have h1 := hlen 1; have h2 := hlen 2; have h3' := hlen 3
  simp only [gapLo, gapHi, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3'
  have hr0 : r 0 = quarter a b l 1 := by simp only [quarter]; linarith
  have hr1 : r 1 = quarter a b l 2 := by simp only [quarter]; linarith
  have hr2 : r 2 = quarter a b l 3 := by simp only [quarter]; linarith
  have hreq : r = fun k : Fin 3 => quarter a b l (k + 1) := by
    funext k; fin_cases k
    · exact hr0.trans (by norm_num)
    · exact hr1.trans (by norm_num)
    · exact hr2.trans (by norm_num)
  refine ⟨hreq ▸ hT, ?_⟩
  -- the owners of the three roots
  have hown : ∀ k, (P.eval (r k) = 0 → Q.eval (r k) ≠ 0) ∧ (P.eval (r k) ≠ 0 → Q.eval (r k) = 0) :=
    fun k => ⟨hcommon _ (hrI k).1, fun hk => by
      have := (hrI k).2; rw [eval_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hk⟩
  have hdist : ∀ i j, i ≠ j → ¬(pat i 0 = pat j 0 ∧ pat i 1 = pat j 1) := fun i j hij =>
    pattern_ne_iff.mp fun h => hij (hbij.1 h)
  have key := gray_owner (pat 0 0) (pat 0 1) (pat 1 0) (pat 1 1) (pat 2 0) (pat 2 1)
    (pat 3 0) (pat 3 1) (decide (P.eval (r 0) = 0)) (decide (P.eval (r 1) = 0))
    (decide (P.eval (r 2) = 0))
    (fun h => hT.pat_one_eq 0 ((hown 0).1 (of_decide_eq_true h)))
    (fun h => hT.pat_zero_eq 0 (of_decide_eq_false h))
    (fun h => hT.pat_one_eq 1 ((hown 1).1 (of_decide_eq_true h)))
    (fun h => hT.pat_zero_eq 1 (of_decide_eq_false h))
    (fun h => hT.pat_one_eq 2 ((hown 2).1 (of_decide_eq_true h)))
    (fun h => hT.pat_zero_eq 2 (of_decide_eq_false h))
    (hdist 0 1 (by decide)) (hdist 0 2 (by decide)) (hdist 0 3 (by decide))
    (hdist 1 2 (by decide)) (hdist 1 3 (by decide)) (hdist 2 3 (by decide))
  rw [← hr0, ← hr1, ← hr2]
  rcases key with ⟨k1, k0, k2⟩ | ⟨k1, k0, k2⟩
  · exact Or.inl ⟨of_decide_eq_true k1, (hown 0).2 (of_decide_eq_false k0),
      (hown 2).2 (of_decide_eq_false k2)⟩
  · exact Or.inr ⟨(hown 1).2 (of_decide_eq_false k1), of_decide_eq_true k0,
      of_decide_eq_true k2⟩


theorem signPattern_ne_of_mul_neg {u v : ℝ} (h : u * v < 0) :
    (if 0 < u then (0 : ZMod 2) else 1) ≠ (if 0 < v then 0 else 1) := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, not_lt.mpr hv.le]
  · simp [hv, not_lt.mpr hu.le]

/-- **Gray codes equipart.** Conversely, if the roots of `P Q` in `I_l` are the quarter points,
with the midpoint a root of one polynomial and the outer quarter points roots of the other, and
each polynomial changes sign at its roots, the four regions of `I_l` have measure `|I_l|/4`. -/
theorem measureReal_refRegion_of_threeRoots {a b : Fin m → ℝ} {P Q : ℝ[X]} {l : Fin m}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hab : a l < b l)
    (hT : ThreeRoots a b P Q l (fun k => quarter a b l (k + 1)))
    (hown : (P.eval (quarter a b l 2) = 0 ∧ Q.eval (quarter a b l 1) = 0 ∧
          Q.eval (quarter a b l 3) = 0) ∨
        (Q.eval (quarter a b l 2) = 0 ∧ P.eval (quarter a b l 1) = 0 ∧
          P.eval (quarter a b l 3) = 0))
    (hcommon : ∀ z ∈ Set.Ioo (a l) (b l), P.eval z = 0 → Q.eval z ≠ 0)
    (hflipP : ∀ k : Fin 3, P.eval (quarter a b l (k + 1)) = 0 →
      P.eval (gapMid a b l (fun k => quarter a b l (k + 1)) k.castSucc) *
        P.eval (gapMid a b l (fun k => quarter a b l (k + 1)) k.succ) < 0)
    (hflipQ : ∀ k : Fin 3, Q.eval (quarter a b l (k + 1)) = 0 →
      Q.eval (gapMid a b l (fun k => quarter a b l (k + 1)) k.castSucc) *
        Q.eval (gapMid a b l (fun k => quarter a b l (k + 1)) k.succ) < 0) (β : Fin 2 → ZMod 2) :
    volume.real (refRegion a b P Q l β) = (b l - a l) / 4 := by
  set r : Fin 3 → ℝ := fun k => quarter a b l (k + 1)
  set pat : Fin 4 → Fin 2 → ZMod 2 := fun k => signPattern P Q (gapMid a b l r k)
  have hq : ∀ k : Fin 3, quarter a b l (k + 1) ∈ Set.Ioo (a l) (b l) := fun k => by
    fin_cases k <;> refine ⟨?_, ?_⟩ <;> simp [quarter] <;> linarith
  have hx : ∀ k : Fin 3, P.eval (r k) = 0 → pat k.castSucc 0 ≠ pat k.succ 0 := fun k hk => by
    simpa [pat, signPattern] using signPattern_ne_of_mul_neg (hflipP k hk)
  have hy : ∀ k : Fin 3, Q.eval (r k) = 0 → pat k.castSucc 1 ≠ pat k.succ 1 := fun k hk => by
    simpa [pat, signPattern] using signPattern_ne_of_mul_neg (hflipQ k hk)
  have hPk : ∀ k : Fin 3, P.eval (r k) = 0 → pat k.castSucc 1 = pat k.succ 1 ∧
      pat k.castSucc 0 ≠ pat k.succ 0 := fun k hk =>
    ⟨hT.pat_one_eq k (hcommon _ (hq k) hk), hx k hk⟩
  have hQk : ∀ k : Fin 3, Q.eval (r k) = 0 → P.eval (r k) ≠ 0 → pat k.castSucc 0 = pat k.succ 0 ∧
      pat k.castSucc 1 ≠ pat k.succ 1 := fun k hk hk' => ⟨hT.pat_zero_eq k hk', hy k hk⟩
  have hdist : ¬(pat 0 0 = pat 1 0 ∧ pat 0 1 = pat 1 1) ∧ ¬(pat 0 0 = pat 2 0 ∧ pat 0 1 = pat 2 1) ∧
      ¬(pat 0 0 = pat 3 0 ∧ pat 0 1 = pat 3 1) ∧ ¬(pat 1 0 = pat 2 0 ∧ pat 1 1 = pat 2 1) ∧
      ¬(pat 1 0 = pat 3 0 ∧ pat 1 1 = pat 3 1) ∧ ¬(pat 2 0 = pat 3 0 ∧ pat 2 1 = pat 3 1) := by
    have hr0 : r 0 = quarter a b l 1 := by simp [r]
    have hr1 : r 1 = quarter a b l 2 := by simp [r]
    have hr2 : r 2 = quarter a b l 3 := by simp [r]
    have hne : ∀ k : Fin 3, ¬(P.eval (r k) = 0 ∧ Q.eval (r k) = 0) := fun k h =>
      hcommon _ (hq k) h.1 h.2
    rcases hown with ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩
    · rw [← hr0] at h0; rw [← hr1] at h1; rw [← hr2] at h2
      have n0 : P.eval (r 0) ≠ 0 := fun h => hne 0 ⟨h, h0⟩
      have n2 : P.eval (r 2) ≠ 0 := fun h => hne 2 ⟨h, h2⟩
      exact gray_distinct _ _ _ _ _ _ _ _ false true false (fun h => absurd h (by decide))
        (fun _ => hQk 0 h0 n0) (fun _ => hPk 1 h1) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun _ => hQk 2 h2 n2) (by decide) (by decide)
    · rw [← hr0] at h0; rw [← hr1] at h1; rw [← hr2] at h2
      have n1 : P.eval (r 1) ≠ 0 := fun h => hne 1 ⟨h, h1⟩
      exact gray_distinct _ _ _ _ _ _ _ _ true false true (fun _ => hPk 0 h0)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => hQk 1 h1 n1)
        (fun _ => hPk 2 h2) (fun h => absurd h (by decide)) (by decide) (by decide)
  have hinj : Function.Injective pat := by
    intro i j hij
    by_contra hne
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hdist
    fin_cases i <;> fin_cases j <;> simp_all
  have hbij : Function.Bijective pat :=
    (Fintype.bijective_iff_injective_and_card pat).mpr ⟨hinj, by simp [ZMod.card]⟩
  have hlow : ∀ γ, (b l - a l) / 4 ≤ volume.real (refRegion a b P Q l γ) := by
    intro γ
    obtain ⟨k, hk⟩ := hbij.2 γ
    have hlen : gapHi b l r k - gapLo a l r k = (b l - a l) / 4 := by
      fin_cases k <;> simp [gapLo, gapHi, r, quarter] <;> ring
    rw [← hlen, ← Real.volume_real_Ioo_of_le (hT.lo_lt_hi k).le, ← hk]
    exact measureReal_mono (hT.gap_sub_refRegion k)
      ((measure_mono (μ := volume) (s := refRegion a b P Q l (pat k))
        (t := Set.Ioo (a l) (b l)) fun t ht => ht.1).trans_lt measure_Ioo_lt_top).ne
  have hsum := sum_measureReal_refRegion a b hP hQ l hab
  rw [sum_pattern] at hsum
  have := hlow ![0, 0]; have := hlow ![0, 1]; have := hlow ![1, 0]; have := hlow ![1, 1]
  have hβ : ∀ γ : Fin 2 → ZMod 2, γ = ![0, 0] ∨ γ = ![0, 1] ∨ γ = ![1, 0] ∨ γ = ![1, 1] := by
    decide
  rcases hβ β with rfl | rfl | rfl | rfl <;> linarith

/-! ### All intervals -/

/-- **The zeros of the reference map** (Lemmas 4.4–4.5 of arXiv:1509.02959 for two
hyperplanes). Let `P`, `Q` be nonzero of degrees at most `dP`, `dQ` with `dP + dQ ≤ 3m`, and let
every region of the ordered disjoint intervals `I_l` have measure `|I_l|/4`. Then in each interval
the roots of `P Q` are the three quarter points, the midpoint a root of one polynomial and the
outer quarter points roots of the other; `P` and `Q` have no common root, no root outside the
intervals, and exactly `dP`, resp. `dQ`, roots, all simple. -/
theorem zero_structure {a b : Fin m → ℝ} (hab : ∀ l, a l < b l)
    (hord : ∀ l l', l < l' → b l ≤ a l') {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {dP dQ : ℕ}
    (hdP : P.natDegree ≤ dP) (hdQ : Q.natDegree ≤ dQ) (hd : dP + dQ ≤ 3 * m)
    (hreg : ∀ l β, volume.real (refRegion a b P Q l β) = (b l - a l) / 4) :
    (∀ l, ThreeRoots a b P Q l (fun k => quarter a b l (k + 1)) ∧
      ((P.eval (quarter a b l 2) = 0 ∧ Q.eval (quarter a b l 1) = 0 ∧
          Q.eval (quarter a b l 3) = 0) ∨
        (Q.eval (quarter a b l 2) = 0 ∧ P.eval (quarter a b l 1) = 0 ∧
          P.eval (quarter a b l 3) = 0))) ∧
    Disjoint P.roots.toFinset Q.roots.toFinset ∧
    P.roots.toFinset.card = dP ∧ Q.roots.toFinset.card = dQ ∧
    P.roots.card = dP ∧ P.natDegree = dP ∧ Q.roots.card = dQ ∧ Q.natDegree = dQ ∧
    (∀ z, (P * Q).eval z = 0 → ∃ l, z ∈ Set.Ioo (a l) (b l)) := by
  classical
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  set R := (P * Q).roots.toFinset
  have hR : R = P.roots.toFinset ∪ Q.roots.toFinset := by
    simp only [R, roots_mul hPQ, Multiset.toFinset_add]
  have hdisjI : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (rootsIn a b (P * Q)) := by
    intro l _ l' _ hll'
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    have h1 := ((mem_rootsIn hPQ).mp hz).1
    have h2 := ((mem_rootsIn hPQ).mp hz').1
    rcases lt_or_gt_of_ne hll' with h | h
    · linarith [hord l l' h, h1.2, h2.1]
    · linarith [hord l' l h, h1.1, h2.2]
  have hsub : Finset.univ.biUnion (rootsIn a b (P * Q)) ⊆ R := by
    intro z hz
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hl).1
  have hsumle : ∑ l, (rootsIn a b (P * Q) l).card ≤ R.card := by
    rw [← Finset.card_biUnion hdisjI]
    exact Finset.card_le_card hsub
  have h3 : ∀ l, 3 ≤ (rootsIn a b (P * Q) l).card := fun l =>
    three_le_card_rootsIn hP hQ fun β => by
      rw [hreg l β]
      have := sub_pos.mpr (hab l)
      positivity
  have hRle : R.card ≤ P.roots.toFinset.card + Q.roots.toFinset.card := by
    rw [hR]; exact Finset.card_union_le _ _
  have hRP : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hRP' : P.roots.card ≤ P.natDegree := card_roots' P
  have hRQ : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
  have hRQ' : Q.roots.card ≤ Q.natDegree := card_roots' Q
  have hsum3 : ∑ _l : Fin m, 3 ≤ ∑ l, (rootsIn a b (P * Q) l).card :=
    Finset.sum_le_sum fun l _ => h3 l
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum3
  have heq3 : ∀ l, (rootsIn a b (P * Q) l).card = 3 := by
    have hle : ∀ l ∈ (Finset.univ : Finset (Fin m)), 3 ≤ (rootsIn a b (P * Q) l).card :=
      fun l _ => h3 l
    have hs : ∑ _l : Fin m, 3 = ∑ l, (rootsIn a b (P * Q) l).card := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    intro l
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs l (Finset.mem_univ l)).symm
  have hinter := Finset.card_union_add_card_inter P.roots.toFinset Q.roots.toFinset
  rw [← hR] at hinter
  have hdisj : Disjoint P.roots.toFinset Q.roots.toFinset := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  have hbig : Finset.univ.biUnion (rootsIn a b (P * Q)) = R := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_biUnion hdisjI]
    omega
  refine ⟨fun l => interval_structure hP hQ (hab l) (hreg l) (heq3 l) fun z _ hz hz' =>
    Finset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz))
      (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr hz')), hdisj,
    by omega, by omega, by omega, by omega, by omega, by omega, fun z hz => ?_⟩
  have hzR : z ∈ R := Multiset.mem_toFinset.mpr ((mem_roots hPQ).mpr hz)
  rw [← hbig] at hzR
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hzR
  exact ⟨l, ((mem_rootsIn hPQ).mp hl).1⟩

end TopComb.MassPartition
