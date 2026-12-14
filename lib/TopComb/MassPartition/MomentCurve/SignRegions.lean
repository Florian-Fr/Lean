module

public import TopComb.MassPartition.MomentCurve.Classify

/-!
# Sign regions of `k` polynomials on an interval

For polynomials `P₁, …, P_k` and an interval `(s, t)`, the *sign region* `signRegion P s t β` is
the open set of points of `(s, t)` where `(-1)^{βᵢ} Pᵢ > 0` for every `i`. Along a polynomial
curve these are the orthants of `k` oriented hyperplanes, pulled back to the parameter interval.
`signVec P u` is the sign pattern of the `Pᵢ` at `u`, and `dyadicPt s t k c = s + c (t − s)/2^k`
and `dyadicMid s t k c` are the points and the gap midpoints of the dyadic subdivision of `[s, t]`
into `2^k` pieces.

* `two_pow_le_card_rootsBetween`: if all `2^k` regions are nonempty, the `Pᵢ` have at least
  `2^k − 1` distinct roots in `(s, t)` together;
* `rootsBetween_eq_dyadic`: if they have at most `2^k − 1` roots there and all regions have
  measure `(t − s)/2^k`, the roots are the dyadic points `dyadicPt s t k c`, `0 < c < 2^k`, and
  the sign patterns at the `2^k` gap midpoints are pairwise distinct;
* `measureReal_signRegion_of_dyadic`: conversely, if the roots of the `Pᵢ` in `(s, t)` are dyadic
  points and the sign patterns at the gap midpoints are pairwise distinct, every region has
  measure `(t − s)/2^k`.

This is the analysis of a single interval in the proof of arXiv:1509.02959, Lemma 4.2.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory
open TopComb.Products

namespace TopComb.MassPartition

variable {k : ℕ}

/-! ### Sign bits -/

/-- The side of a real number: `0` if it is positive, `1` otherwise. -/
def signBit (u : ℝ) : ZMod 2 := if 0 < u then 0 else 1

theorem signBit_of_pos {u : ℝ} (hu : 0 < u) : signBit u = 0 := by simp [signBit, hu]

theorem signBit_of_neg {u : ℝ} (hu : u < 0) : signBit u = 1 := by
  simp [signBit, not_lt.mpr hu.le]

theorem zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact this b

theorem walshSign_signBit_mul_pos {u : ℝ} (hu : u ≠ 0) : 0 < walshSign (signBit u) * u := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [signBit_of_neg h, walshSign_one]; linarith
  · rw [signBit_of_pos h, walshSign_zero]; linarith

theorem signBit_eq_of_mul_pos {b : ZMod 2} {u : ℝ} (h : 0 < walshSign b * u) :
    signBit u = b := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · rw [walshSign_zero, one_mul] at h
    exact signBit_of_pos h
  · rw [walshSign_one, neg_one_mul, neg_pos] at h
    exact signBit_of_neg h

theorem mul_pos_iff_signBit {b : ZMod 2} {u : ℝ} (hu : u ≠ 0) :
    0 < walshSign b * u ↔ signBit u = b :=
  ⟨signBit_eq_of_mul_pos, fun h => h ▸ walshSign_signBit_mul_pos hu⟩

theorem signBit_eq_iff_mul_pos {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    signBit u = signBit v ↔ 0 < u * v := by
  rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hv with h' | h'
  · rw [signBit_of_neg h, signBit_of_neg h']; simp [mul_pos_of_neg_of_neg h h']
  · rw [signBit_of_neg h, signBit_of_pos h']
    simp [(mul_neg_of_neg_of_pos h h').le.not_gt]
  · rw [signBit_of_pos h, signBit_of_neg h']
    simp [(mul_neg_of_pos_of_neg h h').le.not_gt]
  · rw [signBit_of_pos h, signBit_of_pos h']; simp [mul_pos h h']

theorem signBit_ne_iff_mul_neg {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    signBit u ≠ signBit v ↔ u * v < 0 := by
  rw [Ne, signBit_eq_iff_mul_pos hu hv, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (mul_ne_zero hu hv), le_of_lt⟩

theorem signBit_neg {u : ℝ} (hu : u ≠ 0) : signBit (-u) = signBit u + 1 := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [signBit_of_neg h, signBit_of_pos (neg_pos.mpr h)]; decide
  · rw [signBit_of_pos h, signBit_of_neg (neg_neg_iff_pos.mpr h)]; simp

theorem signBit_mul {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    signBit (u * v) = signBit u + signBit v := by
  rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hv with h' | h'
  · rw [signBit_of_neg h, signBit_of_neg h', signBit_of_pos (mul_pos_of_neg_of_neg h h')]; decide
  · rw [signBit_of_neg h, signBit_of_pos h', signBit_of_neg (mul_neg_of_neg_of_pos h h')]; simp
  · rw [signBit_of_pos h, signBit_of_neg h', signBit_of_neg (mul_neg_of_pos_of_neg h h')]; simp
  · rw [signBit_of_pos h, signBit_of_pos h', signBit_of_pos (mul_pos h h')]; simp

/-! ### Sign patterns and sign regions -/

/-- The sign pattern of the polynomials `Pᵢ` at `u`. -/
def signVec (P : Fin k → ℝ[X]) (u : ℝ) : Fin k → ZMod 2 := fun i => signBit ((P i).eval u)

/-- The points of `(s, t)` on the side `(-1)^{βᵢ}` of every polynomial `Pᵢ`. -/
def signRegion (P : Fin k → ℝ[X]) (s t : ℝ) (β : Fin k → ZMod 2) : Set ℝ :=
  {u | u ∈ Set.Ioo s t ∧ ∀ i, 0 < walshSign (β i) * (P i).eval u}

variable {P : Fin k → ℝ[X]} {s t : ℝ}

theorem isOpen_signRegion (P : Fin k → ℝ[X]) (s t : ℝ) (β : Fin k → ZMod 2) :
    IsOpen (signRegion P s t β) := by
  have : signRegion P s t β =
      Set.Ioo s t ∩ ⋂ i, {u | 0 < walshSign (β i) * (P i).eval u} := by
    ext u; simp [signRegion]
  rw [this]
  exact isOpen_Ioo.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul (P i).continuous))

theorem measurableSet_signRegion (P : Fin k → ℝ[X]) (s t : ℝ) (β : Fin k → ZMod 2) :
    MeasurableSet (signRegion P s t β) :=
  (isOpen_signRegion P s t β).measurableSet

theorem signRegion_subset (P : Fin k → ℝ[X]) (s t : ℝ) (β : Fin k → ZMod 2) :
    signRegion P s t β ⊆ Set.Ioo s t := fun _ hu => hu.1

theorem volume_signRegion_ne_top (P : Fin k → ℝ[X]) (s t : ℝ) (β : Fin k → ZMod 2) :
    volume (signRegion P s t β) ≠ ⊤ :=
  ((measure_mono (signRegion_subset P s t β)).trans_lt measure_Ioo_lt_top).ne

theorem eval_ne_zero_of_mem_signRegion {β : Fin k → ZMod 2} {u : ℝ}
    (hu : u ∈ signRegion P s t β) (i : Fin k) : (P i).eval u ≠ 0 := fun h => by
  simpa [h] using hu.2 i

theorem signVec_of_mem_signRegion {β : Fin k → ZMod 2} {u : ℝ} (hu : u ∈ signRegion P s t β) :
    signVec P u = β :=
  funext fun i => signBit_eq_of_mul_pos (hu.2 i)

theorem mem_signRegion_iff {β : Fin k → ZMod 2} {u : ℝ} (hu : u ∈ Set.Ioo s t)
    (h0 : ∀ i, (P i).eval u ≠ 0) : u ∈ signRegion P s t β ↔ signVec P u = β := by
  refine ⟨signVec_of_mem_signRegion, fun h => ⟨hu, fun i => ?_⟩⟩
  rw [← h]
  exact walshSign_signBit_mul_pos (h0 i)

theorem disjoint_signRegion (P : Fin k → ℝ[X]) (s t : ℝ) {β γ : Fin k → ZMod 2} (h : β ≠ γ) :
    Disjoint (signRegion P s t β) (signRegion P s t γ) :=
  Set.disjoint_left.mpr fun _ hβ hγ =>
    h ((signVec_of_mem_signRegion hβ).symm.trans (signVec_of_mem_signRegion hγ))

/-- Two points between which no `Pᵢ` vanishes have the same sign pattern. -/
theorem signVec_eq_of_forall_ne {u v : ℝ} (huv : u ≤ v)
    (h : ∀ i, ∀ z ∈ Set.Icc u v, (P i).eval z ≠ 0) : signVec P u = signVec P v :=
  funext fun i => (signBit_eq_iff_mul_pos (h i u ⟨le_rfl, huv⟩) (h i v ⟨huv, le_rfl⟩)).mpr
    (eval_mul_pos_of_forall_ne huv (h i))

/-! ### Roots in an interval -/

/-- The roots of the polynomials `Pᵢ` in `(s, t)`. -/
def rootsBetween (P : Fin k → ℝ[X]) (s t : ℝ) : Finset ℝ :=
  univ.biUnion fun i => (P i).roots.toFinset.filter (· ∈ Set.Ioo s t)

theorem mem_rootsBetween (hP : ∀ i, P i ≠ 0) {z : ℝ} :
    z ∈ rootsBetween P s t ↔ z ∈ Set.Ioo s t ∧ ∃ i, (P i).eval z = 0 := by
  simp only [rootsBetween, mem_biUnion, mem_univ, true_and, mem_filter, Multiset.mem_toFinset,
    mem_roots (hP _), IsRoot.def]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨h2, i, h1⟩, fun ⟨h2, i, h1⟩ => ⟨i, h1, h2⟩⟩

/-- Between points of `(s, t)` with different sign patterns lies a root. -/
theorem exists_mem_rootsBetween_of_signVec_ne (hP : ∀ i, P i ≠ 0) {u v : ℝ}
    (hu : u ∈ Set.Ioo s t) (hv : v ∈ Set.Ioo s t) (huv : u ≤ v)
    (hne : signVec P u ≠ signVec P v) : ∃ z ∈ rootsBetween P s t, u ≤ z ∧ z ≤ v := by
  by_contra hno
  push Not at hno
  refine hne (signVec_eq_of_forall_ne huv fun i z hz h0 => ?_)
  have hzI : z ∈ Set.Ioo s t := ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩
  exact (hno z ((mem_rootsBetween hP).mpr ⟨hzI, i, h0⟩) hz.1).not_ge hz.2

/-- **At least `2^k − 1` roots.** If all `2^k` regions of `(s, t)` are nonempty, the `Pᵢ` have at
least `2^k − 1` distinct roots in `(s, t)` together. -/
theorem two_pow_le_card_rootsBetween (hP : ∀ i, P i ≠ 0)
    (hne : ∀ β, (signRegion P s t β).Nonempty) : 2 ^ k ≤ (rootsBetween P s t).card + 1 := by
  classical
  choose pt hpt using hne
  set Z := rootsBetween P s t
  let f : (Fin k → ZMod 2) → ℕ := fun β => (Z.filter (· < pt β)).card
  have hroot : ∀ β γ, pt β < pt γ → β ≠ γ → f β < f γ := by
    intro β γ hlt hβγ
    have hne : signVec P (pt β) ≠ signVec P (pt γ) := by
      rwa [signVec_of_mem_signRegion (hpt β), signVec_of_mem_signRegion (hpt γ)]
    obtain ⟨z, hzZ, hz1, hz2⟩ :=
      exists_mem_rootsBetween_of_signVec_ne hP (hpt β).1 (hpt γ).1 hlt.le hne
    have hz0 : ∃ i, (P i).eval z = 0 := ((mem_rootsBetween hP).mp hzZ).2
    obtain ⟨i, hi⟩ := hz0
    have hz1' : pt β < z := lt_of_le_of_ne hz1 fun h =>
      eval_ne_zero_of_mem_signRegion (hpt β) i (h ▸ hi)
    have hz2' : z < pt γ := lt_of_le_of_ne hz2 fun h =>
      eval_ne_zero_of_mem_signRegion (hpt γ) i (h ▸ hi)
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hlt⟩
    · have := hsub (Finset.mem_filter.mpr ⟨hzZ, hz2'⟩)
      exact (Finset.mem_filter.mp this).2.not_gt hz1'
  have hinj : Function.Injective f := by
    intro β γ h
    by_contra hβγ
    rcases lt_trichotomy (pt β) (pt γ) with hlt | heq | hgt
    · exact (hroot β γ hlt hβγ).ne h
    · exact hβγ ((signVec_of_mem_signRegion (hpt β)).symm.trans
        (heq ▸ signVec_of_mem_signRegion (hpt γ)))
    · exact (hroot γ β hgt (Ne.symm hβγ)).ne h.symm
  have hmaps : ∀ β ∈ (univ : Finset (Fin k → ZMod 2)), f β ∈ range (Z.card + 1) := fun β _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  have := Finset.card_le_card_of_injOn f hmaps hinj.injOn
  simpa [ZMod.card] using this

/-! ### Dyadic subdivisions -/

/-- The point `s + c (t − s)/2^k` of the dyadic subdivision of `[s, t]`. -/
def dyadicPt (s t : ℝ) (k c : ℕ) : ℝ := s + c * (t - s) / 2 ^ k

/-- The midpoint `s + (2c + 1)(t − s)/2^{k+1}` of the gap `c` of the dyadic subdivision. -/
def dyadicMid (s t : ℝ) (k c : ℕ) : ℝ := s + (2 * c + 1) * (t - s) / 2 ^ (k + 1)

theorem dyadicPt_lt_dyadicPt_iff (hst : s < t) {c c' : ℕ} :
    dyadicPt s t k c < dyadicPt s t k c' ↔ c < c' := by
  have hL : 0 < (t - s) / 2 ^ k := by have := sub_pos.mpr hst; positivity
  simp only [dyadicPt, mul_div_assoc, add_lt_add_iff_left]
  rw [mul_lt_mul_iff_left₀ hL]
  exact Nat.cast_lt

theorem dyadicPt_injective (hst : s < t) : Function.Injective (dyadicPt s t k) := by
  intro c c' h
  rcases lt_trichotomy c c' with h' | h' | h'
  · exact absurd h ((dyadicPt_lt_dyadicPt_iff hst).mpr h').ne
  · exact h'
  · exact absurd h ((dyadicPt_lt_dyadicPt_iff hst).mpr h').ne'

theorem dyadicPt_zero (s t : ℝ) (k : ℕ) : dyadicPt s t k 0 = s := by simp [dyadicPt]

theorem dyadicPt_two_pow (s t : ℝ) (k : ℕ) : dyadicPt s t k (2 ^ k) = t := by
  simp only [dyadicPt, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem dyadicPt_le_dyadicPt_iff (hst : s < t) {c c' : ℕ} :
    dyadicPt s t k c ≤ dyadicPt s t k c' ↔ c ≤ c' := by
  rw [← not_lt, ← not_lt, dyadicPt_lt_dyadicPt_iff hst]

theorem self_le_dyadicPt (hst : s < t) (c : ℕ) : s ≤ dyadicPt s t k c := by
  simpa [dyadicPt_zero] using (dyadicPt_le_dyadicPt_iff (k := k) hst (c := 0) (c' := c)).mpr
    (Nat.zero_le c)

theorem dyadicPt_le_right (hst : s < t) {c : ℕ} (hc : c ≤ 2 ^ k) : dyadicPt s t k c ≤ t := by
  simpa [dyadicPt_two_pow] using (dyadicPt_le_dyadicPt_iff (k := k) hst).mpr hc

theorem dyadicPt_succ_sub (s t : ℝ) (k c : ℕ) :
    dyadicPt s t k (c + 1) - dyadicPt s t k c = (t - s) / 2 ^ k := by
  simp only [dyadicPt]; push_cast; ring

theorem dyadicPt_lt_dyadicMid (hst : s < t) {c c' : ℕ} :
    dyadicPt s t k c < dyadicMid s t k c' ↔ c ≤ c' := by
  have hL : 0 < (t - s) / 2 ^ (k + 1) := by have := sub_pos.mpr hst; positivity
  have h2 : dyadicPt s t k c = s + (2 * c) * ((t - s) / 2 ^ (k + 1)) := by
    simp only [dyadicPt, pow_succ]; field_simp
  rw [h2, dyadicMid, mul_div_assoc, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hL]
  constructor
  · intro h
    have : (2 * c : ℝ) < 2 * c' + 1 := h
    have : 2 * c < 2 * c' + 1 := by exact_mod_cast this
    omega
  · intro h
    have : 2 * c < 2 * c' + 1 := by omega
    exact_mod_cast this

theorem dyadicMid_lt_dyadicPt (hst : s < t) {c c' : ℕ} :
    dyadicMid s t k c < dyadicPt s t k c' ↔ c < c' := by
  have hL : 0 < (t - s) / 2 ^ (k + 1) := by have := sub_pos.mpr hst; positivity
  have h2 : dyadicPt s t k c' = s + (2 * c') * ((t - s) / 2 ^ (k + 1)) := by
    simp only [dyadicPt, pow_succ]; field_simp
  rw [h2, dyadicMid, mul_div_assoc, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hL]
  constructor
  · intro h
    have : 2 * c + 1 < 2 * c' := by exact_mod_cast h
    omega
  · intro h
    have : 2 * c + 1 < 2 * c' := by omega
    exact_mod_cast this

theorem dyadicMid_ne_dyadicPt (hst : s < t) (c c' : ℕ) : dyadicMid s t k c ≠ dyadicPt s t k c' := by
  intro h
  rcases le_or_gt c' c with h' | h'
  · exact ((dyadicPt_lt_dyadicMid hst).mpr h').ne' h
  · exact ((dyadicMid_lt_dyadicPt hst).mpr h').ne h

theorem dyadicPt_mem_Ioo (hst : s < t) {c : ℕ} (h0 : 0 < c) (hc : c < 2 ^ k) :
    dyadicPt s t k c ∈ Set.Ioo s t := by
  constructor
  · simpa [dyadicPt_zero] using (dyadicPt_lt_dyadicPt_iff (k := k) hst).mpr h0
  · simpa [dyadicPt_two_pow] using (dyadicPt_lt_dyadicPt_iff (k := k) hst).mpr hc

theorem dyadicMid_mem_Ioo (hst : s < t) {c : ℕ} (hc : c < 2 ^ k) :
    dyadicMid s t k c ∈ Set.Ioo s t := by
  constructor
  · simpa [dyadicPt_zero] using (dyadicPt_lt_dyadicMid (k := k) hst).mpr (Nat.zero_le c)
  · simpa [dyadicPt_two_pow] using (dyadicMid_lt_dyadicPt (k := k) hst).mpr hc

/-- The interior points `s + c (t − s)/2^k`, `0 < c < 2^k`, of the dyadic subdivision. -/
def dyadicSet (s t : ℝ) (k : ℕ) : Finset ℝ := (Finset.Ioo 0 (2 ^ k)).image (dyadicPt s t k)

theorem mem_dyadicSet {z : ℝ} :
    z ∈ dyadicSet s t k ↔ ∃ c, 0 < c ∧ c < 2 ^ k ∧ dyadicPt s t k c = z := by
  simp [dyadicSet, and_assoc]

theorem card_dyadicSet (hst : s < t) : (dyadicSet s t k).card = 2 ^ k - 1 := by
  rw [dyadicSet, Finset.card_image_of_injective _ (dyadicPt_injective hst), Nat.card_Ioo]
  omega

/-- On the gap `c` of the dyadic subdivision, polynomials without roots in `(s, t)` other than
dyadic points have the sign pattern of the midpoint. -/
theorem signVec_eq_signVec_dyadicMid (hst : s < t)
    (hroots : ∀ i, ∀ z ∈ Set.Ioo s t, (P i).eval z = 0 → z ∈ dyadicSet s t k) {c : ℕ}
    (hc : c < 2 ^ k) {u : ℝ} (hu : u ∈ Set.Ioo (dyadicPt s t k c) (dyadicPt s t k (c + 1))) :
    signVec P u = signVec P (dyadicMid s t k c) := by
  have hm1 : dyadicPt s t k c < dyadicMid s t k c := (dyadicPt_lt_dyadicMid hst).mpr le_rfl
  have hm2 : dyadicMid s t k c < dyadicPt s t k (c + 1) :=
    (dyadicMid_lt_dyadicPt hst).mpr (Nat.lt_succ_self c)
  have hlo : s ≤ dyadicPt s t k c := self_le_dyadicPt hst c
  have hhi : dyadicPt s t k (c + 1) ≤ t := dyadicPt_le_right hst (by omega)
  have key : ∀ v w, dyadicPt s t k c < v → v ≤ w → w < dyadicPt s t k (c + 1) →
      signVec P v = signVec P w := by
    intro v w hv hvw hw
    refine signVec_eq_of_forall_ne hvw fun i z hz h0 => ?_
    have hzI : z ∈ Set.Ioo s t := ⟨hlo.trans_lt (hv.trans_le hz.1), (hz.2.trans_lt hw).trans_le hhi⟩
    obtain ⟨c', -, -, rfl⟩ := mem_dyadicSet.mp (hroots i z hzI h0)
    have h1 := (dyadicPt_lt_dyadicPt_iff hst).mp (hv.trans_le hz.1)
    have h2 := (dyadicPt_lt_dyadicPt_iff hst).mp (hz.2.trans_lt hw)
    omega
  rcases le_total u (dyadicMid s t k c) with h | h
  · exact key _ _ hu.1 h hm2
  · exact (key _ _ hm1 h hu.2).symm

/-- **Gray codes equipart.** If the roots of the `Pᵢ` in `(s, t)` are dyadic points and the sign
patterns at the `2^k` gap midpoints are pairwise distinct, every region of `(s, t)` has measure
`(t − s)/2^k`. -/
theorem measureReal_signRegion_of_dyadic (hst : s < t)
    (hroots : ∀ i, ∀ z ∈ Set.Ioo s t, (P i).eval z = 0 → z ∈ dyadicSet s t k)
    (hinj : Function.Injective fun c : Fin (2 ^ k) => signVec P (dyadicMid s t k c))
    (β : Fin k → ZMod 2) : volume.real (signRegion P s t β) = (t - s) / 2 ^ k := by
  classical
  have hbij : Function.Bijective fun c : Fin (2 ^ k) => signVec P (dyadicMid s t k c) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [ZMod.card]⟩
  have hmid0 : ∀ c : ℕ, c < 2 ^ k → ∀ i, (P i).eval (dyadicMid s t k c) ≠ 0 := by
    intro c hc i h0
    obtain ⟨c', -, -, h⟩ := mem_dyadicSet.mp (hroots i _ (dyadicMid_mem_Ioo hst hc) h0)
    exact dyadicMid_ne_dyadicPt hst c c' h.symm
  have hlow : ∀ γ, (t - s) / 2 ^ k ≤ volume.real (signRegion P s t γ) := by
    intro γ
    obtain ⟨c, hc⟩ := hbij.2 γ
    have hsub : Set.Ioo (dyadicPt s t k c) (dyadicPt s t k (c + 1)) ⊆ signRegion P s t γ := by
      intro u hu
      have hcl : (c : ℕ) < 2 ^ k := c.isLt
      have hlo : s ≤ dyadicPt s t k c := self_le_dyadicPt hst c
      have hhi : dyadicPt s t k (c + 1) ≤ t := dyadicPt_le_right hst (by omega)
      have huI : u ∈ Set.Ioo s t := ⟨hlo.trans_lt hu.1, hu.2.trans_le hhi⟩
      have hsv := signVec_eq_signVec_dyadicMid hst hroots hcl hu
      refine (mem_signRegion_iff huI fun i h0 => ?_).mpr (hsv.trans hc)
      have := congrFun hsv i
      simp only [signVec, h0] at this
      have hm := hmid0 c hcl i
      have hpos := walshSign_signBit_mul_pos hm
      rw [← this] at hpos
      have hz := hroots i u huI h0
      obtain ⟨c', -, -, rfl⟩ := mem_dyadicSet.mp hz
      have h1 := (dyadicPt_lt_dyadicPt_iff hst).mp hu.1
      have h2 := (dyadicPt_lt_dyadicPt_iff hst).mp hu.2
      omega
    calc (t - s) / 2 ^ k = volume.real (Set.Ioo (dyadicPt s t k c) (dyadicPt s t k (c + 1))) := by
          rw [Real.volume_real_Ioo_of_le ((dyadicPt_lt_dyadicPt_iff hst).mpr
            (Nat.lt_succ_self _)).le, dyadicPt_succ_sub]
      _ ≤ _ := measureReal_mono hsub (volume_signRegion_ne_top P s t γ)
  have hsum : ∑ γ, volume.real (signRegion P s t γ) ≤ t - s := by
    rw [← measureReal_iUnion_fintype (fun β γ h => disjoint_signRegion P s t h)
      (measurableSet_signRegion P s t) fun γ => volume_signRegion_ne_top P s t γ,
      ← Real.volume_real_Ioo_of_le hst.le]
    exact measureReal_mono (Set.iUnion_subset fun γ => signRegion_subset P s t γ)
      measure_Ioo_lt_top.ne
  have hcard : (univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by simp [ZMod.card]
  by_contra hne
  have hlt : (t - s) / 2 ^ k < volume.real (signRegion P s t β) :=
    lt_of_le_of_ne (hlow β) (Ne.symm hne)
  have : ∑ γ, (t - s) / 2 ^ k < ∑ γ, volume.real (signRegion P s t γ) :=
    Finset.sum_lt_sum (fun γ _ => hlow γ) ⟨β, mem_univ _, hlt⟩
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at this
  have h2 : ((2 ^ k : ℕ) : ℝ) * ((t - s) / 2 ^ k) = t - s := by
    push_cast; field_simp
  linarith

/-- The number of dyadic points below the midpoint of the gap `c`. -/
theorem card_filter_dyadicSet_lt_dyadicMid (hst : s < t) {c : ℕ} (hc : c < 2 ^ k) :
    ((dyadicSet s t k).filter (· < dyadicMid s t k c)).card = c := by
  classical
  rw [dyadicSet, Finset.filter_image, Finset.card_image_of_injective _ (dyadicPt_injective hst)]
  have : (Finset.Ioo 0 (2 ^ k)).filter (fun c' => dyadicPt s t k c' < dyadicMid s t k c) =
      Finset.Ioc 0 c := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc, dyadicPt_lt_dyadicMid hst]
    omega
  rw [this, Nat.card_Ioc, Nat.sub_zero]

/-- **An equiparted interval.** If every region of `(s, t)` has measure `(t − s)/2^k` and the
`Pᵢ` have at most `2^k − 1` roots there together, these roots are the dyadic points
`s + c (t − s)/2^k`, `0 < c < 2^k`, and the sign patterns at the midpoints of the `2^k` gaps are
pairwise distinct. -/
theorem rootsBetween_eq_dyadic (hP : ∀ i, P i ≠ 0) (hst : s < t)
    (hcard : (rootsBetween P s t).card ≤ 2 ^ k - 1)
    (hreg : ∀ β, volume.real (signRegion P s t β) = (t - s) / 2 ^ k) :
    rootsBetween P s t = dyadicSet s t k ∧
      Function.Injective fun c : Fin (2 ^ k) => signVec P (dyadicMid s t k c) := by
  classical
  set Z := rootsBetween P s t with hZdef
  set N := Z.card with hNdef
  have hL : 0 < (t - s) / 2 ^ k := by have := sub_pos.mpr hst; positivity
  have hne : ∀ β, (signRegion P s t β).Nonempty := fun β => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hreg β
    rw [h, measureReal_empty] at this
    linarith
  choose pt hpt using hne
  let F : ℝ → ℕ := fun u => (Z.filter (· < u)).card
  have hF_le : ∀ u, F u ≤ N := fun u => card_filter_le _ _
  have hZI : ∀ z ∈ Z, z ∈ Set.Ioo s t := fun z hz => ((mem_rootsBetween hP).mp hz).1
  have hF_lt : ∀ {u v}, u < v → u ∈ Z → F u < F v := by
    intro u v huv hu
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans huv⟩
    · have := hsub (Finset.mem_filter.mpr ⟨hu, huv⟩)
      exact (Finset.mem_filter.mp this).2.false
  have hF_mono : ∀ {u v}, u ≤ v → F u ≤ F v := fun huv =>
    Finset.card_le_card fun w hw => by
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans_le huv⟩
  have hsame : ∀ u v, u ∈ Set.Ioo s t → v ∈ Set.Ioo s t → u ∉ Z → v ∉ Z → F u = F v →
      signVec P u = signVec P v := by
    intro u v hu hv huZ hvZ hF
    wlog huv : u ≤ v generalizing u v
    · exact (this v u hv hu hvZ huZ hF.symm (le_of_not_ge huv)).symm
    by_contra hne
    obtain ⟨z, hzZ, hz1, hz2⟩ := exists_mem_rootsBetween_of_signVec_ne hP hu hv huv hne
    have hz1' : u < z := lt_of_le_of_ne hz1 fun h => huZ (h ▸ hzZ)
    have hz2' : z < v := lt_of_le_of_ne hz2 fun h => hvZ (h.symm ▸ hzZ)
    have := hF_mono hz1'.le
    have := hF_lt hz2' hzZ
    omega
  have hnotZ : ∀ β u, u ∈ signRegion P s t β → u ∉ Z := fun β u hu hZ => by
    obtain ⟨-, i, hi⟩ := (mem_rootsBetween hP).mp hZ
    exact eval_ne_zero_of_mem_signRegion hu i hi
  let g : (Fin k → ZMod 2) → ℕ := fun β => F (pt β)
  have hginj : Function.Injective g := fun β γ h =>
    (signVec_of_mem_signRegion (hpt β)).symm.trans ((hsame _ _ (hpt β).1 (hpt γ).1
      (hnotZ _ _ (hpt β)) (hnotZ _ _ (hpt γ)) h).trans (signVec_of_mem_signRegion (hpt γ)))
  have hmaps : ∀ β ∈ (univ : Finset (Fin k → ZMod 2)), g β ∈ range (N + 1) := fun β _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hF_le _))
  have hcu : (univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by simp [ZMod.card]
  have hcardle := Finset.card_le_card_of_injOn g hmaps hginj.injOn
  rw [hcu, Finset.card_range] at hcardle
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hN : N = 2 ^ k - 1 := by omega
  have hgsurj : ∀ c ≤ N, ∃ β, g β = c := by
    intro c hc
    obtain ⟨β, -, hβ⟩ := Finset.surj_on_of_inj_on_of_card_le (s := univ) (t := range (N + 1))
      (fun β _ => g β) hmaps (fun β γ _ _ h => hginj h) (by rw [hcu, Finset.card_range]; omega)
      c (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))
    exact ⟨β, hβ.symm⟩
  have hreg_iff : ∀ β u, u ∈ Set.Ioo s t → u ∉ Z → (u ∈ signRegion P s t β ↔ F u = g β) := by
    intro β u hu huZ
    have h0 : ∀ i, (P i).eval u ≠ 0 := fun i h => huZ ((mem_rootsBetween hP).mpr ⟨hu, i, h⟩)
    rw [mem_signRegion_iff hu h0]
    constructor
    · intro h
      obtain ⟨γ, hγ⟩ := hgsurj (F u) (hF_le u)
      have := hsame u (pt γ) hu (hpt γ).1 huZ (hnotZ _ _ (hpt γ)) hγ.symm
      rw [h, signVec_of_mem_signRegion (hpt γ)] at this
      rw [this]
      exact hγ.symm
    · intro h
      rw [hsame u (pt β) hu (hpt β).1 huZ (hnotZ _ _ (hpt β)) h,
        signVec_of_mem_signRegion (hpt β)]
  -- every root `z` is the dyadic point `F z + 1`
  have hZnull : volume ((Z : Set ℝ)) = 0 := (Finset.finite_toSet Z).measure_zero _
  have hpos_z : ∀ z ∈ Z, z = dyadicPt s t k (F z + 1) := by
    intro z hz
    have hzI := hZI z hz
    set B := univ.filter fun β : Fin k → ZMod 2 => g β ≤ F z
    have hFz : F z + 1 ≤ N := by
      have : (Z.filter (· < z)) ⊂ Z := Finset.filter_ssubset.mpr ⟨z, hz, lt_irrefl z⟩
      exact Finset.card_lt_card this
    have hB : B.card = F z + 1 := by
      rw [← Finset.card_range (F z + 1)]
      refine Finset.card_bij (fun β _ => g β) (fun β hβ => ?_) (fun β _ γ _ h => hginj h)
        fun c hc => ?_
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hβ).2)
      · have hc' := Finset.mem_range.mp hc
        obtain ⟨β, hβ⟩ := hgsurj c (by omega)
        exact ⟨β, Finset.mem_filter.mpr ⟨mem_univ _, by omega⟩, hβ⟩
    have hsub1 : (⋃ β ∈ B, signRegion P s t β) ⊆ Set.Ioo s z := by
      intro u hu
      simp only [Set.mem_iUnion] at hu
      obtain ⟨β, hβB, hu⟩ := hu
      have hgβ := (Finset.mem_filter.mp hβB).2
      have hFu := (hreg_iff β u hu.1 (hnotZ _ _ hu)).mp hu
      refine ⟨hu.1.1, ?_⟩
      by_contra hzu
      push Not at hzu
      have hzu' : z < u := lt_of_le_of_ne hzu fun h => hnotZ _ _ hu (h ▸ hz)
      have := hF_lt hzu' hz
      omega
    have hsub2 : Set.Ioo s z ⊆ (⋃ β ∈ B, signRegion P s t β) ∪ (Z : Set ℝ) := by
      intro u hu
      by_cases huZ : u ∈ Z
      · exact Or.inr huZ
      left
      have huI : u ∈ Set.Ioo s t := ⟨hu.1, hu.2.trans hzI.2⟩
      obtain ⟨β, hβ⟩ := hgsurj (F u) (hF_le u)
      simp only [Set.mem_iUnion]
      refine ⟨β, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, (hreg_iff β u huI huZ).mpr hβ.symm⟩
      rw [hβ]
      exact hF_mono hu.2.le
    have hdisj : (B : Set (Fin k → ZMod 2)).PairwiseDisjoint (signRegion P s t) :=
      fun β _ γ _ h => disjoint_signRegion P s t h
    have hU : volume.real (⋃ β ∈ B, signRegion P s t β) = (F z + 1) * ((t - s) / 2 ^ k) := by
      rw [measureReal_biUnion_finset hdisj (fun β _ => measurableSet_signRegion P s t β)
        (fun β _ => volume_signRegion_ne_top P s t β)]
      simp only [hreg, Finset.sum_const, hB, nsmul_eq_mul]
      push_cast
      ring
    have hUfin : volume (⋃ β ∈ B, signRegion P s t β) ≠ ⊤ :=
      ((measure_mono hsub1).trans_lt measure_Ioo_lt_top).ne
    have hle1 : volume.real (⋃ β ∈ B, signRegion P s t β) ≤ z - s := by
      rw [← Real.volume_real_Ioo_of_le hzI.1.le]
      exact measureReal_mono hsub1 measure_Ioo_lt_top.ne
    have hle2 : z - s ≤ volume.real (⋃ β ∈ B, signRegion P s t β) := by
      rw [← Real.volume_real_Ioo_of_le hzI.1.le]
      calc volume.real (Set.Ioo s z)
          ≤ volume.real ((⋃ β ∈ B, signRegion P s t β) ∪ (Z : Set ℝ)) :=
            measureReal_mono hsub2 (measure_union_ne_top hUfin
              (hZnull.trans_lt ENNReal.zero_lt_top).ne)
        _ ≤ volume.real (⋃ β ∈ B, signRegion P s t β) + volume.real (Z : Set ℝ) :=
            measureReal_union_le _ _
        _ = _ := by rw [measureReal_def (s := (Z : Set ℝ)), hZnull, ENNReal.toReal_zero, add_zero]
    have := le_antisymm hle1 hle2
    rw [hU] at this
    simp only [dyadicPt]
    push_cast
    linarith [show (F z + 1 : ℝ) * ((t - s) / 2 ^ k) = (F z + 1) * (t - s) / 2 ^ k by ring]
  have hZsub : Z ⊆ dyadicSet s t k := by
    intro z hz
    have hFz : F z + 1 ≤ N := by
      have : (Z.filter (· < z)) ⊂ Z := Finset.filter_ssubset.mpr ⟨z, hz, lt_irrefl z⟩
      exact Finset.card_lt_card this
    exact mem_dyadicSet.mpr ⟨F z + 1, Nat.succ_pos _, by omega, (hpos_z z hz).symm⟩
  have hZeq : Z = dyadicSet s t k :=
    Finset.eq_of_subset_of_card_le hZsub (by rw [card_dyadicSet hst]; omega)
  refine ⟨hZeq, fun c c' h => ?_⟩
  have hmid : ∀ c : Fin (2 ^ k), ∃ β, signVec P (dyadicMid s t k c) = β ∧ g β = c := by
    intro c
    have hcI := dyadicMid_mem_Ioo (k := k) hst c.isLt
    have hcZ : dyadicMid s t k c ∉ Z := by
      rw [hZeq, mem_dyadicSet]
      rintro ⟨c', -, -, h⟩
      exact dyadicMid_ne_dyadicPt hst _ _ h.symm
    have hFc : F (dyadicMid s t k c) = c := by
      simp only [F, hZeq]
      exact card_filter_dyadicSet_lt_dyadicMid hst c.isLt
    obtain ⟨β, hβ⟩ := hgsurj c (by have := c.isLt; omega)
    refine ⟨β, signVec_of_mem_signRegion ((hreg_iff β _ hcI hcZ).mpr (hFc.trans hβ.symm)), hβ⟩
  obtain ⟨β, hβ, hgβ⟩ := hmid c
  obtain ⟨β', hβ', hgβ'⟩ := hmid c'
  simp only at h
  rw [hβ, hβ'] at h
  subst h
  exact Fin.ext (hgβ.symm.trans hgβ')

end TopComb.MassPartition
