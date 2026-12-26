module

public import TopComb.MomentAngleRing.SignCover
public import TopComb.PolyhedralProducts.OrthantCone

/-!
# The part near the negative orthant and the polyhedron of the complex

Let `K`, `l` and `a` be as in `TopComb.MomentAngleRing.SignCover`. The set `negPart K l` of the
points such that the indices with `l i (x i) ≥ 0` form a face of `K` or the empty set is an open
contractible subset of `signProduct K l`, and together with the sets `{l i (x i) > 0}` it covers
`signProduct K l`. The points of `negPart K l` with a positive coordinate form a space that is
homotopy equivalent to the polyhedron of `K`.

## Main statements

* `TopComb.MomentAngleRing.contractibleSpace_negPart`.
* `TopComb.MomentAngleRing.linkPartHomotopyEquiv`: the homotopy equivalence with the polyhedron.
-/

@[expose] public section

noncomputable section

open Set Topology PreAbstractSimplicialComplex TopComb.PolyhedralProducts
open scoped NNReal

namespace TopComb.MomentAngleRing

variable {ι : Type} {K : PreAbstractSimplicialComplex ι}

/-! ### Maps to the polyhedron -/

section Poly

variable [Fintype ι]

omit [Fintype ι] in
theorem toNNReal_mem {t : ι → ℝ} (h₁ : ∃ σ ∈ augFaces K, ∀ i ∉ σ, t i ≤ 0)
    (h₂ : ∃ i, 0 < t i) : (fun i => (t i).toNNReal) ∈ orthantCone K ∧
      (fun i => (t i).toNNReal) ≠ 0 := by
  obtain ⟨σ, hσ, h⟩ := h₁
  obtain ⟨i, hi⟩ := h₂
  exact ⟨⟨σ, hσ, fun j hj => Real.toNNReal_of_nonpos (h j hj)⟩,
    fun h' => (Real.toNNReal_pos.mpr hi).ne' (congrFun h' i)⟩

/-- A family of real functions on a space, such that at every point the indices with positive values
form a face of `K`, gives a map to the polyhedron of `K`. -/
def polyMap {T : Type} [TopologicalSpace T] (f : ι → C(T, ℝ))
    (h₁ : ∀ t, ∃ σ ∈ augFaces K, ∀ i ∉ σ, f i t ≤ 0) (h₂ : ∀ t, ∃ i, 0 < f i t) :
    C(T, Nerve.Poly K) :=
  ⟨fun t => rayPoint ⟨fun i => (f i t).toNNReal, toNNReal_mem (h₁ t) (h₂ t)⟩,
    continuous_rayPoint.comp ((continuous_pi fun i =>
      continuous_real_toNNReal.comp (f i).continuous).subtype_mk _)⟩

theorem polyMap_apply {T : Type} [TopologicalSpace T] (f : ι → C(T, ℝ))
    (h₁ : ∀ t, ∃ σ ∈ augFaces K, ∀ i ∉ σ, f i t ≤ 0) (h₂ : ∀ t, ∃ i, 0 < f i t) (t : T) (i : ι) :
    (polyMap f h₁ h₂ t).1.1 i = ((f i t).toNNReal : ℝ) / ∑ j, ((f j t).toNNReal : ℝ) := rfl

omit [Fintype ι] in
theorem poly_nonneg (x : Nerve.Poly K) (i : ι) : 0 ≤ x.1.1 i :=
  (TauCeti.mem_standardGeometricComplex_space_iff.mp x.1.2).1 i

theorem sum_poly (x : Nerve.Poly K) : ∑ i, x.1.1 i = 1 := by
  have := (TauCeti.mem_standardGeometricComplex_space_iff.mp x.1.2).2.1
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this

theorem exists_poly_ge (x : Nerve.Poly K) : ∃ i, (Fintype.card ι : ℝ)⁻¹ ≤ x.1.1 i := by
  by_contra! h
  have hne : Nonempty ι := by
    by_contra h'
    have := not_nonempty_iff.mp h'
    have := sum_poly x
    simp at this
  have h₁ := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι)) fun i _ => h i
  rw [sum_poly, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h₁
  exact lt_irrefl _ h₁

theorem polyMap_eq {T : Type} [TopologicalSpace T] (f : ι → C(T, ℝ))
    (h₁ : ∀ t, ∃ σ ∈ augFaces K, ∀ i ∉ σ, f i t ≤ 0) (h₂ : ∀ t, ∃ i, 0 < f i t) (t : T)
    (x : Nerve.Poly K) (h : ∀ i, f i t = x.1.1 i) : polyMap f h₁ h₂ t = x := by
  refine poly_ext fun i => ?_
  have h' (i : ι) : ((f i t).toNNReal : ℝ) = x.1.1 i := by
    rw [h, Real.coe_toNNReal _ (poly_nonneg x i)]
  rw [polyMap_apply]
  simp only [h', sum_poly, div_one]

end Poly

/-! ### The part near the negative orthant -/

variable {X : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

/-- The points such that `l i (x i) < 0` for all `i` outside a face of `K` or the empty set. -/
def negPart (K : PreAbstractSimplicialComplex ι) (l : ∀ i, X i →L[ℝ] ℝ) : Set (∀ i, X i) :=
  polyhedralProduct K fun i => {x | l i x < 0}

/-- The points of `negPart K l` with a positive coordinate. -/
def linkPart (K : PreAbstractSimplicialComplex ι) (l : ∀ i, X i →L[ℝ] ℝ) : Set (∀ i, X i) :=
  {x | x ∈ negPart K l ∧ ∃ i, 0 < l i (x i)}

variable {l : ∀ i, X i →L[ℝ] ℝ} {a : ∀ i, X i}

theorem negPart_subset : negPart K l ⊆ signProduct K l := by
  rintro x ⟨σ, hσ, h⟩
  exact ⟨σ, hσ, fun i hi => (h i hi).ne⟩

theorem isOpen_negPart [Finite ι] : IsOpen (negPart K l) :=
  isOpen_polyhedralProduct fun i => isOpen_Iio.preimage (l i).continuous

/-- A point of `signProduct K l` without positive coordinates lies in `negPart K l`. -/
theorem mem_negPart_of_nonpos {x : ∀ i, X i} (hx : x ∈ signProduct K l)
    (h : ∀ i, l i (x i) ≤ 0) : x ∈ negPart K l := by
  obtain ⟨σ, hσ, h'⟩ := hx
  exact ⟨σ, hσ, fun i hi => (h i).lt_of_ne (h' i hi)⟩

/-- The point with the coordinates `-a i`. -/
theorem neg_mem_negPart (ha : ∀ i, l i (a i) = 1) : (fun i => -a i) ∈ negPart K l :=
  ⟨∅, empty_mem_augFaces, fun i _ => by simp [ha i]⟩

/-- The set `negPart K l` is contractible. -/
theorem contractibleSpace_negPart (ha : ∀ i, l i (a i) = 1) :
    ContractibleSpace (negPart K l) := by
  have hs : StarConvex ℝ (fun i => -a i) (negPart K l) := by
    rintro x ⟨σ, hσ, h⟩ s t hs ht hst
    refine ⟨σ, hσ, fun i hi => ?_⟩
    change l i (s • -a i + t • x i) < 0
    rw [map_add, map_smul, map_smul, map_neg, ha, smul_eq_mul, smul_eq_mul]
    have h₁ : l i (x i) < 0 := h i hi
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      rw [hst]
      linarith
    · nlinarith [mul_nonneg ht (neg_nonneg.mpr h₁.le)]
  exact hs.contractibleSpace ⟨_, neg_mem_negPart ha⟩

variable [Fintype ι]

/-- The constant that is subtracted from the barycentric coordinates of the points of the
polyhedron. -/
def shiftConst (ι : Type) [Fintype ι] : ℝ := (2 * Fintype.card ι : ℝ)⁻¹

theorem shiftConst_nonneg : 0 ≤ shiftConst ι := by unfold shiftConst; positivity

theorem exists_poly_sub_pos (x : Nerve.Poly K) : ∃ i, 0 < x.1.1 i - shiftConst ι := by
  obtain ⟨i, hi⟩ := exists_poly_ge x
  refine ⟨i, sub_pos.mpr (lt_of_lt_of_le ?_ hi)⟩
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [shiftConst, mul_inv]
  have := inv_pos.mpr this
  linarith

omit [Fintype ι] in
theorem exists_poly_support (x : Nerve.Poly K) : ∃ σ ∈ augFaces K, ∀ i ∉ σ, x.1.1 i = 0 :=
  ⟨x.1.1.support, .inr x.2, fun _ hi => Finsupp.notMem_support_iff.mp hi⟩

theorem polyToLink_mem (ha : ∀ i, l i (a i) = 1) (x : Nerve.Poly K) :
    (fun i => (x.1.1 i - shiftConst ι) • a i) ∈ linkPart K l := by
  have hv (i : ι) : l i ((x.1.1 i - shiftConst ι) • a i) = x.1.1 i - shiftConst ι := by
    rw [map_smul, ha, smul_eq_mul, mul_one]
  obtain ⟨i, hi⟩ := exists_poly_sub_pos x
  obtain ⟨σ, hσ, h⟩ := exists_poly_support x
  refine ⟨⟨σ, hσ, fun j hj => ?_⟩, i, by rw [hv]; exact hi⟩
  change l j _ < 0
  rw [hv, h j hj, zero_sub, neg_lt_zero, shiftConst]
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  positivity

variable (K) in
/-- The map from the polyhedron to the points of `negPart K l` with a positive coordinate. -/
def polyToLink (ha : ∀ i, l i (a i) = 1) : C(Nerve.Poly K, linkPart K l) :=
  ⟨fun x => ⟨fun i => (x.1.1 i - shiftConst ι) • a i, polyToLink_mem ha x⟩,
    (continuous_pi fun i => ((continuous_poly_apply i).sub continuous_const).smul
      continuous_const).subtype_mk _⟩

theorem polyToLink_apply (ha : ∀ i, l i (a i) = 1) (x : Nerve.Poly K) (i : ι) :
    (polyToLink K ha x).1 i = (x.1.1 i - shiftConst ι) • a i := rfl

variable (K l) in
/-- The map from the points of `negPart K l` with a positive coordinate to the polyhedron. -/
def linkToPoly : C(linkPart K l, Nerve.Poly K) :=
  polyMap (fun i => ⟨fun x => l i (x.1 i), (l i).continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)⟩)
    (fun x => x.2.1.imp fun _ h => ⟨h.1, fun i hi => (h.2 i hi).le⟩) fun x => x.2.2

theorem linkToPoly_apply (x : linkPart K l) (i : ι) :
    (linkToPoly K l x).1.1 i =
      ((l i (x.1 i)).toNNReal : ℝ) / ∑ j, ((l j (x.1 j)).toNNReal : ℝ) := rfl

theorem linkToPoly_eq_zero {x : linkPart K l} {i : ι} (h : l i (x.1 i) ≤ 0) :
    (linkToPoly K l x).1.1 i = 0 := by
  rw [linkToPoly_apply, Real.toNNReal_of_nonpos h, NNReal.coe_zero, zero_div]

/-- **The points of `negPart K l` with a positive coordinate form a space that is homotopy
equivalent to the polyhedron of `K`.** -/
def linkPartHomotopyEquiv (ha : ∀ i, l i (a i) = 1) :
    ContinuousMap.HomotopyEquiv (linkPart K l) (Nerve.Poly K) where
  toFun := linkToPoly K l
  invFun := polyToLink K ha
  left_inv := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => ⟨fun i => (1 - (p.1 : ℝ)) • p.2.1 i +
      (p.1 : ℝ) • (polyToLink K ha (linkToPoly K l p.2)).1 i, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
    · obtain ⟨t, x⟩ := p
      have hv (i : ι) : l i ((1 - (t : ℝ)) • x.1 i +
          (t : ℝ) • (polyToLink K ha (linkToPoly K l x)).1 i) =
            (1 - (t : ℝ)) * l i (x.1 i) + t * ((linkToPoly K l x).1.1 i - shiftConst ι) := by
        rw [polyToLink_apply, map_add, map_smul, map_smul, map_smul, ha]
        simp only [smul_eq_mul, mul_one]
      have ht := t.2.1
      have ht' := sub_nonneg.mpr t.2.2
      obtain ⟨⟨σ, hσ, h⟩, -⟩ := x.2
      constructor
      · refine ⟨σ, hσ, fun i hi => ?_⟩
        change l i _ < 0
        have h₁ : l i (x.1 i) < 0 := h i hi
        have h₂ : 0 < shiftConst ι := by
          have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
          unfold shiftConst
          positivity
        rw [hv, linkToPoly_eq_zero h₁.le, zero_sub]
        rcases ht.eq_or_lt with h₀ | h₀
        · rw [← h₀]
          linarith
        · nlinarith [mul_nonneg ht' (neg_nonneg.mpr h₁.le), mul_pos h₀ h₂]
      · obtain ⟨i, hi⟩ := exists_poly_sub_pos (linkToPoly K l x)
        refine ⟨i, ?_⟩
        have h₁ : 0 < l i (x.1 i) := by
          by_contra h'
          rw [linkToPoly_eq_zero (not_lt.mp h')] at hi
          linarith [shiftConst_nonneg (ι := ι)]
        rw [hv]
        rcases ht.eq_or_lt with h₀ | h₀
        · rw [← h₀]
          linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ht' h₁.le) (mul_pos h₀ hi)
    · have hc : Continuous fun p : unitInterval × linkPart K l => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      refine (continuous_pi fun i => ?_).subtype_mk _
      exact ((continuous_const.sub hc).smul ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))).add (hc.smul ((continuous_apply i).comp
          (continuous_subtype_val.comp (((polyToLink K ha).comp (linkToPoly K l)).continuous.comp
            continuous_snd))))
    · exact Subtype.ext (funext fun i => by simp)
    · exact Subtype.ext (funext fun i => by simp)
  right_inv := by
    let f (i : ι) : C(unitInterval × Nerve.Poly K, ℝ) :=
      ⟨fun p => p.2.1.1 i - (1 - (p.1 : ℝ)) * shiftConst ι,
        ((continuous_poly_apply i).comp continuous_snd).sub
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const)⟩
    have hf (p : unitInterval × Nerve.Poly K) (i : ι) :
        f i p = p.2.1.1 i - (1 - (p.1 : ℝ)) * shiftConst ι := rfl
    refine ⟨⟨polyMap f (fun p => ?_) (fun p => ?_), fun x => ?_, fun x => ?_⟩⟩
    · obtain ⟨σ, hσ, h⟩ := exists_poly_support p.2
      refine ⟨σ, hσ, fun i hi => ?_⟩
      rw [hf, h i hi, zero_sub, neg_nonpos]
      exact mul_nonneg (sub_nonneg.mpr p.1.2.2) shiftConst_nonneg
    · obtain ⟨i, hi⟩ := exists_poly_sub_pos p.2
      refine ⟨i, ?_⟩
      rw [hf]
      nlinarith [mul_nonneg p.1.2.1 (shiftConst_nonneg (ι := ι))]
    · refine poly_ext fun i => ?_
      have h (i : ι) : f i (0, x) = l i ((polyToLink K ha x).1 i) := by
        rw [hf, polyToLink_apply, map_smul, ha]
        simp
      change (polyMap f _ _ (0, x)).1.1 i = (linkToPoly K l (polyToLink K ha x)).1.1 i
      rw [polyMap_apply, linkToPoly_apply]
      simp only [h]
    · exact polyMap_eq f _ _ (1, x) x fun i => by rw [hf]; simp

end TopComb.MomentAngleRing
