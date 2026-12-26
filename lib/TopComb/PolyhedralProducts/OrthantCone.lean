module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TopComb.Nerve.Polyhedron
public import TopComb.PolyhedralProducts.Basic

/-!
# The cone over a complex in the orthant

For a complex `K` on a finite set `ι` let `orthantCone K = ([0, ∞), {0})^K` be the set of the
vectors `t : ι → [0, ∞)` whose support is a face of `K` or empty. It is the union of the cones
`[0, ∞)^σ` for `σ ∈ K ∪ {∅}`, hence the open cone over the polyhedron of `K`.

## Main statements

* `TopComb.PolyhedralProducts.orthantConeHomeomorph`: if the polyhedron of `K` is homeomorphic to
  the unit sphere of a normed space `F`, then `orthantCone K` is homeomorphic to `F`.
-/

@[expose] public section

open Set Topology Metric PreAbstractSimplicialComplex
open scoped NNReal

namespace TopComb.PolyhedralProducts

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι)

/-- **The cone over a complex in the orthant**: the vectors `t : ι → [0, ∞)` whose support is a face
of `K` or empty. -/
def orthantCone : Set (ι → ℝ≥0) := polyhedralProduct K fun _ => {0}

variable {K}

theorem zero_mem_orthantCone : (0 : ι → ℝ≥0) ∈ orthantCone K :=
  ⟨∅, empty_mem_augFaces, fun _ _ => rfl⟩

theorem support_mem_augFaces {t : ι → ℝ≥0} (ht : t ∈ orthantCone K) {f : ι →₀ ℝ}
    (hf : ∀ i, t i = 0 → f i = 0) : f.support ∈ augFaces K := by
  obtain ⟨σ, hσ, h⟩ := ht
  exact augFaces_down σ hσ _ fun i hi => by_contra fun h' =>
    Finsupp.mem_support_iff.mp hi (hf i (h i h'))

theorem poly_ext {x y : Nerve.Poly K} (h : ∀ i, x.1.1 i = y.1.1 i) : x = y :=
  Subtype.ext (Subtype.ext (Finsupp.ext h))

theorem continuous_poly_apply (i : ι) : Continuous fun x : Nerve.Poly K => x.1.1 i :=
  (continuous_apply i).comp
    ((AbstractSimplicialComplex.continuous_realization_coe _).comp continuous_subtype_val)

variable [Fintype ι]

theorem sum_pos_of_ne_zero {t : ι → ℝ≥0} (h : t ≠ 0) : 0 < ∑ i, t i := by
  refine pos_iff_ne_zero.mpr fun h' => h (funext fun i => ?_)
  exact Finset.sum_eq_zero_iff.mp h' i (Finset.mem_univ i)

/-- The barycentric coordinates of the point of the polyhedron on the ray through `t`. -/
noncomputable def rayCoordinates (t : ι → ℝ≥0) : ι →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => (t i : ℝ) / ∑ j, (t j : ℝ)

theorem rayCoordinates_apply (t : ι → ℝ≥0) (i : ι) :
    rayCoordinates t i = (t i : ℝ) / ∑ j, (t j : ℝ) := rfl

theorem sum_rayCoordinates {t : ι → ℝ≥0} (h : t ≠ 0) : ∑ i, rayCoordinates t i = 1 := by
  have hs : (0 : ℝ) < ∑ i, (t i : ℝ) := by exact_mod_cast sum_pos_of_ne_zero h
  simp only [rayCoordinates_apply, ← Finset.sum_div]
  exact div_self hs.ne'

theorem support_rayCoordinates {t : ι → ℝ≥0} (ht : t ∈ orthantCone K) (h : t ≠ 0) :
    (rayCoordinates t).support ∈ K := by
  refine (support_mem_augFaces ht fun i hi => ?_).resolve_left fun h' => ?_
  · rw [rayCoordinates_apply, hi, NNReal.coe_zero, zero_div]
  · have := sum_rayCoordinates h
    rw [Finsupp.support_eq_empty.mp h'] at this
    simp at this

/-- The point of the polyhedron of `K` on the ray through a nonzero point of the cone. -/
noncomputable def rayPoint (t : {t : ι → ℝ≥0 // t ∈ orthantCone K ∧ t ≠ 0}) : Nerve.Poly K :=
  ⟨⟨rayCoordinates t.1, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨fun i => div_nonneg (t.1 i).2 (Finset.sum_nonneg fun j _ => (t.1 j).2), by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact sum_rayCoordinates t.2.2,
      Finsupp.support_nonempty_iff.mpr fun h => by
        have := sum_rayCoordinates t.2.2
        rw [h] at this
        simp at this⟩⟩, support_rayCoordinates t.2.1 t.2.2⟩

theorem continuous_rayPoint : Continuous (rayPoint (K := K)) := by
  refine Continuous.subtype_mk ?_ _
  refine ((⊤ : AbstractSimplicialComplex ι).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.continuous_iff.mpr (continuous_pi fun i => ?_)
  have hc : ∀ i, Continuous fun t : {t : ι → ℝ≥0 // t ∈ orthantCone K ∧ t ≠ 0} => (t.1 i : ℝ) :=
    fun i => NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
  refine (hc i).div (continuous_finsetSum _ fun j _ => hc j) fun t => ?_
  have : (0 : ℝ) < ∑ i, (t.1 i : ℝ) := by exact_mod_cast sum_pos_of_ne_zero t.2.2
  exact this.ne'

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Homeomorph

variable (e : Nerve.Poly K ≃ₜ sphere (0 : F) 1)

open Classical in
/-- The map from the cone over `K` to `F` that extends a homeomorphism of the polyhedron with the
unit sphere linearly along the rays. -/
noncomputable def coneMap (t : orthantCone K) : F :=
  if h : t.1 = 0 then 0 else (∑ i, (t.1 i : ℝ)) • (e (rayPoint ⟨t.1, t.2, h⟩)).1

theorem coneMap_of_ne_zero {t : orthantCone K} (h : t.1 ≠ 0) :
    coneMap e t = (∑ i, (t.1 i : ℝ)) • (e (rayPoint ⟨t.1, t.2, h⟩)).1 := dite_eq_right h

theorem norm_coneMap (t : orthantCone K) : ‖coneMap e t‖ = ∑ i, (t.1 i : ℝ) := by
  by_cases h : t.1 = 0
  · rw [coneMap, dite_eq_left h]
    simp [h]
  · rw [coneMap_of_ne_zero e h, norm_smul, mem_sphere_zero_iff_norm.mp (e _).2, mul_one]
    exact Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => (t.1 j).2)

theorem continuous_coneMap : Continuous (coneMap e) := by
  have hc : ∀ i, Continuous fun t : orthantCone K => (t.1 i : ℝ) :=
    fun i => NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
  have hs : Continuous fun t : orthantCone K => ∑ i, (t.1 i : ℝ) :=
    continuous_finsetSum _ fun j _ => hc j
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases h : t.1 = 0
  · have h0 : coneMap e t = 0 := dite_eq_left h
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneMap]
    have := hs.tendsto t
    simpa [h] using this
  · have hU : IsOpen {t : orthantCone K | t.1 ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : Continuous fun t : {t : orthantCone K | t.1 ≠ 0} =>
        (∑ i, (t.1.1 i : ℝ)) • (e (rayPoint ⟨t.1.1, t.1.2, t.2⟩)).1 :=
      (hs.comp continuous_subtype_val).smul (continuous_subtype_val.comp (e.continuous.comp
        (continuous_rayPoint.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))))
    exact h₁.congr fun t => (coneMap_of_ne_zero e t.2).symm

/-- The point of the unit sphere on the ray through a nonzero vector. -/
noncomputable def unitVector (v : {v : F // v ≠ 0}) : sphere (0 : F) 1 :=
  ⟨‖v.1‖⁻¹ • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩

theorem continuous_unitVector : Continuous (unitVector (F := F)) :=
  ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.mpr v.2).smul
    continuous_subtype_val).subtype_mk _

open Classical in
/-- The coordinates of the inverse of `coneMap`. -/
noncomputable def coneInv (v : F) (i : ι) : ℝ≥0 :=
  if h : v = 0 then 0 else ‖v‖₊ * ((e.symm (unitVector ⟨v, h⟩)).1.1 i).toNNReal

omit [Fintype ι] in
theorem coneInv_zero : coneInv e 0 = 0 := funext fun _ => dite_eq_left rfl

omit [Fintype ι] in
theorem coneInv_of_ne_zero {v : F} (h : v ≠ 0) (i : ι) :
    coneInv e v i = ‖v‖₊ * ((e.symm (unitVector ⟨v, h⟩)).1.1 i).toNNReal := dite_eq_right h

omit [Fintype ι] in
theorem coe_coneInv_of_ne_zero {v : F} (h : v ≠ 0) (i : ι) :
    (coneInv e v i : ℝ) = ‖v‖ * (e.symm (unitVector ⟨v, h⟩)).1.1 i := by
  rw [coneInv_of_ne_zero e h, NNReal.coe_mul, coe_nnNorm,
    Real.coe_toNNReal _ (AbstractSimplicialComplex.Realization.nonneg _ _ i)]

omit [Fintype ι] in
theorem coneInv_mem (v : F) : coneInv e v ∈ orthantCone K := by
  by_cases h : v = 0
  · rw [h, coneInv_zero]
    exact zero_mem_orthantCone
  · refine ⟨(e.symm (unitVector ⟨v, h⟩)).1.1.support, .inr (e.symm (unitVector ⟨v, h⟩)).2,
      fun i hi => ?_⟩
    rw [mem_singleton_iff, coneInv_of_ne_zero e h, Finsupp.notMem_support_iff.mp hi,
      Real.toNNReal_zero, mul_zero]

theorem sum_coneInv (v : F) : ∑ i, (coneInv e v i : ℝ) = ‖v‖ := by
  by_cases h : v = 0
  · simp [h, coneInv_zero]
  · simp only [coe_coneInv_of_ne_zero e h, ← Finset.mul_sum]
    have := AbstractSimplicialComplex.Realization.sum_eq_one _ (e.symm (unitVector ⟨v, h⟩)).1
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    rw [this, mul_one]

theorem continuous_coneInv : Continuous (coneInv e) := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun v => ?_
  by_cases h : v = 0
  · subst h
    rw [ContinuousAt, coneInv_zero, ← NNReal.tendsto_coe]
    refine squeeze_zero (fun v => (coneInv e v i).2) (fun v => ?_)
      (by simpa using (continuous_norm (E := F)).tendsto 0)
    rw [← sum_coneInv e v]
    exact Finset.single_le_sum (f := fun i => (coneInv e v i : ℝ))
      (fun j _ => (coneInv e v j).2) (Finset.mem_univ i)
  · refine ContinuousOn.continuousAt (s := {v | v ≠ 0}) ?_ (isOpen_ne.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : Continuous fun v : {v : F | v ≠ 0} =>
        ‖v.1‖₊ * ((e.symm (unitVector ⟨v.1, v.2⟩)).1.1 i).toNNReal :=
      continuous_subtype_val.nnNorm.mul (continuous_real_toNNReal.comp
        ((continuous_poly_apply i).comp (e.symm.continuous.comp continuous_unitVector)))
    exact h₁.congr fun v => (coneInv_of_ne_zero e v.2 i).symm

/-- **The cone over a triangulated sphere is a Euclidean space.** If the polyhedron of `K` is
homeomorphic to the unit sphere of the normed space `F`, then the cone over `K` in the orthant is
homeomorphic to `F`. -/
noncomputable def orthantConeHomeomorph : orthantCone K ≃ₜ F where
  toFun := coneMap e
  invFun v := ⟨coneInv e v, coneInv_mem e v⟩
  left_inv t := by
    refine Subtype.ext (funext fun i => NNReal.coe_injective ?_)
    change (coneInv e (coneMap e t) i : ℝ) = t.1 i
    by_cases h : t.1 = 0
    · rw [show coneMap e t = 0 from dite_eq_left h, coneInv_zero, h]
    · have hs : (0 : ℝ) < ∑ i, (t.1 i : ℝ) := by exact_mod_cast sum_pos_of_ne_zero h
      have h' : coneMap e t ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_coneMap]; exact hs.ne')
      have hu : unitVector ⟨coneMap e t, h'⟩ = e (rayPoint ⟨t.1, t.2, h⟩) := by
        refine Subtype.ext ?_
        change ‖coneMap e t‖⁻¹ • coneMap e t = _
        rw [norm_coneMap, coneMap_of_ne_zero e h, inv_smul_smul₀ hs.ne']
      rw [coe_coneInv_of_ne_zero e h', hu, e.symm_apply_apply, norm_coneMap]
      exact mul_div_cancel₀ _ hs.ne'
  right_inv v := by
    by_cases h : v = 0
    · subst h
      exact dite_eq_left (coneInv_zero e)
    · have hv : 0 < ‖v‖ := norm_pos_iff.mpr h
      have h' : coneInv e v ≠ 0 := fun h' => hv.ne' (by rw [← sum_coneInv e v, h']; simp)
      have hr : rayPoint ⟨coneInv e v, coneInv_mem e v, h'⟩ = e.symm (unitVector ⟨v, h⟩) := by
        refine poly_ext fun i => ?_
        change (coneInv e v i : ℝ) / ∑ j, (coneInv e v j : ℝ) = _
        rw [sum_coneInv, coe_coneInv_of_ne_zero e h, mul_div_cancel_left₀ _ hv.ne']
      change coneMap e ⟨coneInv e v, coneInv_mem e v⟩ = v
      rw [coneMap_of_ne_zero e h', hr, e.apply_symm_apply]
      change (∑ i, (coneInv e v i : ℝ)) • ‖v‖⁻¹ • v = v
      rw [sum_coneInv, smul_inv_smul₀ hv.ne']
  continuous_toFun := continuous_coneMap e
  continuous_invFun := (continuous_coneInv e).subtype_mk _

end Homeomorph

end TopComb.PolyhedralProducts
