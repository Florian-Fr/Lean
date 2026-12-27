module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random rotations

Let `ρ` be a random orthogonal map of `ℝⁿ`, distributed according to the Haar probability measure of
the group `O(n)` or `SO(n)`. For a fixed unit vector `u` the vector `ρ u` is uniformly distributed
on the sphere. More generally, let `a₁, …, a_k, u` be orthonormal. Given `ρ a₁, …, ρ a_k`, the
vector `ρ u` is uniformly distributed on the unit sphere of the orthogonal complement of these
vectors. Hence the images of an orthonormal basis can be chosen one after the other, each of them
uniformly in the complement of the previous ones. For `SO(n)` this holds if the complement of
`a₁, …, a_k` has dimension at least `2`; the last vector is determined by the others.

The proofs use a group `G` with a right invariant probability measure and an action on a Euclidean
space `E` by linear isometries. If the stabilizer of `a₁, …, a_k` acts transitively on the unit
sphere of a subspace `W`, then the integral of `F (ρ a) (ρ w)` over `G` does not depend on the unit
vector `w ∈ W`, and it is equal to its average over all these `w`.

* `TopComb.lintegral_isometryAction_eq`: the statement for groups that act by isometries.
* `TopComb.lintegral_orthogonalGroup_step`, `TopComb.lintegral_specialOrthogonalGroup_step`: the
  next vector of a random orthonormal frame.
* `TopComb.map_isometryAction_apply`, `TopComb.map_orthogonalGroup_apply`,
  `TopComb.map_specialOrthogonalGroup_apply`: the image of a fixed unit vector is uniformly
  distributed on the sphere.
* `TopComb.exists_linearIsometryEquiv_avoiding`: a rotation that moves finitely many points out of a
  set of small measure.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3.
-/

public section

open MeasureTheory Metric Module TauCeti TauCeti.Probability

open scoped ENNReal RealInnerProductSpace

namespace TopComb

section Action

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral over the unit sphere of the image of a subspace under an isometry. -/
private theorem lintegral_sphere_map (W : Submodule ℝ E) (e : E ≃ₗᵢ[ℝ] E) {F : E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ v : sphere (0 : W.map (e : E →ₗ[ℝ] E)) 1, F (v : E)
        ∂uniformSphereMeasure (W.map (e : E →ₗ[ℝ] E)) =
      ∫⁻ w : sphere (0 : W) 1, F (e (w : E)) ∂uniformSphereMeasure W := by
  rw [← (e.submoduleMap W).map_uniformSphereMeasure, lintegral_map]
  · rfl
  · exact hF.comp (measurable_subtype_coe.comp measurable_subtype_coe)
  · exact (e.submoduleMap W).continuous.measurable.subtype_map _

/-- The integral over the unit sphere of a subspace depends only on the subspace. -/
private theorem lintegral_sphere_congr {W W' : Submodule ℝ E} (h : W = W') (F : E → ℝ≥0∞) :
    ∫⁻ v : sphere (0 : W) 1, F (v : E) ∂uniformSphereMeasure W =
      ∫⁻ v : sphere (0 : W') 1, F (v : E) ∂uniformSphereMeasure W' := by
  subst h
  rfl

/-- **Random isometries and stabilizers.** Let `μ` be a right invariant probability measure on a
group `G` that acts on `E` by linear isometries, and let `u` be a unit vector of a subspace `W`.
Suppose that every unit vector of `W` is the image of `u` under an element of `G` that fixes all
vectors `a i`. Then the pair of `ρ a` and `ρ u`, `ρ ∈ G` random, is distributed as if `ρ u` were
chosen uniformly on the unit sphere of `ρ W`, given `ρ a`. -/
theorem lintegral_isometryAction_eq {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : Measurable fun p : G × E => ρ p.1 p.2) {ι : Type*} (a : ι → E)
    (W : Submodule ℝ E) {u : E} (hu : u ∈ W) (hu1 : ‖u‖ = 1)
    (htrans : ∀ w ∈ W, ‖w‖ = 1 → ∃ h : G, (∀ i, ρ h (a i) = a i) ∧ ρ h u = w)
    {F : (ι → E) × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => ρ g (a i), ρ g u) ∂μ =
      ∫⁻ g, ∫⁻ v : sphere (0 : W.map (ρ g : E →ₗ[ℝ] E)) 1,
        F (fun i => ρ g (a i), (v : E))
          ∂uniformSphereMeasure (W.map (ρ g : E →ₗ[ℝ] E)) ∂μ := by
  have : Nontrivial W := ⟨⟨u, hu⟩, 0, fun h => by
    have h0 : u = 0 := congrArg Subtype.val h
    simp [h0] at hu1⟩
  have ha : Measurable fun g => fun i => ρ g (a i) :=
    Measurable.of_eval fun i => hρ.comp (measurable_id.prodMk measurable_const)
  have h1 : ∀ g, ∫⁻ v : sphere (0 : W.map (ρ g : E →ₗ[ℝ] E)) 1,
      F (fun i => ρ g (a i), (v : E))
        ∂uniformSphereMeasure (W.map (ρ g : E →ₗ[ℝ] E)) =
      ∫⁻ w : sphere (0 : W) 1, F (fun i => ρ g (a i), ρ g (w : E)) ∂uniformSphereMeasure W :=
    fun g => lintegral_sphere_map W (ρ g) (F := fun x => F (fun i => ρ g (a i), x))
      (hF.comp (measurable_const.prodMk measurable_id))
  have hjoint : Measurable fun p : G × sphere (0 : W) 1 =>
      F (fun i => ρ p.1 (a i), ρ p.1 (p.2 : E)) :=
    hF.comp ((ha.comp measurable_fst).prodMk (hρ.comp (measurable_fst.prodMk
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_snd)))))
  have h2 : ∀ w : sphere (0 : W) 1, ∫⁻ g, F (fun i => ρ g (a i), ρ g (w : E)) ∂μ =
      ∫⁻ g, F (fun i => ρ g (a i), ρ g u) ∂μ := fun w => by
    obtain ⟨h, h3, h4⟩ := htrans (w : E) (w : W).2 (mem_sphere_zero_iff_norm.1 w.2)
    rw [← lintegral_mul_right_eq_self (fun g => F (fun i => ρ g (a i), ρ g u)) h]
    refine lintegral_congr fun g => ?_
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, h3, h4]
  rw [lintegral_congr h1, lintegral_lintegral_swap hjoint.aemeasurable, lintegral_congr h2,
    lintegral_const, measure_univ, mul_one]

/-- **The orbit of a unit vector.** If a group with a right invariant probability measure `μ` acts
on `E` by linear isometries, transitively on the unit sphere, then the image of a fixed unit vector
under a random element of the group is uniformly distributed on the sphere. -/
theorem lintegral_isometryAction_apply {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : Measurable fun p : G × E => ρ p.1 p.2) {u : E} (hu1 : ‖u‖ = 1)
    (htrans : ∀ w : E, ‖w‖ = 1 → ∃ h : G, ρ h u = w) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (ρ g u) ∂μ = ∫⁻ v : sphere (0 : E) 1, F v ∂uniformSphereMeasure E := by
  have : Nontrivial E := ⟨u, 0, fun h => by simp [h] at hu1⟩
  have hjoint : Measurable fun p : G × sphere (0 : E) 1 => F (ρ p.1 (p.2 : E)) :=
    hF.comp (hρ.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))
  have h1 : ∀ g, ∫⁻ v : sphere (0 : E) 1, F (ρ g (v : E)) ∂uniformSphereMeasure E =
      ∫⁻ v : sphere (0 : E) 1, F v ∂uniformSphereMeasure E := fun g => by
    conv_rhs => rw [← (ρ g).map_uniformSphereMeasure]
    exact (lintegral_map (hF.comp measurable_subtype_coe)
      ((ρ g).continuous.measurable.subtype_map _)).symm
  have h2 : ∀ w : sphere (0 : E) 1, ∫⁻ g, F (ρ g (w : E)) ∂μ = ∫⁻ g, F (ρ g u) ∂μ := fun w => by
    obtain ⟨h, h4⟩ := htrans (w : E) (mem_sphere_zero_iff_norm.1 w.2)
    rw [← lintegral_mul_right_eq_self (fun g => F (ρ g u)) h]
    refine lintegral_congr fun g => ?_
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, h4]
  have h3 := lintegral_lintegral_swap (μ := μ) (ν := uniformSphereMeasure E)
    (f := fun g v => F (ρ g (v : E))) hjoint.aemeasurable
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_const, lintegral_const, measure_univ,
    measure_univ, mul_one, mul_one] at h3
  exact h3.symm

/-- The image of a point of the unit sphere under a linear isometry. -/
def isometrySphereMap (e : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨e u, by rw [mem_sphere_zero_iff_norm, e.norm_map, mem_sphere_zero_iff_norm.1 u.2]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The underlying vector of the image of a point of the sphere. -/
@[simp]
theorem coe_isometrySphereMap (e : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    (isometrySphereMap e u : E) = e u := by
  rfl

/-- **The orbit of a point of the sphere.** If a group with a right invariant probability measure
acts on `E` by linear isometries, transitively on the unit sphere, then the image of a fixed point
of the sphere under a random element is uniformly distributed. -/
theorem map_isometryAction_apply {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : Measurable fun p : G × E => ρ p.1 p.2) (u : sphere (0 : E) 1)
    (htrans : ∀ w : E, ‖w‖ = 1 → ∃ h : G, ρ h u = w) :
    μ.map (fun g => isometrySphereMap (ρ g) u) = uniformSphereMeasure E := by
  have hm : Measurable fun g => isometrySphereMap (ρ g) u :=
    (hρ.comp (measurable_id.prodMk measurable_const)).subtype_mk
  refine Measure.ext fun A hA => ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have h1 := lintegral_isometryAction_apply μ ρ hρ (mem_sphere_zero_iff_norm.1 u.2) htrans
    (F := B.indicator 1) (measurable_one.indicator hB)
  have h2 : ∀ g, B.indicator (1 : E → ℝ≥0∞) (ρ g u) =
      ((fun g => isometrySphereMap (ρ g) u) ⁻¹' (Subtype.val ⁻¹' B)).indicator 1 g := fun g => rfl
  have h3 : ∀ v : sphere (0 : E) 1, B.indicator (1 : E → ℝ≥0∞) v =
      (Subtype.val ⁻¹' B : Set (sphere (0 : E) 1)).indicator 1 v := fun v => rfl
  rw [lintegral_congr h2, lintegral_congr h3,
    lintegral_indicator_one (hm (measurable_subtype_coe hB)),
    lintegral_indicator_one (measurable_subtype_coe hB)] at h1
  rw [Measure.map_apply hm (measurable_subtype_coe hB), h1]

end Action

section Transitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two unit vectors that are orthogonal to all `a i` are exchanged by a reflection that fixes all
`a i`. -/
theorem exists_isometry_fixing {ι : Type*} {a : ι → E} {u w : E} (hu : ∀ i, ⟪a i, u⟫ = 0)
    (hw : ∀ i, ⟪a i, w⟫ = 0) (h : ‖u‖ = ‖w‖) :
    ∃ e : E ≃ₗᵢ[ℝ] E, (∀ i, e (a i) = a i) ∧ e u = w := by
  refine ⟨(ℝ ∙ (u - w))ᗮ.reflection, fun i => ?_, Submodule.reflection_sub h⟩
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hu, hw, sub_zero]

end Transitivity

section Groups

variable {n : ℕ}

/-- A rotation of `ℝⁿ`, an element of `SO(n)`, as a linear isometry. -/
noncomputable def specialOrthogonalAction (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.comp
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)

/-- A rotation acts by the multiplication of its matrix with a vector. -/
@[simp]
theorem specialOrthogonalAction_apply (A : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    specialOrthogonalAction n A x =
      WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) := by
  simp [specialOrthogonalAction]

/-- The action of the orthogonal group on `ℝⁿ` is measurable in both variables. -/
theorem measurable_orthogonalGroup_apply :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 p.2 := by
  refine Continuous.measurable ?_
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

private theorem measurable_specialOrthogonal :
    Measurable fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      specialOrthogonalAction n p.1 p.2 := by
  refine Continuous.measurable ?_
  simp only [specialOrthogonalAction_apply]
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The orthogonal complement of the images of vectors under an isometry. -/
private theorem map_orthogonal_span {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Submodule.span ℝ (Set.range a))ᗮ.map
        (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (Submodule.span ℝ (Set.range fun i => e (a i)))ᗮ := by
  refine (Submodule.map_orthogonal_equiv _ e).trans ?_
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- Integrals over the unit sphere of the orthogonal complement of the images of vectors under an
isometry. -/
theorem lintegral_sphere_orthogonal_image {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i => e (a i)))ᗮ) 1,
        F (v : EuclideanSpace ℝ (Fin n)) ∂uniformSphereMeasure _ =
      ∫⁻ w : sphere (0 : (Submodule.span ℝ (Set.range a))ᗮ) 1,
        F (e (w : EuclideanSpace ℝ (Fin n))) ∂uniformSphereMeasure _ := by
  rw [← lintegral_sphere_map _ e hF, lintegral_sphere_congr (map_orthogonal_span a e) F]

private theorem mem_complement_iff {ι : Type*} {a : ι → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ (Submodule.span ℝ (Set.range a))ᗮ ↔ ∀ i, ⟪a i, u⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul t x _ hx => rw [real_inner_smul_left, hx, mul_zero]

private theorem orthogonal_transitive {ι : Type*} {a : ι → EuclideanSpace ℝ (Fin n)}
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, ⟪a i, u⟫ = 0) (hw : ∀ i, ⟪a i, w⟫ = 0)
    (h : ‖u‖ = ‖w‖) : ∃ g : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ i, Matrix.UnitaryGroup.toLinearIsometryEquiv g (a i) = a i) ∧
        Matrix.UnitaryGroup.toLinearIsometryEquiv g u = w := by
  obtain ⟨e, he⟩ := exists_isometry_fixing hu hw h
  obtain ⟨g, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective e
  exact ⟨g, he⟩

/-- The determinant of an orthogonal matrix and of its linear isometry agree. -/
private theorem det_toLinearIsometryEquiv (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    LinearMap.det ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (g : Matrix (Fin n) (Fin n) ℝ).det := by
  rw [← LinearMap.det_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLpLin_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply g x

private theorem specialOrthogonal_transitive {ι : Type*} {a : ι → EuclideanSpace ℝ (Fin n)}
    (h2 : 2 ≤ finrank ℝ (Submodule.span ℝ (Set.range a))ᗮ)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, ⟪a i, u⟫ = 0) (hw : ∀ i, ⟪a i, w⟫ = 0)
    (h : ‖u‖ = ‖w‖) : ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ i, specialOrthogonalAction n g (a i) = a i) ∧ specialOrthogonalAction n g u = w := by
  obtain ⟨g, hg1, hg2⟩ := orthogonal_transitive hu hw h
  by_cases hdet : (g : Matrix (Fin n) (Fin n) ℝ).det = 1
  · exact ⟨⟨g, Matrix.mem_specialUnitaryGroup_iff.2 ⟨g.2, hdet⟩⟩, hg1, hg2⟩
  have hdet' : (g : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
    have h3 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 g.2)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
    exact (mul_self_eq_one_iff.1 h3).resolve_left hdet
  -- a vector orthogonal to `w` in the complement
  obtain ⟨z, hz, hz0, hzw⟩ : ∃ z, (∀ i, ⟪a i, z⟫ = 0) ∧ z ≠ 0 ∧ ⟪z, w⟫ = 0 := by
    set W := (Submodule.span ℝ (Set.range a))ᗮ with hW
    have h4 : 0 < finrank ℝ (LinearMap.ker ((innerₛₗ ℝ w).comp W.subtype)) := by
      have h5 := ((innerₛₗ ℝ w).comp W.subtype).finrank_range_add_finrank_ker
      have h6 : finrank ℝ (LinearMap.range ((innerₛₗ ℝ w).comp W.subtype)) ≤ 1 :=
        (Submodule.finrank_le _).trans (finrank_self ℝ).le
      omega
    have : Nontrivial (LinearMap.ker ((innerₛₗ ℝ w).comp W.subtype)) :=
      Module.nontrivial_of_finrank_pos h4
    obtain ⟨⟨z, hz⟩, hz0⟩ := exists_ne (0 : LinearMap.ker ((innerₛₗ ℝ w).comp W.subtype))
    refine ⟨z, mem_complement_iff.1 z.2, fun h7 => hz0 ?_, ?_⟩
    · exact Subtype.ext (Subtype.ext h7)
    · rw [real_inner_comm]
      exact LinearMap.mem_ker.1 hz
  obtain ⟨r, hr⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin n) (𝕜 := ℝ)
    (ℝ ∙ z)ᗮ.reflection
  have hrdet : (r : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
    rw [← det_toLinearIsometryEquiv, hr]
    have h3 := (ℝ ∙ z)ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hz0, pow_one] at h3
    exact h3
  have hfix : ∀ x, ⟪z, x⟫ = 0 → Matrix.UnitaryGroup.toLinearIsometryEquiv r x = x := fun x hx => by
    rw [hr]
    exact Submodule.reflection_mem_subspace_eq_self
      ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 hx)
  have hrg : ((r * g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [Submonoid.coe_mul, Matrix.det_mul, hrdet, hdet']
    norm_num
  refine ⟨⟨(r * g : Matrix.orthogonalGroup (Fin n) ℝ),
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨(r * g).2, hrg⟩⟩, fun i => ?_, ?_⟩
  · change Matrix.UnitaryGroup.toLinearIsometryEquiv (r * g) (a i) = a i
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hg1,
      hfix _ (by rw [real_inner_comm]; exact hz i)]
  · change Matrix.UnitaryGroup.toLinearIsometryEquiv (r * g) u = w
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hg2, hfix _ hzw]

/-- **The next vector of a random orthonormal frame** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.3). Let `ρ` be a random element of `O(n)`, and let `u` be a unit vector that is
orthogonal to `a₁, …, a_k`. Given `ρ a₁, …, ρ a_k`, the vector `ρ u` is uniformly distributed on the
unit sphere of the orthogonal complement of these vectors: integrals of functions of
`ρ a₁, …, ρ a_k, ρ u` can be computed in this way. -/
theorem lintegral_orthogonalGroup_step {ι : Type*} {a : ι → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n)} (hu1 : ‖u‖ = 1) (hu : ∀ i, ⟪a i, u⟫ = 0)
    {F : (ι → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => Matrix.UnitaryGroup.toLinearIsometryEquiv g (a i),
        Matrix.UnitaryGroup.toLinearIsometryEquiv g u)
          ∂haarProb (Matrix.orthogonalGroup (Fin n) ℝ) =
      ∫⁻ g, ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i =>
          Matrix.UnitaryGroup.toLinearIsometryEquiv g (a i)))ᗮ) 1,
        F (fun i => Matrix.UnitaryGroup.toLinearIsometryEquiv g (a i),
          (v : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure _ ∂haarProb (Matrix.orthogonalGroup (Fin n) ℝ) := by
  rw [lintegral_isometryAction_eq _ Matrix.UnitaryGroup.toLinearIsometryEquiv
    measurable_orthogonalGroup_apply a
    (Submodule.span ℝ (Set.range a))ᗮ (mem_complement_iff.2 hu) hu1 (fun w hw hw1 =>
      orthogonal_transitive hu (mem_complement_iff.1 hw) (hu1.trans hw1.symm)) hF]
  exact lintegral_congr fun g => lintegral_sphere_congr (map_orthogonal_span a _)
    fun x => F (fun i => Matrix.UnitaryGroup.toLinearIsometryEquiv g (a i), x)

/-- **The next vector of a random positively oriented frame** (J. Matoušek, *Lectures on Discrete
Geometry*, Section 14.3). The statement of `lintegral_orthogonalGroup_step` holds for a random
rotation in `SO(n)` if the orthogonal complement of `a₁, …, a_k` has dimension at least `2`. -/
theorem lintegral_specialOrthogonalGroup_step {ι : Type*}
    {a : ι → EuclideanSpace ℝ (Fin n)} (h2 : 2 ≤ finrank ℝ (Submodule.span ℝ (Set.range a))ᗮ)
    {u : EuclideanSpace ℝ (Fin n)} (hu1 : ‖u‖ = 1) (hu : ∀ i, ⟪a i, u⟫ = 0)
    {F : (ι → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => specialOrthogonalAction n g (a i), specialOrthogonalAction n g u)
          ∂haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) =
      ∫⁻ g, ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i =>
          specialOrthogonalAction n g (a i)))ᗮ) 1,
        F (fun i => specialOrthogonalAction n g (a i), (v : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure _ ∂haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  rw [lintegral_isometryAction_eq _ (specialOrthogonalAction n) measurable_specialOrthogonal a
    (Submodule.span ℝ (Set.range a))ᗮ (mem_complement_iff.2 hu) hu1 (fun w hw hw1 =>
      specialOrthogonal_transitive h2 hu (mem_complement_iff.1 hw) (hu1.trans hw1.symm)) hF]
  exact lintegral_congr fun g => lintegral_sphere_congr (map_orthogonal_span a _)
    fun x => F (fun i => specialOrthogonalAction n g (a i), x)

/-- **The image of a point under a random orthogonal map** (J. Matoušek, *Lectures on Discrete
Geometry*, Section 14.3). For a fixed point `u` of the sphere and a random `ρ ∈ O(n)` the point
`ρ u` is uniformly distributed on the sphere. -/
theorem map_orthogonalGroup_apply (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map
        (fun g => isometrySphereMap (Matrix.UnitaryGroup.toLinearIsometryEquiv g) u) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  map_isometryAction_apply (haarProb (Matrix.orthogonalGroup (Fin n) ℝ))
    Matrix.UnitaryGroup.toLinearIsometryEquiv measurable_orthogonalGroup_apply u
    fun w hw => by
      obtain ⟨g, -, hg⟩ := orthogonal_transitive (n := n) (a := fun _ : Empty => 0)
        (u := (u : EuclideanSpace ℝ (Fin n))) (w := w) (fun i => i.elim) (fun i => i.elim)
        ((mem_sphere_zero_iff_norm.1 u.2).trans hw.symm)
      exact ⟨g, hg⟩

/-- **The image of a point under a random rotation** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.3). Let `n ≥ 2`. For a fixed point `u` of the sphere and a random rotation `ρ ∈ SO(n)`
the point `ρ u` is uniformly distributed on the sphere. -/
theorem map_specialOrthogonalGroup_apply (hn : 2 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).map
        (fun g => isometrySphereMap (specialOrthogonalAction n g) u) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  map_isometryAction_apply (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (specialOrthogonalAction n) measurable_specialOrthogonal u
    fun w hw => by
      obtain ⟨g, -, hg⟩ := specialOrthogonal_transitive (n := n) (a := fun _ : Empty => 0)
        (u := (u : EuclideanSpace ℝ (Fin n))) (w := w) (by
          rw [Set.range_eq_empty, Submodule.span_empty, Submodule.bot_orthogonal_eq_top,
            finrank_top, finrank_euclideanSpace_fin]
          exact hn) (fun i => i.elim) (fun i => i.elim)
        ((mem_sphere_zero_iff_norm.1 u.2).trans hw.symm)
      exact ⟨g, hg⟩

end Groups

section Avoiding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A rotation that avoids a set of small measure.** Let `N` be a finite set of points of the unit
sphere, and let `B` be a measurable set on the sphere such that the measure of `B` times the number
of points of `N` is less than `1`. Then there is a linear isometry that maps no point of `N` into
`B`. -/
theorem exists_linearIsometryEquiv_avoiding (N : Finset (sphere (0 : E) 1))
    {B : Set (sphere (0 : E) 1)} (hB : MeasurableSet B)
    (h : N.card * (uniformSphereMeasure E).real B < 1) :
    ∃ e : E ≃ₗᵢ[ℝ] E, ∀ u ∈ N, isometrySphereMap e u ∉ B := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨.refl ℝ E, by simp⟩
  have : Nontrivial E := ⟨u₀, 0, fun h0 => by
    have h1 := mem_sphere_zero_iff_norm.1 u₀.2
    simp [h0] at h1⟩
  set b := (stdOrthonormalBasis ℝ E).repr with hb
  -- the orthogonal group acts on `E` by the coordinates of an orthonormal basis
  let ρ : Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ →* (E ≃ₗᵢ[ℝ] E) :=
    { toFun := fun g => (b.trans (Matrix.UnitaryGroup.toLinearIsometryEquiv g)).trans b.symm
      map_one' := by ext x; simp
      map_mul' := fun g g' => by
        ext x
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mul,
          Function.comp_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply,
          LinearIsometryEquiv.apply_symm_apply] }
  have hρa : ∀ g x, ρ g x = b.symm (Matrix.UnitaryGroup.toLinearIsometryEquiv g (b x)) :=
    fun g x => rfl
  have hρ : Measurable fun p : Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ × E => ρ p.1 p.2 := by
    simp only [hρa]
    exact b.symm.continuous.measurable.comp (measurable_orthogonalGroup_apply.comp
      (measurable_fst.prodMk (b.continuous.measurable.comp measurable_snd)))
  set μ := haarProb (Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ)
  have hm : ∀ u : sphere (0 : E) 1, Measurable fun g => isometrySphereMap (ρ g) u := fun u =>
    (hρ.comp (measurable_id.prodMk measurable_const)).subtype_mk
  have hlaw : ∀ u : sphere (0 : E) 1,
      μ.real {g | isometrySphereMap (ρ g) u ∈ B} = (uniformSphereMeasure E).real B := fun u => by
    rw [← map_isometryAction_apply μ ρ hρ u fun w hw => ?_, map_measureReal_apply (hm u) hB]
    · rfl
    · obtain ⟨g, -, hg⟩ := orthogonal_transitive (a := fun _ : Empty => 0) (u := b u)
        (w := b w) (fun i => i.elim) (fun i => i.elim) (by
          rw [b.norm_map, b.norm_map, hw, mem_sphere_zero_iff_norm.1 u.2])
      exact ⟨g, by rw [hρa, hg, b.symm_apply_apply]⟩
  by_contra! hall
  have h1 : (Set.univ : Set (Matrix.orthogonalGroup (Fin (finrank ℝ E)) ℝ)) ⊆
      ⋃ u ∈ N, {g | isometrySphereMap (ρ g) u ∈ B} := fun g _ => by
    obtain ⟨u, hu, hg⟩ := hall (ρ g)
    exact Set.mem_biUnion hu hg
  have h2 := (measureReal_mono (μ := μ) h1 (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le N _)
  rw [probReal_univ, Finset.sum_congr rfl fun u _ => hlaw u, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end Avoiding

end TopComb
