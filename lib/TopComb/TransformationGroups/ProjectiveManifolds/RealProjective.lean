module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TopComb.TransformationGroups.HomogeneousExamples.ProjectiveOrbitSpaces
public import TopComb.TransformationGroups.ProjectiveManifolds.TranslatedCharts
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Real projective space as a smooth manifold

T. tom Dieck, *Transformation Groups*, I(2.7). The group `ℤˣ = {1, -1}` acts on the unit sphere `Sⁿ`
of a Euclidean space `E` of dimension `n + 1` by the antipodal map. The action is free and by
analytic maps, so its orbit space is an analytic manifold of dimension `n`, for which the projection
from the sphere is a covering map and a local diffeomorphism; this is an instance of TauCeti's
theorem on free, properly discontinuous actions.

* `TopComb.isManifold_antipodalOrbitSpace`, `TopComb.maximalAtlas_antipodalOrbitSpace_unique`: the
  manifold structure, and its uniqueness.
* `TopComb.orbitSpaceMulAction`, `TopComb.contMDiffSMul_orbitSpace`: if the group `K` acts smoothly
  on a manifold `M` and commutes with a free, properly discontinuous action of `G` by smooth maps,
  then `K` acts smoothly on the orbit space of `G`.
* `TopComb.contMDiffSMul_antipodalOrbitSpace`: the orthogonal group `O(E)`, the unitary elements of
  the algebra of continuous endomorphisms of `E`, acts smoothly on the orbit space.
* `TopComb.antipodalOrbitSpaceDiffeomorph`: the orbit space of the antipodal action on
  `Sⁿ ⊂ ℝⁿ⁺¹` is diffeomorphic to the space of lines in `ℝⁿ⁺¹` with its atlas of affine charts.
-/

@[expose] public section

noncomputable section

open MulAction Metric Module Set Filter Topology

open scoped Manifold ContDiff EuclideanSpace LinearAlgebra.Projectivization

namespace TopComb

section CommutingActions

variable (K G M : Type*) [Group K] [Group G] [MulAction K M] [MulAction G M] [SMulCommClass K G M]

/-- If the actions of `K` and `G` on `M` commute, then `K` acts on the orbit space of `G` by
`k • [x] = [k • x]`. -/
abbrev orbitSpaceMulAction : MulAction K (orbitRel.Quotient G M) where
  smul k := Quotient.map' (k • ·) (by
    rintro _ x ⟨g, rfl⟩
    exact ⟨g, (smul_comm k g x).symm⟩)
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (one_smul K x)
  mul_smul := by
    rintro k l ⟨x⟩
    exact congrArg (Quotient.mk _) (mul_smul k l x)

/-- The action of `K` on the orbit space of `G` is `k • [x] = [k • x]`. -/
theorem orbitSpace_smul_mk (k : K) (x : M) :
    letI := orbitSpaceMulAction K G M
    k • (Quotient.mk _ x : orbitRel.Quotient G M) = Quotient.mk _ (k • x) :=
  rfl

end CommutingActions

section SmoothCommutingActions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] {HK : Type*} [TopologicalSpace HK]
  {IK : ModelWithCorners 𝕜 EK HK} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] [MulAction K M]
  [SMulCommClass K G M]

/-- Let `G` act freely and properly discontinuously by `C^n` maps on the manifold `M`, and let `K`
be a group with a `C^n` action on `M` which commutes with the action of `G`. Then the action of `K`
on the orbit space of `G` is of class `C^n`. -/
theorem contMDiffSMul_orbitSpace [ContMDiffSMul IK I n K M] :
    letI := orbitSpaceMulAction K G M
    ContMDiffSMul IK I n K (orbitRel.Quotient G M) := by
  let _ := orbitSpaceMulAction K G M
  have hπ : IsLocalDiffeomorph I I n (Quotient.mk (orbitRel G M)) :=
    TauCeti.isLocalDiffeomorph_quotientMk
  exact ⟨(hπ.contMDiff_comp_prodMap_iff Quotient.mk_surjective le_rfl).1
    (hπ.contMDiff.comp contMDiff_smul)⟩

end SmoothCommutingActions

section Antipodal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The group `{1, -1}` acts on the unit sphere by analytic maps, the identity and the antipodal
map. -/
instance contMDiffConstSMul_antipodal (m : ℕ∞ω) :
    ContMDiffConstSMul (𝓡 n) m ℤˣ (sphere (0 : E) 1) where
  contMDiff_const_smul u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact contMDiff_id.congr fun x => one_smul _ x
    · simpa only [TauCeti.Sphere.neg_one_smul] using contMDiff_neg_sphere

variable [FiniteDimensional ℝ E]

variable (E) in
/-- **Real projective space is a manifold.** The orbit space of the antipodal action on the unit
sphere of a Euclidean space of dimension `n + 1` is an analytic manifold of dimension `n`. The
projection from the sphere is a covering map, whose group of deck transformations is `{1, -1}`, and
an analytic local diffeomorphism. The statement holds in every class `C^r`. -/
theorem isManifold_antipodalOrbitSpace (r : ℕ∞ω) :
    IsManifold (𝓡 n) r (orbitRel.Quotient ℤˣ (sphere (0 : E) 1)) ∧
      IsQuotientCoveringMap (Quotient.mk (orbitRel ℤˣ (sphere (0 : E) 1))) ℤˣ ∧
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) r (Quotient.mk (orbitRel ℤˣ (sphere (0 : E) 1))) :=
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  ⟨inferInstance, isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul,
    TauCeti.isLocalDiffeomorph_quotientMk⟩

/-- The charts in the maximal atlas of real projective space are the charts `e` for which the
composite of the projection from the sphere with `e` is a local diffeomorphism where it is
defined. -/
theorem mem_maximalAtlas_antipodalOrbitSpace_iff (r : ℕ∞ω)
    (e : OpenPartialHomeomorph (orbitRel.Quotient ℤˣ (sphere (0 : E) 1))
      (EuclideanSpace ℝ (Fin n))) :
    e ∈ IsManifold.maximalAtlas (𝓡 n) r (orbitRel.Quotient ℤˣ (sphere (0 : E) 1)) ↔
      ∀ x : sphere (0 : E) 1, Quotient.mk _ x ∈ e.source →
        IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) r (e ∘ Quotient.mk (orbitRel ℤˣ (sphere (0 : E) 1))) x :=
  have h := isManifold_antipodalOrbitSpace E (n := n) r
  have := h.1
  mem_maximalAtlas_iff_of_isLocalDiffeomorph Quotient.mk_surjective h.2.2 e

/-- **The smooth structure of real projective space is unique.** Every manifold structure `c` of
class `C^r` on the orbit space of the antipodal action, with charts in `ℝⁿ`, for which the
projection from the sphere is a local diffeomorphism of class `C^r` has the same maximal atlas as
the structure in `TopComb.isManifold_antipodalOrbitSpace`. -/
theorem maximalAtlas_antipodalOrbitSpace_unique (r : ℕ∞ω) :
    let A := IsManifold.maximalAtlas (𝓡 n) r (orbitRel.Quotient ℤˣ (sphere (0 : E) 1))
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) (orbitRel.Quotient ℤˣ (sphere (0 : E) 1)),
      (letI := c; IsManifold (𝓡 n) r (orbitRel.Quotient ℤˣ (sphere (0 : E) 1))) →
      (letI := c; IsLocalDiffeomorph (𝓡 n) (𝓡 n) r
        (Quotient.mk (orbitRel ℤˣ (sphere (0 : E) 1)))) →
      (letI := c; IsManifold.maximalAtlas (𝓡 n) r (orbitRel.Quotient ℤˣ (sphere (0 : E) 1))) = A :=
  have h := isManifold_antipodalOrbitSpace E (n := n) r
  fun c h₁ h₂ => maximalAtlas_eq_of_isLocalDiffeomorph Quotient.mk_surjective c _ h₁ h.1 h₂ h.2.2

end Antipodal

section Orthogonal

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The orthogonal group of a Euclidean space `E`, the group of the unitary elements of the algebra
of continuous endomorphisms, acts on the unit sphere by `A • x = A x`. -/
abbrev orthogonalSphereMulAction : MulAction (unitary (E →L[ℝ] E)) (sphere (0 : E) 1) where
  smul A x := ⟨A.1 x, by rw [mem_sphere_zero_iff_norm, Unitary.norm_map, norm_eq_of_mem_sphere]⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The orthogonal transformation `A` maps the point `x` of the sphere to `A x`. -/
theorem coe_orthogonalSphere_smul (A : unitary (E →L[ℝ] E)) (x : sphere (0 : E) 1) :
    letI := orthogonalSphereMulAction E
    ((A • x : sphere (0 : E) 1) : E) = A.1 x :=
  rfl

/-- In finite dimension, the unitary elements of the algebra of the continuous endomorphisms are the
linear maps which preserve the norm. -/
theorem mem_unitary_iff_forall_norm_map [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    A ∈ unitary (E →L[ℝ] E) ↔ ∀ x, ‖A x‖ = ‖x‖ := by
  refine ⟨fun h => ContinuousLinearMap.norm_map_of_mem_unitary h, fun h => ?_⟩
  have h1 : star A * A = 1 := A.norm_map_iff_adjoint_comp_self.1 h
  have h2 : (star A).toLinearMap * A.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap h1
  have h3 : A.toLinearMap * (star A).toLinearMap = 1 := mul_eq_one_comm.1 h2
  exact Unitary.mem_iff.2 ⟨h1, ContinuousLinearMap.coe_injective h3⟩

/-- Orthogonal transformations commute with the antipodal map. -/
theorem smulCommClass_orthogonal_antipodal :
    letI := orthogonalSphereMulAction E
    SMulCommClass (unitary (E →L[ℝ] E)) ℤˣ (sphere (0 : E) 1) := by
  let _ := orthogonalSphereMulAction E
  refine ⟨fun A u x => Subtype.ext ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul]
    exact map_neg A.1 x.1

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- The action of the orthogonal group on the unit sphere is smooth. -/
theorem contMDiffSMul_orthogonalSphere :
    letI := orthogonalSphereMulAction E
    ContMDiffSMul (Unitary.model (E →L[ℝ] E)) (𝓡 n) ∞ (unitary (E →L[ℝ] E))
      (sphere (0 : E) 1) := by
  let _ := orthogonalSphereMulAction E
  have h1 : ContMDiff ((Unitary.model (E →L[ℝ] E)).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun p : unitary (E →L[ℝ] E) × sphere (0 : E) 1 => (p.1 : E →L[ℝ] E)) :=
    (Units.contMDiff_val.comp Unitary.contMDiff_toUnits).comp contMDiff_fst
  have h2 : ContMDiff ((Unitary.model (E →L[ℝ] E)).prod (𝓡 n)) 𝓘(ℝ, E) ∞
      (fun p : unitary (E →L[ℝ] E) × sphere (0 : E) 1 => (p.2 : E)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  exact ⟨(h1.clm_apply h2).codRestrict_sphere fun p => (p.1 • p.2).2⟩

/-- **The orthogonal group acts smoothly on real projective space**, the orbit space of the
antipodal action on the sphere, by `A • [x] = [A x]`. -/
theorem contMDiffSMul_antipodalOrbitSpace :
    letI := orthogonalSphereMulAction E
    haveI := smulCommClass_orthogonal_antipodal E
    letI := orbitSpaceMulAction (unitary (E →L[ℝ] E)) ℤˣ (sphere (0 : E) 1)
    ContMDiffSMul (Unitary.model (E →L[ℝ] E)) (𝓡 n) ∞ (unitary (E →L[ℝ] E))
      (orbitRel.Quotient ℤˣ (sphere (0 : E) 1)) := by
  let _ := orthogonalSphereMulAction E
  have := smulCommClass_orthogonal_antipodal E
  have := contMDiffSMul_orthogonalSphere E (n := n)
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  exact contMDiffSMul_orbitSpace

end Orthogonal

section Lines

variable (n : ℕ)

/-- The orbit space of the antipodal action on `Sⁿ ⊂ ℝⁿ⁺¹` is homeomorphic to the space of lines in
`ℝⁿ⁺¹`, the space of functions on `{0, …, n}`; the orbit of `x` corresponds to the line spanned by
`x`. -/
def antipodalOrbitSpaceHomeomorphPi :
    orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
      ℙ ℝ (Fin (n + 1) → ℝ) :=
  antipodalOrbitSpaceHomeomorph.trans
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).mapProjectivization

variable {n}

/-- The coordinate vector of a point of the sphere is not zero. -/
theorem ofLp_ne_zero_of_mem_realSphere (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    x.1.ofLp ≠ 0 := fun h =>
  ne_zero_of_mem_sphere one_ne_zero x ((WithLp.ofLp_eq_zero 2).1 h)

/-- The homeomorphism sends the orbit of `x` to the line spanned by the coordinate vector of `x`. -/
theorem antipodalOrbitSpaceHomeomorphPi_mk
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    antipodalOrbitSpaceHomeomorphPi n (Quotient.mk _ x) =
      Projectivization.mk ℝ x.1.ofLp (ofLp_ne_zero_of_mem_realSphere x) :=
  ContinuousLinearEquiv.mapProjectivization_mk (EuclideanSpace.equiv (Fin (n + 1)) ℝ) x.1
    (ne_zero_of_mem_sphere one_ne_zero x)

/-- The norm of the vector with `i`-th entry `1` and the other entries `z` is not zero. -/
theorem norm_insertNth_one_ne_zero (i : Fin (n + 1)) (z : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 z)‖ ≠ 0 := fun h =>
  Fin.insertNth_one_ne_zero i z ((WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 h))

/-- The unit vector on the line with homogeneous coordinates `1` at the place `i` and `z` at the
other places. -/
def affineUnitVector (i : Fin (n + 1)) (z : Fin n → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨‖WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 z)‖⁻¹ •
      WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 z), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_insertNth_one_ne_zero i z)]⟩

/-- The unit vector on a line depends analytically on the affine coordinates of the line. -/
theorem contMDiff_affineUnitVector (i : Fin (n + 1)) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ω (affineUnitVector i) := by
  have h : ContDiff ℝ ω fun z : Fin n → ℝ =>
      (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 z) : EuclideanSpace ℝ (Fin (n + 1))) :=
    (PiLp.contDiff_toLp).comp ((contDiff_const (c := (1 : ℝ))).finInsertNth (F := fun _ => ℝ) i
      contDiff_id)
  have h' : ContDiff ℝ ω fun z : Fin n → ℝ =>
      ‖(WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 z) :
          EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
        (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 z) :
          EuclideanSpace ℝ (Fin (n + 1))) :=
    ((ContDiff.norm ℝ h fun z hz => norm_insertNth_one_ne_zero i z (norm_eq_zero.2 hz)).inv
      (norm_insertNth_one_ne_zero i)).smul h
  exact h'.contMDiff.codRestrict_sphere fun z => (affineUnitVector i z).2

/-- The homeomorphism sends the orbit of the unit vector to the line with the given affine
coordinates. -/
theorem antipodalOrbitSpaceHomeomorphPi_affineUnitVector (i : Fin (n + 1)) (z : Fin n → ℝ) :
    antipodalOrbitSpaceHomeomorphPi n (Quotient.mk _ (affineUnitVector i z)) =
      (Projectivization.affineChart i).symm z := by
  rw [antipodalOrbitSpaceHomeomorphPi_mk, Projectivization.affineChart_symm_apply,
    Projectivization.mk_eq_mk_iff']
  exact ⟨_, rfl⟩

/-- The map which sends a unit vector to the line spanned by it is analytic, for the atlas of affine
charts on the space of lines. -/
theorem contMDiff_antipodalOrbitSpaceHomeomorphPi_comp_mk :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ω
      (antipodalOrbitSpaceHomeomorphPi n ∘ Quotient.mk _) := fun x => by
  refine Projectivization.contMDiffAt_of_eventually_eq_mk
    (F := fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => x.1.ofLp) ?_
    (Eventually.of_forall fun x => ⟨ofLp_ne_zero_of_mem_realSphere x,
      antipodalOrbitSpaceHomeomorphPi_mk x⟩)
  exact (PiLp.contDiff_ofLp.contMDiff.comp contMDiff_coe_sphere) x

variable (n) in
/-- **The two descriptions of real projective space** in T. tom Dieck, *Transformation Groups*,
I(2.7), agree as manifolds: the orbit space of the antipodal action on `Sⁿ ⊂ ℝⁿ⁺¹` is diffeomorphic,
by an analytic diffeomorphism, to the space of lines in `ℝⁿ⁺¹` with the affine charts, the quotients
of the homogeneous coordinates. -/
def antipodalOrbitSpaceDiffeomorph :
    Diffeomorph (𝓡 n) 𝓘(ℝ, Fin n → ℝ)
      (orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (ℙ ℝ (Fin (n + 1) → ℝ)) ω where
  toEquiv := (antipodalOrbitSpaceHomeomorphPi n).toEquiv
  contMDiff_toFun :=
    ((isManifold_antipodalOrbitSpace (n := n)
      (EuclideanSpace ℝ (Fin (n + 1))) ω).2.2.contMDiff_comp_iff
        Quotient.mk_surjective le_rfl).1 contMDiff_antipodalOrbitSpaceHomeomorphPi_comp_mk
  contMDiff_invFun p := by
    obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen p
    have hU : Projectivization.affineOpen i ∈ 𝓝 p :=
      (Projectivization.isOpen_affineOpen i).mem_nhds hi
    have h1 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ω
        (Quotient.mk (orbitRel ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ∘
          affineUnitVector i ∘ Projectivization.affineChart i) p :=
      ((isManifold_antipodalOrbitSpace (n := n)
        (EuclideanSpace ℝ (Fin (n + 1))) ω).2.2.contMDiff.comp
        (contMDiff_affineUnitVector i)).contMDiffAt.comp p
          ((Projectivization.contMDiffOn_affineChart i ω).contMDiffAt hU)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU] with q hq
    refine (antipodalOrbitSpaceHomeomorphPi n).symm_apply_eq.2 ?_
    rw [Function.comp_apply, Function.comp_apply, antipodalOrbitSpaceHomeomorphPi_affineUnitVector]
    exact ((Projectivization.affineChart i).left_inv
      (by rwa [Projectivization.affineChart_source])).symm

/-- The diffeomorphism sends the orbit of `x` to the line spanned by `x`. -/
theorem antipodalOrbitSpaceDiffeomorph_mk
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    antipodalOrbitSpaceDiffeomorph n (Quotient.mk _ x) =
      Projectivization.mk ℝ x.1.ofLp (ofLp_ne_zero_of_mem_realSphere x) :=
  antipodalOrbitSpaceHomeomorphPi_mk x

end Lines

end TopComb
