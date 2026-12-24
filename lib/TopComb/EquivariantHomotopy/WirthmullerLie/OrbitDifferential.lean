module

public import TopComb.EquivariantHomotopy.WirthmullerLie.TubeCriterion
public import TopComb.CompactLie.Orthogonal
public import TopComb.TransformationGroups.OrthogonalAction
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.Subgroup.CartanChart

/-!
# Orbits of linear actions of Lie groups

Let `G` be a Lie group and `V` a finite-dimensional representation of `G` with continuous action.

* `TopComb.contMDiff_actionHom`: the homomorphism `G → GL(V)` is smooth.
* `TopComb.orbitDifferential`: the differential `𝔤 → V`, `X ↦ d/dt exp(tX) v`, of the orbit map of
  a point `v`. Its kernel is the Lie algebra of the isotropy group of `v`
  (`TopComb.orbitDifferential_eq_zero_iff`), and it is equivariant with respect to the adjoint
  action of the isotropy group (`TopComb.orbitDifferential_Ad`).
* `TopComb.exists_isCompl_of_compactSpace`: an invariant subspace of a representation of a compact
  group has an invariant complement.

These are the facts on the tangent spaces of orbits which enter the construction of equivariant
tubular neighbourhoods of the orbits `G/H ⊂ V`; see T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, I (5.6) and p. 148.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Manifold TauCeti TauCeti.Lie

open scoped ContDiff Manifold InnerProductSpace

namespace TopComb

/-! ### Invariant complements -/

section Complement

variable {K : Type*} [Group K]

variable (K) in
/-- The homomorphism from `K` to the continuous endomorphisms of a representation `V`. -/
def actionHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction K V] [SMulCommClass K ℝ V] : K →* (V →L[ℝ] V) where
  toFun g := LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ V g)
  map_one' := ContinuousLinearMap.ext fun v ↦ one_smul K v
  map_mul' g h := ContinuousLinearMap.ext fun v ↦ mul_smul g h v

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V]

theorem actionHom_apply (g : K) (v : V) : actionHom K V g v = g • v := rfl

theorem continuous_actionHom [TopologicalSpace K] [ContinuousSMul K V] :
    Continuous (actionHom K V) :=
  continuous_clm_apply.2 fun v ↦
    (continuous_id.smul continuous_const : Continuous fun g : K ↦ g • v)

/-- **Invariant complements.** An invariant subspace of a finite-dimensional representation of a
compact group has an invariant complement. -/
theorem exists_isCompl_of_compactSpace [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [ContinuousSMul K V] (P : Submodule ℝ V) (hP : ∀ (k : K), ∀ p ∈ P, k • p ∈ P) :
    ∃ Q : Submodule ℝ V, IsCompl P Q ∧ ∀ (k : K), ∀ q ∈ Q, k • q ∈ Q := by
  obtain ⟨e, ψ, -, hψ⟩ := exists_orthogonalHom_of_contRepresentation
    (ContRepresentation.ofMonoidHom (actionHom K V)) continuous_actionHom
  have hψ' : ∀ (k : K) (v : V), orthogonalOp ψ k (e v) = e (k • v) := hψ
  let f := Submodule.orderIsoMapComap e.toLinearEquiv
  refine ⟨f.symm (f P)ᗮ, ?_, fun k q hq ↦ ?_⟩
  · rw [f.isCompl_iff, f.apply_symm_apply]
    exact Submodule.isCompl_orthogonal (𝕜 := ℝ) (f P)
  · change e (k • q) ∈ (f P)ᗮ
    replace hq : e q ∈ (f P)ᗮ := hq
    rw [Submodule.mem_orthogonal] at hq ⊢
    rintro _ ⟨p, hp, rfl⟩
    have h1 : e.toLinearEquiv p = orthogonalOp ψ k (e (k⁻¹ • p)) := by
      rw [hψ', smul_inv_smul]
      rfl
    have h2 := ContinuousLinearMap.inner_map_map_of_mem_unitary (orthogonalOp_mem_unitary ψ k)
      (e (k⁻¹ • p)) (e q)
    change ⟪e.toLinearEquiv p, _⟫_ℝ = 0
    rw [← hψ', h1, h2]
    exact hq _ ⟨k⁻¹ • p, hP _ p hp, rfl⟩

end Complement

/-! ### The differential of the orbit map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Automatic smoothness**: the homomorphism `G → GL(V)` of a continuous finite-dimensional
representation of a Lie group is smooth. -/
theorem contMDiff_actionHom : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (actionHom G V) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h : Continuous (actionHom G V).toHomUnits := by
    refine Units.continuous_iff.2 ⟨continuous_actionHom, ?_⟩
    simp_rw [← map_inv]
    exact continuous_actionHom.comp continuous_inv
  exact Units.contMDiff_val.comp (contMDiff_of_continuous_monoidHom (I' := 𝓘(ℝ, V →L[ℝ] V))
    (actionHom G V).toHomUnits h)

variable [T2Space G]

/-- The differential `X ↦ d/dt exp(tX) v` at the unit element of the orbit map of `v`, as a linear
map on the Lie algebra of `G`. -/
def orbitDifferential (v : V) : LeftInvariantDerivation I G →ₗ[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V v).toLinearMap ∘ₗ
    (fderiv ℝ (fun X : LeftInvariantDerivation I G ↦
      actionHom G V (lieExp (I := I) X)) 0).toLinearMap

theorem contDiff_actionHom_lieExp :
    ContDiff ℝ ∞ (fun X : LeftInvariantDerivation I G ↦ actionHom G V (lieExp (I := I) X)) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [← contMDiff_iff_contDiff]
  exact (contMDiff_actionHom I).comp contMDiff_lieExp

theorem hasDerivAt_orbitDifferential (v : V) (X : LeftInvariantDerivation I G) :
    HasDerivAt (fun t : ℝ ↦ lieExp (I := I) (t • X) • v) (orbitDifferential I v X) 0 := by
  let A := fun X : LeftInvariantDerivation I G ↦ actionHom G V (lieExp (I := I) X)
  have hl : HasDerivAt (fun t : ℝ ↦ t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hA : HasFDerivAt A (fderiv ℝ A 0) ((fun t : ℝ ↦ t • X) 0) := by
    change HasFDerivAt A (fderiv ℝ A 0) ((0 : ℝ) • X)
    rw [zero_smul]
    exact ((contDiff_actionHom_lieExp I (V := V)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have h0 : HasDerivAt (A ∘ fun t : ℝ ↦ t • X) (fderiv ℝ A 0 X) 0 := hA.comp_hasDerivAt (0 : ℝ) hl
  have h : HasDerivAt (fun t : ℝ ↦ (A ∘ fun t : ℝ ↦ t • X) t v) (fderiv ℝ A 0 X v) 0 := by
    have h1 := h0.clm_apply (hasDerivAt_const (0 : ℝ) v)
    rwa [map_zero, add_zero] at h1
  exact h

theorem hasDerivAt_orbitDifferential_of_eq (v : V) (X : LeftInvariantDerivation I G) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lieExp (I := I) (t • X) • v)
      (lieExp (I := I) (t₀ • X) • orbitDifferential I v X) t₀ := by
  have h1 : (fun t : ℝ ↦ lieExp (I := I) (t • X) • v) =
      fun t ↦ actionHom G V (lieExp (I := I) (t₀ • X)) (lieExp (I := I) ((t - t₀) • X) • v) := by
    funext t
    rw [actionHom_apply, ← mul_smul, ← lieExp_add_smul, add_sub_cancel]
  have h2 : HasDerivAt (fun t : ℝ ↦ lieExp (I := I) ((t - t₀) • X) • v)
      (orbitDifferential I v X) t₀ :=
    HasDerivAt.comp_sub_const (f := fun t : ℝ ↦ lieExp (I := I) (t • X) • v) t₀ t₀
      (by rw [sub_self]; exact hasDerivAt_orbitDifferential I v X)
  rw [h1]
  exact (actionHom G V (lieExp (I := I) (t₀ • X))).hasFDerivAt.comp_hasDerivAt t₀ h2

/-- **The kernel of the differential of the orbit map** of `v` is the Lie algebra of the isotropy
group `H` of `v`. -/
theorem orbitDifferential_eq_zero_iff {H : Subgroup G} {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H)
    (X : LeftInvariantDerivation I G) :
    orbitDifferential I v X = 0 ↔ X ∈ lieSubalgebraOfSubgroup (I := I) H := by
  have hH : IsClosed (H : Set G) := by
    have h : (H : Set G) = {g : G | g • v = v} := Set.ext fun g ↦ (hv g).symm
    rw [h]
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  rw [mem_lieSubalgebraOfSubgroup hH]
  constructor
  · intro hX t
    rw [← hv]
    have hd := hasDerivAt_orbitDifferential_of_eq I v X
    have hc := is_const_of_deriv_eq_zero (f := fun t : ℝ ↦ lieExp (I := I) (t • X) • v)
      (fun t ↦ (hd t).differentiableAt) (fun t ↦ by rw [(hd t).deriv, hX, smul_zero]) t 0
    simpa only [zero_smul, lieExp_zero, one_smul] using hc
  · intro hX
    have h0 : (fun t : ℝ ↦ lieExp (I := I) (t • X) • v) = fun _ ↦ v :=
      funext fun t ↦ (hv _).2 (hX t)
    have h := hasDerivAt_orbitDifferential I v X
    rw [h0] at h
    exact h.unique (hasDerivAt_const 0 v)

/-- The differential of the orbit map of `v` is equivariant with respect to the isotropy group of
`v`, which acts on the Lie algebra by the adjoint action. -/
theorem orbitDifferential_Ad {v : V} {h : G} (hh : h • v = v) (X : LeftInvariantDerivation I G) :
    orbitDifferential I v (Ad (I := I) h X) = h • orbitDifferential I v X := by
  refine (hasDerivAt_orbitDifferential I v _).unique ?_
  have h1 := (actionHom G V h).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_orbitDifferential I v X)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  change lieExp (I := I) (t • Ad (I := I) h X) • v = h • lieExp (I := I) (t • X) • v
  rw [← map_smul, ← conj_lieExp, mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm]

end TopComb
