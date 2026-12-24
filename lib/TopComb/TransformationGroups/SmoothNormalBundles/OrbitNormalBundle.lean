module

public import TopComb.TransformationGroups.SmoothActions.Strata
public import TopComb.TransformationGroups.SmoothNormalBundles.EquivariantNormalBundle
public import TopComb.TransformationGroups.VectorBundle.Induction

/-!
# The normal bundle of an orbit

Let the compact Lie group `G` act smoothly on `M` and let `x ∈ M`. The orbit `Gx` is a submanifold
of `M`, its tangent space at `x` is the space of the velocities of the action, and the normal
bundle `ν(Gx, M)` is isomorphic, as a `G`-vector bundle, to `G ×_{G_x} S_x`, where
`S_x = T_x M / T_x(Gx)` is the slice representation (T. tom Dieck, *Transformation Groups*, p. 70).

* `EquivariantVectorBundle.orbitFibreMap`, `EquivariantVectorBundle.localObjectIsoInduced`: for a
  `G`-vector bundle `E` over `X` and a point `x`, fixed by `H`, whose fibre is the representation
  `V` of `H`, the map `G ×_H V → E`, `[g, v] ↦ g v`, identifies `G ×_H V` with the bundle over
  `G/H` induced from `E` along `g H ↦ g x`;
* `isSmoothSubmanifold_orbit`: orbits are submanifolds; `subsetTangentSpace_orbit`: their tangent
  spaces;
* `orbitNormalBundle I IM x`: the normal bundle of `Gx`, as a `G`-vector bundle;
* `orbitNormalBundleIso`: it is isomorphic to `G ×_{G_x} S_x` over `G/G_x ≅ Gx`;
* `exists_homeomorph_orbitNormalBundle`: the equivariant homeomorphism of the total spaces,
  `[g, v] ↦ dg(v)`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

open LinearBundle TwistedProduct

universe u v w t

/-! ### Equivariant vector bundles along an orbit -/

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The equivariant map `G/H → X`, `g H ↦ g x`, for a point `x` that is fixed by `H`. -/
def cosetsToSpace {H : Subgroup G} {x : X} (hx : ∀ h : H, (h : G) • x = x) :
    EquivariantMap G (G ⧸ H) X where
  toFun := Quotient.lift (fun g : G ↦ g • x) fun a b hab ↦ by
    have h : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    have h1 := hx ⟨_, h⟩
    change (a⁻¹ * b) • x = x at h1
    rw [mul_smul, inv_smul_eq_iff] at h1
    exact h1.symm
  continuous_toFun := continuous_quot_lift _ (continuous_id.smul continuous_const)
  map_smul' g q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact mul_smul g a x

omit [IsTopologicalGroup G] in
@[simp]
theorem cosetsToSpace_coe {H : Subgroup G} {x : X} (hx : ∀ h : H, (h : G) • x = x) (g : G) :
    cosetsToSpace hx (g : G ⧸ H) = g • x :=
  rfl

variable (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) {H : Subgroup G} {x : X}
  {V : Type v} [AddCommGroup V] [Module 𝕜 V] [DistribMulAction H V]

/-- The map `G ×_H V → E`, `[g, v] ↦ g v`, for a `G`-vector bundle `E` and a representation `V`
of `H` that is identified with the fibre of `E` over `x`. -/
def orbitFibreMap (L : V ≃ₗ[𝕜] E.Fiber x)
    (hL : ∀ (h : H) (v : V), (⟨x, L (h • v)⟩ : E.Total) = (h : G) • ⟨x, L v⟩) :
    TwistedProduct H V → E.Total :=
  lift (fun g v ↦ g • ⟨x, L v⟩) fun g h v ↦ by rw [hL, mul_smul]

variable (L : V ≃ₗ[𝕜] E.Fiber x)
  (hL : ∀ (h : H) (v : V), (⟨x, L (h • v)⟩ : E.Total) = (h : G) • ⟨x, L v⟩)

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul G X] in
@[simp]
theorem orbitFibreMap_mk (g : G) (v : V) :
    E.orbitFibreMap L hL (TwistedProduct.mk g v) = g • ⟨x, L v⟩ :=
  lift_mk _ _ _ _

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The map `[g, v] ↦ g v` is equivariant. -/
theorem orbitFibreMap_smul (g : G) (z : TwistedProduct H V) :
    E.orbitFibreMap L hL (g • z) = g • E.orbitFibreMap L hL z := by
  obtain ⟨g', v, rfl⟩ := mk_surjective z
  rw [smul_mk, orbitFibreMap_mk, orbitFibreMap_mk, mul_smul]

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V]

omit [ContinuousSMul G X] in
/-- The map `[g, v] ↦ g v` is continuous. -/
theorem continuous_orbitFibreMap : Continuous (E.orbitFibreMap L hL) := by
  have hLc : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  exact continuous_lift (continuous_fst.smul ((E.continuous_mk x).comp (hLc.comp continuous_snd)))

variable [SMulCommClass H 𝕜 V] [ContinuousSMul H V]

/-- **`G`-vector bundles along an orbit.** Let `E` be a `G`-vector bundle over `X`, and let `x` be a
point fixed by `H` such that the fibre of `E` over `x` is the representation `V` of `H`. The map
`[g, v] ↦ g v` defines an isomorphism of `G ×_H V` with the `G`-vector bundle over `G/H` induced
from `E` along `g H ↦ g x`. -/
def localObjectIsoInduced (hx : ∀ h : H, (h : G) • x = x) (hs : HasLocalSection H) :
    localObject 𝕜 V hs ≅ E.induced (cosetsToSpace hx) :=
  isoInduced _ (fun e ↦ E.orbitFibreMap L hL (localObjectHomeomorph 𝕜 V hs e))
    ((E.continuous_orbitFibreMap L hL).comp (Homeomorph.continuous _))
    (fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨L', hL'⟩ := exists_localObject_fiber (𝕜 := 𝕜) V hs g
      obtain ⟨M, hM⟩ := E.linearEquivAt_smul_of_eq (g := g) (x := x)
        (y := cosetsToSpace hx (g : G ⧸ H)) rfl
      refine ⟨L'.symm.trans (L.trans M), fun v ↦ ?_⟩
      have h1 := hL' (L'.symm v)
      rw [L'.apply_symm_apply, Homeomorph.symm_apply_eq] at h1
      refine (congrArg (E.orbitFibreMap L hL) h1.symm).trans ?_
      rw [orbitFibreMap_mk]
      exact hM _)
    fun g e ↦ by rw [localObjectHomeomorph_smul, orbitFibreMap_smul]

/-- The isomorphism `localObjectIsoInduced` is given by `[g, v] ↦ g v`. -/
theorem inducedTo_localObjectIsoInduced (hx : ∀ h : H, (h : G) • x = x) (hs : HasLocalSection H)
    (g : G) (v : V) :
    inducedTo _ _ (total (E.localObjectIsoInduced L hL hx hs).hom
      ((localObjectHomeomorph 𝕜 V hs).symm (TwistedProduct.mk g v))) = g • ⟨x, L v⟩ := by
  refine (inducedTo_total_isoInduced _ _ _ _ _).trans ?_
  rw [Homeomorph.apply_symm_apply, orbitFibreMap_mk]

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- If `f : Y → X` is an equivariant homeomorphism, then the canonical map from the total space of
the induced bundle `f*E` to the total space of `E` is a homeomorphism. -/
theorem isHomeomorph_inducedTo {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G Y X) (hf : IsHomeomorph f) :
    IsHomeomorph (E.inducedTo f) := by
  let e := hf.homeomorph
  have he : ∀ y, f (e.symm y) = y := fun y ↦ e.apply_symm_apply y
  have he' : ∀ y, e.symm (f y) = y := fun y ↦ e.symm_apply_apply y
  let j : (E.induced f).Total ≃ₜ E.Total :=
    { toFun := E.inducedTo f
      invFun := fun p ↦ E.toInduced f (e.symm p.proj) p (he _).symm
      left_inv := fun p ↦ induced_ext (by
        rw [proj_toInduced, proj_inducedTo, he']) (by rw [inducedTo_toInduced])
      right_inv := fun p ↦ by rw [inducedTo_toInduced]
      continuous_toFun := E.continuous_inducedTo f
      continuous_invFun := continuous_induced_iff.2
        ⟨e.symm.continuous.comp E.continuous_proj,
          continuous_id.congr fun p ↦ (E.inducedTo_toInduced f _ _ _).symm⟩ }
  exact j.isHomeomorph

/-- If `g H ↦ g x` is a homeomorphism `G/H → X`, then `[g, v] ↦ g v` is a homeomorphism
`G ×_H V → E`. -/
theorem isHomeomorph_orbitFibreMap (hx : ∀ h : H, (h : G) • x = x) (hs : HasLocalSection H)
    (h : IsHomeomorph (cosetsToSpace hx)) : IsHomeomorph (E.orbitFibreMap L hL) := by
  have h1 : E.orbitFibreMap L hL = E.inducedTo (cosetsToSpace hx) ∘
      ((localObjectHomeomorph 𝕜 V hs).symm.trans
        (totalHomeomorph (E.localObjectIsoInduced L hL hx hs))) := by
    funext z
    obtain ⟨g, v, rfl⟩ := mk_surjective z
    rw [orbitFibreMap_mk]
    exact (E.inducedTo_localObjectIsoInduced L hL hx hs g v).symm
  rw [h1]
  exact (E.isHomeomorph_inducedTo _ h).comp (Homeomorph.isHomeomorph _)

end EquivariantVectorBundle

/-! ### Orbits as submanifolds -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

omit [SecondCountableTopology M] in
variable {I IM} in
/-- In a smooth tube `φ : G ×_{G_x} V → M` with `φ[e, 0] = x` the points of the orbit of `x` are the
points `φ[g, 0]`; the orbit is a submanifold near `x` of the dimension of `G ⧸ G_x`. -/
theorem IsSmoothTube.isSubmanifoldAt_orbit {x : M} {hx : IsClosed (stabilizer G x : Set G)}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction (stabilizer G x) V] {hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hx}
    {φ : TwistedProduct (stabilizer G x) V → M} (hφ : IsSmoothTube I IM hV φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) :
    IsSubmanifoldAt IM (orbit G x) x
      (finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G x))) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hx
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hx
  obtain ⟨s, hs, hΘ⟩ := hφ.exists_isLocalDiffeomorphAt_prod h0
  have h := (isSubmanifoldAt_prod (IN := 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)))
    (⊥ : Submodule ℝ V)
    (((1 : G) : G ⧸ stabilizer G x), (0 : V))).of_isLocalDiffeomorphAt
      (A := orbit G x) hΘ (.of_forall fun p ↦ by
        change p.2 ∈ (⊥ : Submodule ℝ V) ↔ s p.1 • φ (TwistedProduct.mk 1 p.2) ∈ orbit G x
        rw [Submodule.mem_bot, ← hφ.apply_mk]
        constructor
        · intro hp
          rw [hp, hφ.apply_mk, h0]
          exact mem_orbit x _
        · rintro ⟨g, hg⟩
          have h1 : φ (TwistedProduct.mk g 0) = φ (TwistedProduct.mk (s p.1) p.2) := by
            rw [hφ.apply_mk, h0]
            exact hg
          obtain ⟨k, -, hk⟩ := mk_eq_mk_iff.1 (hφ.injective h1).symm
          rw [hk, smul_zero])
  rwa [hs, one_smul, h0, finrank_bot, add_zero] at h

include I in
/-- The dimension of an orbit `Gx` as a submanifold is the dimension of `G ⧸ G_x`. -/
theorem isSubmanifoldAt_orbit (x : M) :
    IsSubmanifoldAt IM (orbit G x) x
      (finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G x))) := by
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  exact hφ.isSubmanifoldAt_orbit h0

include I in
/-- **Orbits are submanifolds**: the orbit `Gx` of a smooth action of a compact Lie group is a
submanifold of `M`. -/
theorem isSmoothSubmanifold_orbit (x : M) : IsSmoothSubmanifold IM (orbit G x) := by
  intro y hy
  rw [← orbit_eq_iff.2 hy]
  exact ⟨_, isSubmanifoldAt_orbit I IM y⟩

section

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN) [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- The tangent space of the whole manifold is the space of all tangent vectors. -/
theorem subsetTangentSpace_univ (x : N) : subsetTangentSpace IN (univ : Set N) x = ⊤ := by
  have hf : IsLocalDiffeomorphAt IN 𝓘(ℝ, EN) ∞ (extChartAt IN x) x := by
    refine TauCeti.isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source x) ?_
    rw [(isOpen_extChartAt_target (I := IN) x).interior_eq]
    exact mem_extChartAt_target x
  refine eq_top_iff.2 fun v _ ↦ (mem_subsetTangentSpace_iff (mem_univ x) hf
    (L := (⊤ : Submodule ℝ EN)) (.of_forall fun z ↦ by simp)).2 trivial

end

/-- **The tangent space of an orbit.** The tangent space at `x` of the submanifold `Gx` consists of
the velocities at `x` of the action of the elements of the Lie algebra of `G`. -/
theorem subsetTangentSpace_orbit (x : M) :
    subsetTangentSpace IM (orbit G x) x = orbitTangentSubspace I IM G x := by
  have : FiniteDimensional ℝ (TangentSpace IM x) := inferInstanceAs (FiniteDimensional ℝ EM)
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_
  · obtain ⟨ξ, rfl⟩ := (mem_orbitTangentSubspace_iff I IM G).1 hv
    have horb : ContMDiff I IM ∞ (fun g : G ↦ g • x) := ContMDiffSMul.contMDiff_smul_const x
    have h1 := mfderiv_mem_subsetTangentSpace (A := (univ : Set G)) (B := orbit G x) (x := (1 : G))
      (horb.mdifferentiable (by simp) 1) (.of_forall fun g _ ↦ mem_orbit x g)
      (v := ξ) (by rw [subsetTangentSpace_univ]; exact Submodule.mem_top)
    have h2 : ∀ y : M, y = x → ∀ w : EM,
        w ∈ (subsetTangentSpace IM (orbit G x) y : Submodule ℝ EM) →
          w ∈ (subsetTangentSpace IM (orbit G x) x : Submodule ℝ EM) := by
      rintro y rfl w hw
      exact hw
    rw [fundamentalVectorField_apply]
    exact h2 _ (one_smul G x) _ h1
  · rw [(isSubmanifoldAt_orbit I IM x).finrank_subsetTangentSpace (mem_orbit_self x)]
    exact (finrank_quotientModelSpace_stabilizer I IM x).symm

/-! ### The normal bundle of an orbit -/

/-- The orbit `Gx`, as an invariant subset of `X`. -/
def orbitSubMulAction (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) :
    SubMulAction G X where
  carrier := orbit G x
  smul_mem' g _ hy := mem_orbit_of_mem_orbit g hy

/-- The point `x` of the orbit `Gx`. -/
def orbitPoint (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) : orbitSubMulAction G x :=
  ⟨x, mem_orbit_self x⟩

/-- The point `x` of the orbit `Gx` is fixed by the isotropy group `G_x`. -/
theorem smul_orbitPoint {G X : Type*} [Group G] [MulAction G X] (x : X) (h : stabilizer G x) :
    (h : G) • orbitPoint G x = orbitPoint G x :=
  Subtype.ext h.2

/-- **The normal bundle of the orbit** `Gx` in the smooth `G`-manifold `M`, as a `G`-vector bundle
over `Gx`. -/
def orbitNormalBundle (x : M) : EquivariantVectorBundle ℝ G (orbitSubMulAction G x) :=
  equivariantNormalBundle I (A := orbitSubMulAction G x) (isSmoothSubmanifold_orbit I IM x)

/-- The fibre at `x` of the normal bundle of the orbit `Gx` is the space `T_x M / T_x(Gx)` of the
slice representation. -/
def orbitNormalFibreEquiv (x : M) :
    OrbitNormalSpace I IM G x ≃ₗ[ℝ] (orbitNormalBundle I IM (G := G) x).Fiber (orbitPoint G x) :=
  Submodule.quotEquivOfEq _ _ (subsetTangentSpace_orbit I IM x).symm

/-- The identification of the fibre with `T_x M / T_x(Gx)` sends classes to classes. -/
theorem orbitNormalFibreEquiv_mk (x : M) (v : TangentSpace IM x) :
    orbitNormalFibreEquiv I IM (G := G) x (mkOrbitNormal I IM G x v) = Submodule.Quotient.mk v :=
  rfl

/-- The identification of the fibre at `x` with `T_x M / T_x(Gx)` is equivariant for `G_x`. -/
theorem orbitNormalFibreEquiv_smul (x : M) (h : stabilizer G x) (u : OrbitNormalSpace I IM G x) :
    (⟨orbitPoint G x, orbitNormalFibreEquiv I IM x (h • u)⟩ : (orbitNormalBundle I IM x).Total) =
      (h : G) • ⟨orbitPoint G x, orbitNormalFibreEquiv I IM x u⟩ := by
  obtain ⟨v, rfl⟩ := mkOrbitNormal_surjective I IM G x u
  rw [smul_mkOrbitNormal, orbitNormalFibreEquiv_mk, orbitNormalFibreEquiv_mk]
  have hh : (h : G) • x = x := h.2
  have h1 := isotropyTangentRepresentation_apply_eq_mfderiv I IM G x h v
  have key : ∀ (y : M) (hy : y ∈ orbitSubMulAction G x) (w : EM), y = x →
      normalClass IM (orbitSubMulAction G x : Set M) ⟨⟨x, w⟩, mem_orbit_self x⟩ =
        normalClass IM (orbitSubMulAction G x : Set M) ⟨⟨y, w⟩, hy⟩ := by
    rintro y hy w rfl
    rfl
  refine (key ((h : G) • x) ((orbitSubMulAction G x).smul_mem _ (mem_orbit_self x)) _ hh).trans ?_
  refine congrArg (normalClass IM (orbitSubMulAction G x : Set M))
    (a₂ := ⟨⟨(h : G) • x, mfderiv IM IM (fun y : M ↦ (h : G) • y) x v⟩,
      (orbitSubMulAction G x).smul_mem _ (mem_orbit_self x)⟩) (Subtype.ext ?_)
  exact congrArg (fun w : EM ↦ (⟨(h : G) • x, w⟩ : TangentBundle IM M)) h1

omit [T2Space G] [SecondCountableTopology M] in
/-- The equivariant homeomorphism `G ⧸ G_x → Gx`, `g G_x ↦ g x`, onto the orbit. -/
theorem isHomeomorph_cosetsToSpace_orbitPoint [ContinuousSMul G M] (x : M) :
    IsHomeomorph (EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x)) := by
  have h : ⇑(EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x)) =
      quotientStabilizerHomeomorphOrbit (G := G) x := by
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (quotientStabilizerHomeomorphOrbit_mk x g).symm
  rw [h]
  exact Homeomorph.isHomeomorph _

/-- **The normal bundle of an orbit** (T. tom Dieck, *Transformation Groups*, p. 70). Let the
compact Lie group `G` act smoothly on `M` and let `x ∈ M`. The normal bundle of the submanifold
`Gx ⊆ M`, considered as a bundle over `G/G_x` through the homeomorphism `G/G_x ≅ Gx`,
`g G_x ↦ g x`, is isomorphic, as a `G`-vector bundle, to `G ×_{G_x} S_x`, where
`S_x = T_x M / T_x(Gx)` is the slice representation at `x`. -/
def orbitNormalBundleIso [IsTopologicalGroup G] [ContinuousSMul G M] (x : M) :
    EquivariantVectorBundle.localObject ℝ (OrbitNormalSpace I IM G x)
        (hasLocalSection_of_lieGroup I (isClosed_stabilizer_of_contMDiffSMul I IM x)) ≅
      (orbitNormalBundle I IM x).induced
        (EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x)) :=
  (orbitNormalBundle I IM x).localObjectIsoInduced (orbitNormalFibreEquiv I IM x)
    (orbitNormalFibreEquiv_smul I IM x) (smul_orbitPoint x) _

/-- **The total space of the normal bundle of an orbit** is equivariantly homeomorphic to
`G ×_{G_x} S_x`, where `S_x = T_x M / T_x(Gx)`; the homeomorphism sends `[g, u]` to `g u`, the image
of the class `u` of a tangent vector at `x` under the differential of the translation by `g`. -/
theorem exists_homeomorph_orbitNormalBundle [IsTopologicalGroup G] [ContinuousSMul G M] (x : M) :
    ∃ Φ : TwistedProduct (stabilizer G x) (OrbitNormalSpace I IM G x) ≃ₜ
        (orbitNormalBundle I IM (G := G) x).Total,
      (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧
      (∀ (g : G) (z), Φ (TwistedProduct.mk g z) =
        g • ⟨orbitPoint G x, orbitNormalFibreEquiv I IM x z⟩) ∧
      ∀ z, (Φ z).proj = EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x)
        (TwistedProduct.twistedProj z) := by
  have h := (orbitNormalBundle I IM (G := G) x).isHomeomorph_orbitFibreMap
    (orbitNormalFibreEquiv I IM x)
    (orbitNormalFibreEquiv_smul I IM x) (smul_orbitPoint x)
    (hasLocalSection_of_lieGroup I (isClosed_stabilizer_of_contMDiffSMul I IM x))
    (isHomeomorph_cosetsToSpace_orbitPoint x)
  refine ⟨h.homeomorph, EquivariantVectorBundle.orbitFibreMap_smul _ _
    (orbitNormalFibreEquiv_smul I IM x), EquivariantVectorBundle.orbitFibreMap_mk _ _
    (orbitNormalFibreEquiv_smul I IM x), fun z ↦ ?_⟩
  obtain ⟨g, u, rfl⟩ := mk_surjective z
  refine (congrArg TotalSpace.proj (EquivariantVectorBundle.orbitFibreMap_mk
    (orbitNormalBundle I IM (G := G) x) _ (orbitNormalFibreEquiv_smul I IM x) g u)).trans ?_
  rw [EquivariantVectorBundle.proj_smul, TwistedProduct.twistedProj_mk]
  rfl

end TopComb
