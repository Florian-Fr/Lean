module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TopComb.TransformationGroups.SmoothActions.TwistedManifold

/-!
# Smooth equivariant vector bundles over homogeneous spaces

Let the Lie group `G` act smoothly on the manifold `B`. A differentiable `G`-vector bundle is a
smooth vector bundle `E → B` with a smooth action of `G` on the total space, such that every `g ∈ G`
maps the fibre over `x` linearly to the fibre over `g x` (T. tom Dieck, *Transformation Groups*, p.
67).

Let `G` be compact and transitive on `B`, let `b ∈ B` be a point with isotropy group `K`, and let
the representation `V` of `K` be identified with the fibre `E_b`. The map `[g, v] ↦ g v` is an
equivariant diffeomorphism of `G ×_K V` with the total space of `E`; it is linear on the fibres (p.
70). For continuous actions and vector bundles this is
`EquivariantVectorBundle.isHomeomorph_orbitFibreMap`.

* `IsSmoothEquivariantVectorBundle IG IB F E G`: differentiable `G`-vector bundles;
* `IsSmoothEquivariantVectorBundle.fibreEquiv`: the linear isomorphism `E_x ≅ E_{g x}` given by `g`;
* `fibreExtension`: the map `G ×_K V → E`, `[g, v] ↦ g v`;
* `fibreExtensionDiffeomorph`: for a homogeneous space `B` it is a diffeomorphism.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

section Definition

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G B]
  [MulAction G (TotalSpace F E)]

/-- **Differentiable `G`-vector bundles** (T. tom Dieck, *Transformation Groups*, p. 67). The Lie
group `G` acts on the total space of the smooth vector bundle `E → B` by a smooth map
`G × E → E`, and every `g ∈ G` maps the fibre over `x` linearly to the fibre over `g x`. -/
structure IsSmoothEquivariantVectorBundle : Prop where
  /-- The action on the total space is smooth. -/
  contMDiffSMul : ContMDiffSMul IG (IB.prod 𝓘(ℝ, F)) ∞ G (TotalSpace F E)
  /-- The translations are linear maps between the fibres. -/
  exists_linearMap (g : G) (x : B) : ∃ L : E x →ₗ[ℝ] E (g • x),
    ∀ v : E x, g • (⟨x, v⟩ : TotalSpace F E) = ⟨g • x, L v⟩

end Definition

namespace IsSmoothEquivariantVectorBundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G B]
  [MulAction G (TotalSpace F E)]

/-- The action on the total space covers the action on the base. -/
theorem proj_smul (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (e : TotalSpace F E) :
    (g • e).proj = g • e.proj := by
  obtain ⟨L, hL⟩ := h.exists_linearMap g e.proj
  exact congrArg TotalSpace.proj (hL e.2)

/-- The translation by `g` as a linear map between fibres. -/
def fibreMap (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (x : B) :
    E x →ₗ[ℝ] E (g • x) :=
  (h.exists_linearMap g x).choose

/-- The linear map `fibreMap` is given by the action on the total space. -/
theorem smul_mk (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (x : B) (v : E x) :
    g • (⟨x, v⟩ : TotalSpace F E) = ⟨g • x, h.fibreMap g x v⟩ :=
  (h.exists_linearMap g x).choose_spec v

/-- The translation by `g` is a bijection between fibres. -/
theorem bijective_fibreMap (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (x : B) :
    Bijective (h.fibreMap g x) := by
  refine ⟨fun v w hvw ↦ ?_, fun w ↦ ?_⟩
  · have h1 : g • (⟨x, v⟩ : TotalSpace F E) = g • ⟨x, w⟩ := by rw [h.smul_mk, h.smul_mk, hvw]
    exact TotalSpace.mk_injective x (smul_left_cancel g h1)
  · have h1 : (g⁻¹ • (⟨g • x, w⟩ : TotalSpace F E)).proj = x := by
      rw [h.proj_smul, inv_smul_smul]
    obtain ⟨v, hv⟩ : ∃ v : E x, g⁻¹ • (⟨g • x, w⟩ : TotalSpace F E) = ⟨x, v⟩ := by
      generalize g⁻¹ • (⟨g • x, w⟩ : TotalSpace F E) = e at h1
      subst h1
      exact ⟨e.2, rfl⟩
    refine ⟨v, TotalSpace.mk_injective (F := F) (g • x) ?_⟩
    rw [← h.smul_mk, ← hv, smul_inv_smul]

/-- **The linear isomorphism `E_x ≅ E_{g x}`** given by the translation with `g`. -/
def fibreEquiv (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (x : B) :
    E x ≃ₗ[ℝ] E (g • x) :=
  LinearEquiv.ofBijective (h.fibreMap g x) (h.bijective_fibreMap g x)

/-- The isomorphism `fibreEquiv` is given by the action on the total space. -/
theorem mk_fibreEquiv (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (x : B)
    (v : E x) : (⟨g • x, h.fibreEquiv g x v⟩ : TotalSpace F E) = g • ⟨x, v⟩ :=
  (h.smul_mk g x v).symm

end IsSmoothEquivariantVectorBundle

/-! ### Bundles over homogeneous spaces -/

section Extension

variable {B F : Type*} {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  {G : Type*} [Group G] [MulAction G (TotalSpace F E)] {K : Subgroup G}
  {V : Type*} [AddCommGroup V] [Module ℝ V] [DistribMulAction K V] {b : B}
  (L : V ≃ₗ[ℝ] E b)
  (hL : ∀ (k : K) (v : V), (⟨b, L (k • v)⟩ : TotalSpace F E) = (k : G) • ⟨b, L v⟩)

/-- The map `G ×_K V → E`, `[g, v] ↦ g v`, for a representation `V` of `K` which is identified with
the fibre of `E` over the point `b`. -/
def fibreExtension : TwistedProduct K V → TotalSpace F E :=
  lift (fun g v ↦ g • ⟨b, L v⟩) fun g k v ↦ by rw [hL, mul_smul]

@[simp]
theorem fibreExtension_mk (g : G) (v : V) :
    fibreExtension L hL (TwistedProduct.mk g v) = g • ⟨b, L v⟩ :=
  lift_mk _ _ _ _

/-- The map `[g, v] ↦ g v` is equivariant. -/
theorem fibreExtension_smul (g : G) (z : TwistedProduct K V) :
    fibreExtension L hL (g • z) = g • fibreExtension L hL z := by
  obtain ⟨g', v, rfl⟩ := mk_surjective z
  rw [smul_mk, fibreExtension_mk, fibreExtension_mk, mul_smul]

end Extension

section Homogeneous

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [MulAction G B] [MulAction G (TotalSpace F E)]
  {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction K V] {b : B} (L : V ≃ₗ[ℝ] E b)
  (hL : ∀ (k : K) (v : V), (⟨b, L (k • v)⟩ : TotalSpace F E) = (k : G) • ⟨b, L v⟩)

/-- The map `[g, v] ↦ g v` covers `g ↦ g b`. -/
theorem proj_fibreExtension_mk (h : IsSmoothEquivariantVectorBundle IG IB F E G) (g : G) (v : V) :
    (fibreExtension L hL (TwistedProduct.mk g v)).proj = g • b := by
  rw [fibreExtension_mk, h.proj_smul]

/-- If `K` is the isotropy group of `b` and `G` is transitive on the base, then `[g, v] ↦ g v` is a
bijection from `G ×_K V` to the total space. -/
theorem bijective_fibreExtension (h : IsSmoothEquivariantVectorBundle IG IB F E G)
    (hK : ∀ g : G, g • b = b → g ∈ K) (htrans : ∀ x : B, ∃ g : G, g • b = x) :
    Bijective (fibreExtension L hL) := by
  refine ⟨fun z w hzw ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨g, v, rfl⟩ := mk_surjective z
    obtain ⟨g', w, rfl⟩ := mk_surjective w
    have h1 := congrArg TotalSpace.proj hzw
    rw [proj_fibreExtension_mk L hL h, proj_fibreExtension_mk L hL h] at h1
    have h2 : g'⁻¹ * g ∈ K := hK _ (by rw [mul_smul, h1, inv_smul_smul])
    rw [fibreExtension_mk, fibreExtension_mk, ← inv_smul_eq_iff, smul_smul] at hzw
    have h3 : (⟨b, L ((⟨_, h2⟩ : K) • v)⟩ : TotalSpace F E) = ⟨b, L w⟩ := (hL _ v).trans hzw
    have h4 := L.injective (TotalSpace.mk_injective b h3)
    rw [← h4]
    exact (mk_eq_mk_iff.2 ⟨⟨_, h2⟩, by simp, rfl⟩).symm
  · obtain ⟨x, e⟩ := e
    obtain ⟨g, rfl⟩ := htrans x
    refine ⟨TwistedProduct.mk g (L.symm ((h.fibreEquiv g b).symm e)), ?_⟩
    rw [fibreExtension_mk, L.apply_symm_apply, ← h.mk_fibreEquiv, LinearEquiv.apply_symm_apply]

variable [FiniteDimensional ℝ EG] [IG.Boundaryless] [LieGroup IG ∞ G] [T2Space G]
  [CompactSpace G] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [FiniteDimensional ℝ V]
  {hK : IsClosed (K : Set G)} (hV : IsSmoothSubgroupAction IG 𝓘(ℝ, V) V hK)

include hV in
/-- The map `[g, v] ↦ g v` is smooth. -/
theorem contMDiff_fibreExtension (h : IsSmoothEquivariantVectorBundle IG IB F E G) :
    letI := smoothChartedSpace IG hV
    ContMDiff 𝓘(ℝ, SmoothModelSpace IG K V) (IB.prod 𝓘(ℝ, F)) ∞ (fibreExtension L hL) := by
  have := h.contMDiffSMul
  refine (contMDiff_iff_comp_mk' IG hV).2 ?_
  simp only [fibreExtension_mk]
  have h1 : ContMDiff 𝓘(ℝ, V) (IB.prod 𝓘(ℝ, F)) ∞ fun v : V ↦ (⟨b, L v⟩ : TotalSpace F E) := by
    let e := trivializationAt F E b
    have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
    refine fun v ↦ (e.contMDiffAt_iff (IB := IB) (e.mem_source.2 hb)).2 ⟨contMDiffAt_const, ?_⟩
    let D : V →ₗ[ℝ] F := (e.linearMapAt ℝ b).comp L.toLinearMap
    have hD : ContDiff ℝ ∞ D := (LinearMap.toContinuousLinearMap D).contDiff
    refine (hD.contMDiff v).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
    exact (congrFun (e.coe_linearMapAt_of_mem hb) (L w)).symm
  exact contMDiff_fst.smul (h1.comp contMDiff_snd)

include hV in
/-- If `G → B`, `g ↦ g b`, is a surjective submersion with isotropy group `K`, then the inverse of
the bijection `[g, v] ↦ g v` is smooth. -/
theorem contMDiff_symm_fibreExtension (h : IsSmoothEquivariantVectorBundle IG IB F E G)
    (hstab : ∀ g : G, g • b = b → g ∈ K) (htrans : ∀ x : B, ∃ g : G, g • b = x)
    (hsub : IsSubmersion IG IB ∞ fun g : G ↦ g • b) :
    letI := smoothChartedSpace IG hV
    ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, SmoothModelSpace IG K V) ∞
      (Equiv.ofBijective _ (bijective_fibreExtension L hL h hstab htrans)).symm := by
  let _ := smoothChartedSpace IG hV
  have := h.contMDiffSMul
  intro e₀
  -- Near `e₀` the inverse is `e ↦ [s(p e), s(p e)⁻¹ e]` for a local section `s` of `G → B`.
  obtain ⟨U, hU, h0U, s, hs, hsec⟩ := hsub.exists_contMDiffOn_section_of_surjective htrans e₀.proj
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have : FiniteDimensional ℝ F := (L.trans (e.linearEquivAt ℝ b hb)).finiteDimensional
  let D : F →ₗ[ℝ] V := L.symm.toLinearMap.comp (e.symmₗ ℝ b)
  have hD : ContDiff ℝ ∞ D := (LinearMap.toContinuousLinearMap D).contDiff
  let t : TotalSpace F E → TotalSpace F E := fun e ↦ (s e.proj)⁻¹ • e
  have hproj : ∀ᶠ e in 𝓝 e₀, e.proj ∈ U :=
    (FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds (hU.mem_nhds h0U)
  have ht : ∀ e : TotalSpace F E, e.proj ∈ U → (t e).proj = b := fun e he ↦ by
    rw [h.proj_smul, inv_smul_eq_iff, hsec _ he]
  have hs0 : ContMDiffAt (IB.prod 𝓘(ℝ, F)) IG ∞ (fun e : TotalSpace F E ↦ s e.proj) e₀ :=
    (hs.contMDiffAt (hU.mem_nhds h0U)).comp e₀ (Bundle.contMDiffAt_proj E)
  have htsm : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ t e₀ :=
    hs0.inv.smul contMDiffAt_id
  have h2 : ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun x ↦ (e (t x)).2) e₀ :=
    ((e.contMDiffAt_iff (IB := IB) (e.mem_source.2 (by rw [ht _ h0U]; exact hb))).1 htsm).2
  have h3 : ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, SmoothModelSpace IG K V) ∞
      (fun x ↦ (TwistedProduct.mk (s x.proj) (D (e (t x)).2) : TwistedProduct K V)) e₀ :=
    (contMDiff_mk' IG hV).contMDiffAt.comp e₀ (hs0.prodMk (hD.contMDiff.contMDiffAt.comp e₀ h2))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hproj] with x hx
  refine (Equiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (fibreExtension_mk L hL _ _).symm
  rw [← inv_smul_eq_iff]
  change t x = _
  have hx' := ht x hx
  generalize t x = y at hx'
  obtain ⟨y, w⟩ := y
  subst hx'
  congr 1
  change w = L (L.symm (e.symmₗ ℝ y (e ⟨y, w⟩).2))
  rw [L.apply_symm_apply]
  exact (e.symmₗ_linearMapAt hb w).symm.trans
    (congrArg (e.symmₗ ℝ y) (congrFun (e.coe_linearMapAt_of_mem hb) w))

/-- **Equivariant bundles over homogeneous spaces** (T. tom Dieck, *Transformation Groups*, p. 70).
Let `E → B` be a differentiable `G`-vector bundle, let `G → B`, `g ↦ g b`, be a surjective
submersion with isotropy group `K`, and let the representation `V` of `K` be identified with the
fibre `E_b`. Then `[g, v] ↦ g v` is a diffeomorphism of `G ×_K V` with the total space of `E`. -/
def fibreExtensionDiffeomorph (h : IsSmoothEquivariantVectorBundle IG IB F E G)
    (hstab : ∀ g : G, g • b = b → g ∈ K) (htrans : ∀ x : B, ∃ g : G, g • b = x)
    (hsub : IsSubmersion IG IB ∞ fun g : G ↦ g • b) :
    letI := smoothChartedSpace IG hV
    TwistedProduct K V ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace IG K V), IB.prod 𝓘(ℝ, F)⟯ TotalSpace F E :=
  letI := smoothChartedSpace IG hV
  { toEquiv := Equiv.ofBijective _ (bijective_fibreExtension L hL h hstab htrans)
    contMDiff_toFun := contMDiff_fibreExtension L hL hV h
    contMDiff_invFun := contMDiff_symm_fibreExtension L hL hV h hstab htrans hsub }

/-- The diffeomorphism `fibreExtensionDiffeomorph` is the map `[g, v] ↦ g v`. -/
theorem fibreExtensionDiffeomorph_apply (h : IsSmoothEquivariantVectorBundle IG IB F E G)
    (hstab : ∀ g : G, g • b = b → g ∈ K) (htrans : ∀ x : B, ∃ g : G, g • b = x)
    (hsub : IsSubmersion IG IB ∞ fun g : G ↦ g • b) (z : TwistedProduct K V) :
    letI := smoothChartedSpace IG hV
    fibreExtensionDiffeomorph L hL hV h hstab htrans hsub z = fibreExtension L hL z :=
  rfl

end Homogeneous

end TopComb
