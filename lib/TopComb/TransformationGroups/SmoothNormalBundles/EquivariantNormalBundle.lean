module

public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TopComb.TransformationGroups.SmoothNormalBundles.NormalBundle
public import TopComb.TransformationGroups.VectorBundle.LocalObject

/-!
# Equivariant normal bundles

Let the Lie group `G` act smoothly on `M` and let `A` be an invariant submanifold of `M`. The
differentials of the translations define an action of `G` on the normal bundle `ν(A, M)`, which is a
`G`-vector bundle over `A` (T. tom Dieck, *Transformation Groups*, pp. 70–71).

* `submanifoldNormalMap`: the map `ν(A, M) → ν(B, N)` induced by a smooth map `g : M → N` with
  `g(A) ⊆ B`; it is continuous and linear on the fibres, and an isomorphism on the fibres if `g` is
  a local diffeomorphism and `A = g⁻¹(B)` (`linearEquivAt_submanifoldNormalMap`);
* `equivariantNormalBundle I hA`: the normal bundle of an invariant submanifold, as a `G`-vector
  bundle; `equivariantNormalBundle_smul`: the action;
* `equivariantNormalMap`: the map induced by an equivariant map, which is equivariant
  (`equivariantNormalMap_smul`);
* `equivariantNormalBundleIso`: for an equivariant local diffeomorphism `φ : M → N` the normal
  bundle of `φ⁻¹(B)` is induced from the normal bundle of `B`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module Filter

open scoped ContDiff Manifold

namespace TopComb

open LinearBundle

/-! ### The induced maps -/

section Maps

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {A : Set M} {B : Set N} {g : M → N}

/-- The linear map `T_x M / T_x A → T_{g(x)} N / T_{g(x)} B` induced by the differential of a
differentiable map `g : M → N` that maps `A` into `B`. -/
def submanifoldNormalSpaceMap (hg : MDifferentiable IM IN g) (hAB : MapsTo g A B) (x : M) :
    SubmanifoldNormalSpace IM A x →ₗ[ℝ] SubmanifoldNormalSpace IN B (g x) :=
  Submodule.mapQ _ _ (mfderiv IM IN g x).toLinearMap fun _ hv ↦
    mfderiv_mem_subsetTangentSpace (hg x) (.of_forall fun _ hz ↦ hAB hz) hv

/-- The map `ν(A, M) → ν(B, N)` of the normal bundles induced by the differential of a
differentiable map `g : M → N` that maps `A` into `B`. -/
def submanifoldNormalMap (hg : MDifferentiable IM IN g) (hAB : MapsTo g A B)
    (e : LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y)) :
    LinearBundle.Total (fun y : B ↦ SubmanifoldNormalSpace IN B y) :=
  ⟨⟨g e.proj, hAB e.proj.2⟩, submanifoldNormalSpaceMap hg hAB e.proj e.2⟩

variable (hg : MDifferentiable IM IN g) (hAB : MapsTo g A B)

/-- The induced map lies over `g`. -/
@[simp]
theorem coe_proj_submanifoldNormalMap
    (e : LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y)) :
    ((submanifoldNormalMap hg hAB e).proj : N) = g e.proj :=
  rfl

/-- The induced map sends the class of a tangent vector `v` to the class of `dg(v)`. -/
theorem submanifoldNormalMap_normalClass (p : {p : TangentBundle IM M // p.proj ∈ A}) :
    submanifoldNormalMap hg hAB (normalClass IM A p) =
      normalClass IN B ⟨tangentMap IM IN g p.1, hAB p.2⟩ :=
  rfl

/-- The induced map is linear on the fibres. -/
theorem linearAt_submanifoldNormalMap (x : A) :
    LinearAt ℝ (submanifoldNormalMap hg hAB) x ⟨g x, hAB x.2⟩ :=
  ⟨submanifoldNormalSpaceMap hg hAB x, fun _ ↦ rfl⟩

/-- **Local diffeomorphisms** induce isomorphisms of the normal spaces: if `g` is a local
diffeomorphism at `x` and, near `x`, the points of `A` are the points `z` with `g(z) ∈ B`, then
`T_x M / T_x A → T_{g(x)} N / T_{g(x)} B` is an isomorphism. -/
theorem linearEquivAt_submanifoldNormalMap (x : A) (hx : IsLocalDiffeomorphAt IM IN ∞ g x)
    (hA : ∀ᶠ z in 𝓝 (x : M), z ∈ A ↔ g z ∈ B) :
    LinearEquivAt ℝ (submanifoldNormalMap hg hAB) x ⟨g x, hAB x.2⟩ := by
  let e := hx.mfderivToContinuousLinearEquiv (n := ∞) (by simp)
  have he : ∀ v, e v = mfderiv IM IN g x v := fun v ↦ rfl
  have hbij : Bijective (submanifoldNormalSpaceMap hg hAB (x : M)) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun n hn ↦ ?_
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ n
      have h1 : mfderiv IM IN g x v ∈ subsetTangentSpace IN B (g x) :=
        (Submodule.Quotient.mk_eq_zero _).1 hn
      exact (Submodule.Quotient.mk_eq_zero _).2 ((mfderiv_mem_subsetTangentSpace_iff hx hA).1 h1)
    · intro n
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ n
      refine ⟨Submodule.Quotient.mk (e.symm w), ?_⟩
      exact congrArg Submodule.Quotient.mk ((he _).symm.trans (e.apply_symm_apply w))
  exact ⟨LinearEquiv.ofBijective _ hbij, fun _ ↦ rfl⟩

/-- A smooth map induces a continuous map of the normal bundles. -/
theorem continuous_submanifoldNormalMap [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    (hs : ContMDiff IM IN ∞ g) :
    letI := normalTopology IM A
    letI := normalTopology IN B
    Continuous (submanifoldNormalMap (hs.mdifferentiable (by simp)) hAB) := by
  let _ := normalTopology IM A
  let _ := normalTopology IN B
  have hq : IsQuotientMap (normalClass IM A) := ⟨⟨rfl⟩, normalClass_surjective A⟩
  refine hq.continuous_iff.2 ?_
  have h1 : Continuous (fun p : {p : TangentBundle IM M // p.proj ∈ A} ↦
      (⟨tangentMap IM IN g p.1, hAB p.2⟩ : {p : TangentBundle IN N // p.proj ∈ B})) :=
    ((hs.continuous_tangentMap (by simp)).comp continuous_subtype_val).subtype_mk _
  have h2 : Continuous (normalClass IN B) := continuous_coinduced_rng
  exact h2.comp h1

end Maps

/-! ### The equivariant normal bundle -/

section Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

omit [LieGroup I ∞ G] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] in
include I in
/-- The translations of a smooth action are differentiable. -/
theorem mdifferentiable_translation (g : G) : MDifferentiable IM IM (fun y : M ↦ g • y) :=
  (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g).mdifferentiable (by simp)

variable {A : SubMulAction G M}

omit [FiniteDimensional ℝ EM] in
/-- The action of `G` on the normal bundle of an invariant subset by the differentials of the
translations. -/
@[instance_reducible]
def normalMulAction (A : SubMulAction G M) :
    MulAction G (LinearBundle.Total (fun y : (A : Set M) ↦ SubmanifoldNormalSpace IM (A : Set M) y))
    where
  smul g := submanifoldNormalMap (mdifferentiable_translation I (IM := IM) g)
    fun _ hz ↦ A.smul_mem g hz
  one_smul e := by
    obtain ⟨p, rfl⟩ := normalClass_surjective (IM := IM) (A : Set M) e
    have : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
      ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
    exact congrArg (normalClass IM (A : Set M))
      (a₁ := ⟨tangentMap IM IM (fun y : M ↦ (1 : G) • y) p.1, A.smul_mem 1 p.2⟩) (a₂ := p)
      (Subtype.ext ((TangentBundle.smul_eq_tangentMap (1 : G) p.1).symm.trans (one_smul G p.1)))
  mul_smul g h e := by
    obtain ⟨p, rfl⟩ := normalClass_surjective (IM := IM) (A : Set M) e
    have : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
      ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
    refine congrArg (normalClass IM (A : Set M))
      (a₁ := ⟨tangentMap IM IM (fun y : M ↦ (g * h) • y) p.1, A.smul_mem _ p.2⟩)
      (a₂ := ⟨tangentMap IM IM (fun y : M ↦ g • y) (tangentMap IM IM (fun y : M ↦ h • y) p.1),
        A.smul_mem g (A.smul_mem h p.2)⟩) (Subtype.ext ?_)
    refine (TangentBundle.smul_eq_tangentMap (g * h) p.1).symm.trans ((mul_smul g h p.1).trans ?_)
    rw [TangentBundle.smul_eq_tangentMap, TangentBundle.smul_eq_tangentMap]

variable (hA : IsSmoothSubmanifold IM (A : Set M))

include hA in
/-- The action of `G` on the normal bundle of an invariant submanifold is continuous. -/
theorem continuousSMul_normalMulAction :
    letI := normalTopology IM (A : Set M)
    letI := normalMulAction I (IM := IM) A
    ContinuousSMul G
      (LinearBundle.Total (fun y : (A : Set M) ↦ SubmanifoldNormalSpace IM (A : Set M) y)) := by
  let _ := normalTopology IM (A : Set M)
  let _ := normalMulAction I (IM := IM) A
  have hq := isOpenQuotientMap_normalClass hA
  have : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
  have : ContinuousSMul G (TangentBundle IM M) :=
    ContMDiffSMul.continuousSMul (I := I) (I' := IM.tangent) ∞
  refine ⟨(IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.2 ?_⟩
  have hm : ∀ p : G × {p : TangentBundle IM M // p.proj ∈ (A : Set M)},
      (p.1 • p.2.1).proj ∈ (A : Set M) := fun p ↦ by
    rw [TangentBundle.proj_smul]
    exact A.smul_mem p.1 p.2.2
  have h1 : Continuous (fun p : G × {p : TangentBundle IM M // p.proj ∈ (A : Set M)} ↦
      (⟨p.1 • p.2.1, hm p⟩ : {p : TangentBundle IM M // p.proj ∈ (A : Set M)})) :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  refine (hq.continuous.comp h1).congr fun p ↦ ?_
  exact congrArg (normalClass IM (A : Set M)) (a₁ := ⟨p.1 • p.2.1, hm p⟩)
    (a₂ := ⟨tangentMap IM IM (fun y : M ↦ p.1 • y) p.2.1, A.smul_mem p.1 p.2.2⟩)
    (Subtype.ext (TangentBundle.smul_eq_tangentMap p.1 p.2.1))

/-- **The normal bundle of an invariant submanifold** `A` of a smooth `G`-manifold `M`, as a
`G`-vector bundle over `A`: the fibre over `x` is `T_x M / T_x A`, and `g ∈ G` acts by the
differential of the translation by `g`. -/
def equivariantNormalBundle : EquivariantVectorBundle ℝ G A :=
  letI : MulAction G (TotalSpace Unit (submanifoldNormalBundle hA).Fiber) :=
    normalMulAction I (IM := IM) A
  { toTopVectorBundle := submanifoldNormalBundle hA
    mulAction := normalMulAction I (IM := IM) A
    continuousSMul := continuousSMul_normalMulAction I hA
    linearAt_smul := fun g x ↦ linearAt_submanifoldNormalMap
      (mdifferentiable_translation I (IM := IM) g) (fun _ hz ↦ A.smul_mem g hz) x }

/-- The action of `G` on the normal bundle: `g` maps the class of `v ∈ T_x M` to the class of the
image of `v` under the differential of the translation by `g`. -/
theorem equivariantNormalBundle_smul (g : G) (x : A) (v : TangentSpace IM (x : M)) :
    (g • (⟨x, Submodule.Quotient.mk v⟩ : (equivariantNormalBundle I hA).Total)) =
      ⟨g • x, Submodule.Quotient.mk (mfderiv IM IM (fun y : M ↦ g • y) (x : M) v)⟩ :=
  rfl

end Equivariant

section EquivariantMaps

universe uG uM uN uE uF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type uG} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EM : Type uE} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type uF} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type uN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {A : SubMulAction G M} {B : SubMulAction G N}
  (hA : IsSmoothSubmanifold IM (A : Set M)) (hB : IsSmoothSubmanifold IN (B : Set N))
  {φ : M → N}

/-- The map `ν(A, M) → ν(B, N)` of the total spaces of the equivariant normal bundles induced by the
differential of a differentiable map `φ : M → N` with `φ(A) ⊆ B`. -/
def equivariantNormalMap (hφ : MDifferentiable IM IN φ) (hAB : MapsTo φ (A : Set M) (B : Set N)) :
    (equivariantNormalBundle I hA).Total → (equivariantNormalBundle I hB).Total :=
  submanifoldNormalMap hφ hAB

/-- The induced map sends the class of `v ∈ T_x M` to the class of `dφ(v)`. -/
theorem equivariantNormalMap_mk (hφ : MDifferentiable IM IN φ)
    (hAB : MapsTo φ (A : Set M) (B : Set N)) (x : A) (v : TangentSpace IM (x : M)) :
    equivariantNormalMap I hA hB hφ hAB ⟨x, Submodule.Quotient.mk v⟩ =
      ⟨⟨φ x, hAB x.2⟩, Submodule.Quotient.mk (mfderiv IM IN φ (x : M) v)⟩ :=
  rfl

/-- An equivariant map `φ : M → N` with `φ(A) ⊆ B` induces an equivariant map
`ν(A, M) → ν(B, N)`. -/
theorem equivariantNormalMap_smul (hφ : MDifferentiable IM IN φ)
    (hAB : MapsTo φ (A : Set M) (B : Set N)) (hG : ∀ (g : G) (x : M), φ (g • x) = g • φ x) (g : G)
    (e : (equivariantNormalBundle I hA).Total) :
    equivariantNormalMap I hA hB hφ hAB (g • e) = g • equivariantNormalMap I hA hB hφ hAB e := by
  obtain ⟨p, hp⟩ := normalClass_surjective (IM := IM) (A : Set M) e
  subst hp
  have h1 := tangentMap_comp_at p.1 (hφ _) (mdifferentiable_translation I (IM := IM) g p.1.proj)
  have h2 := tangentMap_comp_at p.1 (mdifferentiable_translation I (IM := IN) g _) (hφ p.1.proj)
  refine congrArg (normalClass IN (B : Set N))
    (a₁ := ⟨tangentMap IM IN φ (tangentMap IM IM (fun y : M ↦ g • y) p.1),
      hAB (A.smul_mem g p.2)⟩)
    (a₂ := ⟨tangentMap IN IN (fun y : N ↦ g • y) (tangentMap IM IN φ p.1),
      B.smul_mem g (hAB p.2)⟩) (Subtype.ext ?_)
  refine h1.symm.trans (Eq.trans ?_ h2)
  exact congrArg (fun f : M → N ↦ tangentMap IM IN f p.1) (funext fun x ↦ hG g x)

/-- The restriction `A → B` of an equivariant map `φ : M → N` with `φ(A) ⊆ B`. -/
def restrictEquivariantMap (hφ : Continuous φ) (hAB : MapsTo φ (A : Set M) (B : Set N))
    (hG : ∀ (g : G) (x : M), φ (g • x) = g • φ x) : EquivariantMap G A B :=
  ⟨⟨fun x ↦ ⟨φ x, hAB x.2⟩, (hφ.comp continuous_subtype_val).subtype_mk _⟩,
    fun g x ↦ Subtype.ext (hG g x)⟩

end EquivariantMaps

section Iso

universe uG uM uN uE uF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type uG} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EM : Type uE} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type uE} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type uN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {A : SubMulAction G M} {B : SubMulAction G N}
  (hA : IsSmoothSubmanifold IM (A : Set M)) (hB : IsSmoothSubmanifold IN (B : Set N))
  {φ : M → N}

/-- **Normal bundles and equivariant local diffeomorphisms.** Let `φ : M → N` be an equivariant
local diffeomorphism and `B` an invariant submanifold of `N`, with `A = φ⁻¹(B)`. Then the
differential of `φ` defines an isomorphism of `ν(A, M)` with the `G`-vector bundle over `A` induced
from `ν(B, N)` along `φ : A → B`. -/
def equivariantNormalBundleIso [ContinuousSMul G A] (hφ : IsLocalDiffeomorph IM IN ∞ φ)
    (hAB : ∀ x : M, x ∈ A ↔ φ x ∈ B) (hG : ∀ (g : G) (x : M), φ (g • x) = g • φ x) :
    equivariantNormalBundle I hA ≅ (equivariantNormalBundle I hB).induced
      (restrictEquivariantMap hφ.contMDiff.continuous (fun x hx ↦ (hAB x).1 hx) hG) :=
  EquivariantVectorBundle.isoInduced _
    (equivariantNormalMap I hA hB (hφ.contMDiff.mdifferentiable (by simp)) fun x hx ↦ (hAB x).1 hx)
    (continuous_submanifoldNormalMap (fun x hx ↦ (hAB x).1 hx) hφ.contMDiff)
    (fun x ↦ linearEquivAt_submanifoldNormalMap _ _ x (hφ x) (.of_forall hAB))
    (equivariantNormalMap_smul I hA hB _ _ hG)

end Iso

end TopComb
