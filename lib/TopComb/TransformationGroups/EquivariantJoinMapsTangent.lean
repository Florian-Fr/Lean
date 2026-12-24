module

public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TauCeti.Topology.Algebra.Module.Complexification
public import TopComb.TransformationGroups.SuspensionKTheory
public import TopComb.TransformationGroups.VectorBundle.OfVectorBundle

/-!
# The representations at two fixed points which are joined by an equivariant map

Let the compact Lie group `G` act smoothly on `M` and let `x` be a fixed point. The differentials of
the translations define a representation `Θ_x` of `G` on the tangent space `T_x M`.

* `TopComb.tangentVectorBundle`: the tangent bundle of `M` as a `G`-vector bundle.
* `TopComb.tangentRep`: the representation `Θ_x`, as a real `G`-vector bundle over a point, and
  `TopComb.tangentRepEquiv_smul`: the element `g` acts on `T_x M` by the differential of
  `z ↦ g z`.
* `TopComb.complexRep`: the complexification of a representation.
* `TopComb.pointPullback_tangentRep_eq_zero`: if there is an equivariant homotopy
  `X × I → M` from the constant map to `x` to the constant map to `y`, then `Θ_x - Θ_y` is in the
  kernel of `KO_G(pt) → KO_G(X)`; `TopComb.pointPullback_complexRep_tangentRep_eq_zero`: the same
  for the complexified representations and `KU_G`.

This is the last part of the proof of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.10.2 (p. 355).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Manifold unitInterval TensorProduct CategoryTheory
open Algebra (GrothendieckAddGroup)
open scoped ContDiff

namespace TopComb

open LinearBundle EquivariantVectorBundle

/-! ### The complexification of a representation -/

section Complexification

/-- The complexification `ℂ ⊗ W` of a real vector space `W`, with the topology of `W × W`. -/
def ComplexifiedSpace (W : Type*) [AddCommGroup W] [Module ℝ W] : Type _ := ℂ ⊗[ℝ] W

variable {G : Type*} [Group G] [TopologicalSpace G]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

open scoped TauCeti.Complexification

instance : AddCommGroup (ComplexifiedSpace W) := inferInstanceAs (AddCommGroup (ℂ ⊗[ℝ] W))
instance : Module ℂ (ComplexifiedSpace W) := inferInstanceAs (Module ℂ (ℂ ⊗[ℝ] W))
instance : TopologicalSpace (ComplexifiedSpace W) := inferInstanceAs (TopologicalSpace (ℂ ⊗[ℝ] W))
instance [IsTopologicalAddGroup W] : IsTopologicalAddGroup (ComplexifiedSpace W) :=
  inferInstanceAs (IsTopologicalAddGroup (ℂ ⊗[ℝ] W))
instance [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] : ContinuousSMul ℂ (ComplexifiedSpace W) :=
  inferInstanceAs (ContinuousSMul ℂ (ℂ ⊗[ℝ] W))
instance [T2Space W] : T2Space (ComplexifiedSpace W) := inferInstanceAs (T2Space (ℂ ⊗[ℝ] W))
instance [FiniteDimensional ℝ W] : FiniteDimensional ℂ (ComplexifiedSpace W) :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] W))

/-- The complex linear extension of a real linear map. -/
def complexifiedMap {W' : Type*} [AddCommGroup W'] [Module ℝ W'] (L : W →ₗ[ℝ] W') :
    ComplexifiedSpace W →ₗ[ℂ] ComplexifiedSpace W' := L.baseChange ℂ

omit [TopologicalSpace W] in
theorem complexifiedMap_comp {W' W'' : Type*} [AddCommGroup W'] [Module ℝ W'] [AddCommGroup W'']
    [Module ℝ W''] (L' : W' →ₗ[ℝ] W'') (L : W →ₗ[ℝ] W') (v : ComplexifiedSpace W) :
    complexifiedMap L' (complexifiedMap L v) = complexifiedMap (L' ∘ₗ L) v :=
  (LinearMap.congr_fun (LinearMap.baseChange_comp ..) v).symm

theorem continuous_complexifiedSpace_iff {X : Type*} [TopologicalSpace X]
    {f : X → ComplexifiedSpace W} : Continuous f ↔
      Continuous (fun x => TauCeti.realPart W (f x)) ∧
        Continuous fun x => TauCeti.imaginaryPart W (f x) :=
  TauCeti.continuous_complexification_iff (W := W) (f := f)

/-- A continuous family of real linear maps has a continuous family of complex linear extensions. -/
theorem continuous_complexifiedMap {X : Type*} [TopologicalSpace X]
    {W' : Type*} [AddCommGroup W'] [Module ℝ W'] [TopologicalSpace W'] {L : X → W →ₗ[ℝ] W'}
    (hL : Continuous fun p : X × W => L p.1 p.2) :
    Continuous fun p : X × ComplexifiedSpace W => complexifiedMap (L p.1) p.2 := by
  have h := continuous_complexifiedSpace_iff.1 (continuous_snd (X := X) (Y := ComplexifiedSpace W))
  refine continuous_complexifiedSpace_iff.2 ⟨?_, ?_⟩
  · exact (hL.comp (continuous_fst.prodMk h.1)).congr fun p =>
      (TauCeti.realPart_baseChange (L p.1) p.2).symm
  · exact (hL.comp (continuous_fst.prodMk h.2)).congr fun p =>
      (TauCeti.imaginaryPart_baseChange (L p.1) p.2).symm

variable [DistribMulAction G W] [SMulCommClass G ℝ W]

/-- The action of `G` on `ℂ ⊗ W` is the complex linear extension of the action on `W`. -/
instance : DistribMulAction G (ComplexifiedSpace W) where
  smul g := complexifiedMap (DistribMulAction.toModuleEnd ℝ W g)
  one_smul v := by
    change LinearMap.baseChange ℂ (DistribMulAction.toModuleEnd ℝ W (1 : G)) v = v
    rw [map_one]
    exact LinearMap.congr_fun LinearMap.baseChange_id v
  mul_smul g h v := by
    change LinearMap.baseChange ℂ (DistribMulAction.toModuleEnd ℝ W (g * h)) v = _
    rw [map_mul]
    exact LinearMap.congr_fun (LinearMap.baseChange_comp ..) v
  smul_zero g := map_zero (complexifiedMap (DistribMulAction.toModuleEnd ℝ W g))
  smul_add g := map_add (complexifiedMap (DistribMulAction.toModuleEnd ℝ W g))

omit [TopologicalSpace G] [TopologicalSpace W] in
theorem complexifiedSpace_smul (g : G) (v : ComplexifiedSpace W) :
    g • v = complexifiedMap (DistribMulAction.toModuleEnd ℝ W g) v := rfl

instance : SMulCommClass G ℂ (ComplexifiedSpace W) :=
  ⟨fun g a v => map_smul (complexifiedMap (DistribMulAction.toModuleEnd ℝ W g)) a v⟩

instance [ContinuousSMul G W] : ContinuousSMul G (ComplexifiedSpace W) :=
  ⟨continuous_complexifiedMap (L := fun g : G => DistribMulAction.toModuleEnd ℝ W g)
    continuous_smul⟩

end Complexification

universe u v t

section Representations

variable {G : Type t} [Group G] [TopologicalSpace G]

/-- **The complexification of a representation**, as a map from the real to the complex `G`-vector
bundles over a point. -/
def complexRep (V : EquivariantVectorBundle.{0, v, 0, t} ℝ G PUnit) :
    EquivariantVectorBundle.{0, v, 0, t} ℂ G PUnit :=
  trivial ℂ G PUnit (ComplexifiedSpace V.PointFiber)

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {V₀ V₁ : Type v} [AddCommGroup V₀] [Module ℝ V₀] [TopologicalSpace V₀]
  [IsTopologicalAddGroup V₀] [ContinuousSMul ℝ V₀] [T2Space V₀] [FiniteDimensional ℝ V₀]
  [DistribMulAction G V₀] [SMulCommClass G ℝ V₀] [ContinuousSMul G V₀]
  [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁]
  [IsTopologicalAddGroup V₁] [ContinuousSMul ℝ V₁] [T2Space V₁] [FiniteDimensional ℝ V₁]
  [DistribMulAction G V₁] [SMulCommClass G ℝ V₁] [ContinuousSMul G V₁]

/-- An isomorphism `X × V₀ ≅ X × V₁` of real `G`-vector bundles extends to an isomorphism of the
complexifications. -/
def complexifiedTrivialIso (φ : trivial ℝ G X V₀ ≅ trivial ℝ G X V₁) :
    trivial ℂ G X (ComplexifiedSpace V₀) ≅ trivial ℂ G X (ComplexifiedSpace V₁) :=
  let T : X × ComplexifiedSpace V₀ → X × ComplexifiedSpace V₁ := fun q =>
    (q.1, complexifiedMap (trivialHomAt φ.hom q.1) q.2)
  have hT : Continuous T := continuous_fst.prodMk
    (continuous_complexifiedMap (L := trivialHomAt φ.hom) (continuous_trivialHomAt φ.hom))
  isoMk (fun e => (trivialHomeomorph ℂ X (ComplexifiedSpace V₁)).symm
      (T (trivialHomeomorph ℂ X (ComplexifiedSpace V₀) e)))
    ((trivialHomeomorph ℂ X (ComplexifiedSpace V₁)).symm.continuous.comp
      (hT.comp (trivialHomeomorph ℂ X (ComplexifiedSpace V₀)).continuous))
    (fun x => ⟨LinearEquiv.baseChange ℝ ℂ V₀ V₁
      (LinearEquiv.ofLinearMap (trivialHomAt φ.hom x) (trivialHomAt φ.inv x)
        (LinearMap.ext (trivialHomAt_hom_inv φ x)) (LinearMap.ext (trivialHomAt_inv_hom φ x))),
      fun _ => rfl⟩)
    fun g e => (trivialHomeomorph ℂ X (ComplexifiedSpace V₁)).injective (Prod.ext rfl (by
      obtain ⟨x, v⟩ := e
      refine (complexifiedMap_comp _ (DistribMulAction.toModuleEnd ℝ V₀ g) _).trans
        (Eq.trans ?_ (complexifiedMap_comp (DistribMulAction.toModuleEnd ℝ V₁ g) _ _).symm)
      exact congrArg (fun L : V₀ →ₗ[ℝ] V₁ => complexifiedMap L _)
        (LinearMap.ext fun w => trivialHomAt_smul φ.hom g x w)))

end Representations

/-! ### Pull-backs along constant maps -/

section Constant

variable {𝕜 : Type} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X Z : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- Let `ψ : Z → Y` be an equivariant map and `b` a fixed point of `Z`. The pull-back of `ψ*E` along
the constant map `X → {b}` is the trivial bundle of the representation on the fibre of `E` over
`ψ(b)`. -/
def constPullbackIso (E : EquivariantVectorBundle.{_, v, 0, t} 𝕜 G Y) (ψ : C(Z, Y))
    (hψ : ∀ (g : G) z, ψ (g • z) = g • ψ z) (b : Z) (hb : ∀ g : G, g • b = b)
    (hc : ∀ g : G, g • ψ b = ψ b) :
    trivial 𝕜 G X (E.pullback (.id G) continuous_id (.const PUnit.{1} (ψ b))
      (const_smul_eq hc)).PointFiber ≅
      (E.pullback (.id G) continuous_id ψ hψ).pullback (.id G) continuous_id (.const X b)
        (const_smul_eq hb) :=
  let F := E.pullback (.id G) continuous_id (.const PUnit.{1} (ψ b)) (const_smul_eq hc)
  let P : F.PointFiber → E.Total := fun v =>
    E.pullbackTo (.id G) continuous_id (.const PUnit.{1} (ψ b)) (const_smul_eq hc) (F.pointMk v)
  have hP : Continuous P := (continuous_pullbackTo ..).comp F.isEmbedding_pointMk.continuous
  isoPullback continuous_id _
    (fun e => E.toPullback (.id G) continuous_id ψ hψ b
      (P (trivialHomeomorph 𝕜 X F.PointFiber e).2) rfl)
    ((continuous_pullback_iff continuous_id hψ).2 ⟨continuous_const,
      hP.comp (continuous_snd.comp (trivialHomeomorph 𝕜 X F.PointFiber).continuous)⟩)
    (fun _ => ⟨.refl 𝕜 _, fun _ => rfl⟩)
    fun g e => pullback_ext continuous_id hψ (hb g).symm
      (((congrArg _ (F.pointMk_smul g _)).trans (pullbackTo_smul (.id G) continuous_id
        (.const PUnit.{1} (ψ b)) (const_smul_eq hc) E g _)).trans
          (pullbackTo_smul (.id G) continuous_id ψ hψ E g
            (E.toPullback (.id G) continuous_id ψ hψ b
              (P (trivialHomeomorph 𝕜 X F.PointFiber e).2) rfl)).symm)

end Constant

/-! ### The tangent representations -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type t} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {EM : Type v} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M]

/-- **The tangent bundle** of a manifold with a smooth action of the Lie group `G`, as a `G`-vector
bundle: the element `g` acts by the differential of `z ↦ g z`. -/
def tangentVectorBundle : EquivariantVectorBundle.{_, v, 0, t} ℝ G M :=
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffConstSMul IM ∞ G M := ⟨fun g =>
    ContMDiffSMul.contMDiff_const_smul («I» := J) (I' := IM) (n := ∞) g⟩
  have : ContinuousSMul G (TotalSpace EM (TangentSpace IM : M → Type v)) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := IM.tangent) ∞
  ofVectorBundle EM (TangentSpace IM : M → Type v) fun g x =>
    ⟨(mfderiv IM IM (fun z : M => g • z) x).toLinearMap, fun v =>
      TangentBundle.smul_eq_tangentMap g (⟨x, v⟩ : TangentBundle IM M)⟩

theorem tangentVectorBundle_smul (g : G) (x : M) (v : TangentSpace IM x) :
    g • (⟨x, v⟩ : (tangentVectorBundle J IM (G := G) (M := M)).Total) =
      ⟨g • x, mfderiv IM IM (fun z : M => g • z) x v⟩ := by
  have : ContMDiffConstSMul IM ∞ G M := ⟨fun g =>
    ContMDiffSMul.contMDiff_const_smul («I» := J) (I' := IM) (n := ∞) g⟩
  exact congrArg (retotal EM (TangentSpace IM : M → Type v)).symm
    (TangentBundle.smul_eq_tangentMap g (⟨x, v⟩ : TangentBundle IM M))

variable {x y : M}

/-- **The representation `Θ_x`** of `G` on the tangent space at a fixed point `x` of a smooth
action, as a `G`-vector bundle over a point. -/
def tangentRep (hx : ∀ g : G, g • x = x) : EquivariantVectorBundle.{0, v, 0, t} ℝ G PUnit :=
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  (tangentVectorBundle J IM).pullback (.id G) continuous_id (.const PUnit x) (const_smul_eq hx)

/-- The vector space of the representation `Θ_x` is the tangent space `T_x M`. -/
def tangentRepEquiv (hx : ∀ g : G, g • x = x) :
    (tangentRep J IM hx).PointFiber ≃ₗ[ℝ] TangentSpace IM x := .refl ℝ _

/-- The element `g` acts on `T_x M` by the differential of `z ↦ g z` at the fixed point `x`; its
values are in `T_{gx} M = T_x M`. -/
theorem tangentRepEquiv_smul (hx : ∀ g : G, g • x = x) (g : G)
    (v : (tangentRep J IM hx).PointFiber) :
    tangentRepEquiv J IM hx (g • v) =
      (show EM from mfderiv IM IM (fun z : M => g • z) x (tangentRepEquiv J IM hx v)) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have h := congrArg ((tangentVectorBundle J IM).pullbackTo (.id G) continuous_id (.const PUnit x)
    (const_smul_eq hx)) ((tangentRep J IM hx).pointMk_smul g v)
  have h2 := h.trans (pullbackTo_smul (.id G) continuous_id (.const PUnit.{1} x)
    (const_smul_eq hx) (tangentVectorBundle J IM) g ((tangentRep J IM hx).pointMk v))
  have h3 := h2.trans (tangentVectorBundle_smul J IM g x (tangentRepEquiv J IM hx v))
  exact congrArg (fun e : (tangentVectorBundle J IM (G := G) (M := M)).Total =>
    (show EM from e.2)) h3

variable [FiniteDimensional ℝ EG] [J.Boundaryless] [CompactSpace G] [T2Space G]
  {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X]

/-- **The tangent representations at two fixed points which are joined by an equivariant map**: an
equivariant homotopy `X × I → M` from the constant map to `x` to the constant map to `y` defines an
isomorphism `X × T_x M ≅ X × T_y M` of `G`-vector bundles (G. E. Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem VI.10.2 (p. 355)). -/
theorem nonempty_trivial_tangentRep_iso (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (F : C(X × I, M)) (hF : ∀ (g : G) z s, F (g • z, s) = g • F (z, s)) (h0 : ∀ z, F (z, 0) = x)
    (h1 : ∀ z, F (z, 1) = y) :
    Nonempty (trivial ℝ G X (tangentRep J IM hx).PointFiber ≅
      trivial ℝ G X (tangentRep J IM hy).PointFiber) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  let ψ : C(Suspension X, M) := ⟨Suspension.lift x y (fun z s => F (z, s)) h0 h1,
    Suspension.continuous_iff.2 F.continuous⟩
  have hψ : ∀ (g : G) z, ψ (g • z) = g • ψ z := fun g z => by
    induction z using Suspension.ind with
    | h0 => exact (hx g).symm
    | h1 => exact (hy g).symm
    | h z s => exact hF g z s
  obtain ⟨i⟩ := nonempty_pullback_iso_of_homotopy J (X := X)
    ((tangentVectorBundle J IM).pullback (.id G) continuous_id ψ hψ)
    ⟨fun p => .mk p.1 p.2, Suspension.continuous_mk⟩ (fun _ _ _ => rfl) (.const X .bot)
    (.const X .top) (const_smul_eq Suspension.smul_bot) (const_smul_eq Suspension.smul_top)
    Suspension.mk_zero Suspension.mk_one
  exact ⟨constPullbackIso (tangentVectorBundle J IM) ψ hψ .bot Suspension.smul_bot hx ≪≫ i ≪≫
    (constPullbackIso (tangentVectorBundle J IM) ψ hψ .top Suspension.smul_top hy).symm⟩

/-- **The last step of the proof of Theorem VI.10.2**: if there is an equivariant homotopy
`X × I → M` from the constant map to `x` to the constant map to `y`, then `Θ_x - Θ_y` is in the
kernel of `KO_G(pt) → KO_G(X)` (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.10.2 (p. 355)). -/
theorem pointPullback_tangentRep_eq_zero (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (F : C(X × I, M)) (hF : ∀ (g : G) z s, F (g • z, s) = g • F (z, s)) (h0 : ∀ z, F (z, 0) = x)
    (h1 : ∀ z, F (z, 1) = y) :
    pointPullback ℝ G X (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 := by
  rw [map_sub, pointPullback_of, pointPullback_of, sub_eq_zero]
  exact congrArg _ (cls_eq_cls_iff.2 (nonempty_trivial_tangentRep_iso J IM hx hy F hF h0 h1))

/-- The analogue of `TopComb.pointPullback_tangentRep_eq_zero` for the complexifications of the
representations `Θ_x` and `Θ_y` and for complex `G`-vector bundles. -/
theorem pointPullback_complexRep_tangentRep_eq_zero (hx : ∀ g : G, g • x = x)
    (hy : ∀ g : G, g • y = y) (F : C(X × I, M)) (hF : ∀ (g : G) z s, F (g • z, s) = g • F (z, s))
    (h0 : ∀ z, F (z, 0) = x) (h1 : ∀ z, F (z, 1) = y) :
    pointPullback ℂ G X (GrothendieckAddGroup.of (complexRep (tangentRep J IM hx)).cls -
      GrothendieckAddGroup.of (complexRep (tangentRep J IM hy)).cls) = 0 := by
  obtain ⟨i⟩ := nonempty_trivial_tangentRep_iso J IM hx hy F hF h0 h1
  rw [map_sub, sub_eq_zero, pointPullback, mapGroup_of, mapGroup_of, complexRep, complexRep,
    pullbackClasses_cls, pullbackClasses_cls]
  exact congrArg _ (cls_eq_cls_iff.2 ⟨(trivialPullbackIso _ _ _).symm ≪≫ complexifiedTrivialIso i ≪≫
    trivialPullbackIso _ _ _⟩)

end Tangent

end TopComb
