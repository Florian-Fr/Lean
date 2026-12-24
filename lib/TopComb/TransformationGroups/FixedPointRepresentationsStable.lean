module

public import TopComb.TransformationGroups.EquivariantJoinMapsRefinement
public import TopComb.TransformationGroups.FixedPointRepresentationsExtension
public import TopComb.TransformationGroups.FixedPointRepresentationsForget

@[expose] public section

/-!
# Fixed points of bundles over a suspension with stably trivial underlying bundle

* `TopComb.EquivariantVectorBundle.complexGroup`: the complexification `RO(G) → R(G)`, as a
  homomorphism `KO_G(pt) → K_G(pt)`.
* `TopComb.EquivariantVectorBundle.pointPullback_complexGroup_eq_zero`: the complexification maps
  the kernel of `KO_G(pt) → KO_G(X)` to the kernel of `K_G(pt) → K_G(X)`.
* `TopComb.pointPullback_suspensionBeta_skeleton_eq_zero`: let `G` act on `S(n)` through an
  injective character. If the image of `x ∈ K_G(S S(n))` in `K(S S(n))` is a multiple of `1`, then
  `β(x)` is in the kernel of the homomorphism `K_G(pt) → K_G(E)` for the skeleton `E` of the next
  dimension.

This is the first part of the proof of G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.11.3 (p. 361).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function TensorProduct
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle KTheory

namespace EquivariantVectorBundle

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### Representations -/

section Representations

variable {𝕜 : Type} [RCLike 𝕜]

/-- Representations which are isomorphic define the same class of `G`-vector bundles over a
point. -/
theorem cls_eq_of_pointEquiv {E F : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit}
    (L : E.PointFiber ≃ₗ[𝕜] F.PointFiber) (hL : ∀ (g : G) v, L (g • v) = g • L v) :
    E.cls = F.cls :=
  cls_eq_cls_iff.2 ⟨E.pointIso.symm ≪≫ trivialIsoOfFamily (fun _ => L)
    ((LinearMap.continuous_of_finiteDimensional L.toLinearMap).comp continuous_snd)
    (fun g _ v => hL g v) ≪≫ F.pointIso⟩

/-- The homomorphism `K_G(pt) → K_G(X)` on the class of a representation `V`. -/
theorem pointPullback_trivial {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (V : Type) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] [DistribMulAction G V]
    [SMulCommClass G 𝕜 V] [ContinuousSMul G V] :
    pointPullback 𝕜 G X (GrothendieckAddGroup.of (trivial 𝕜 G PUnit V).cls) =
      GrothendieckAddGroup.of (trivial 𝕜 G X V).cls := by
  rw [pointPullback, mapGroup_of, pullbackClasses_cls]
  exact congrArg _ (cls_eq_cls_iff.2 ⟨trivialPullbackIso V _ _⟩).symm

/-- The first projection of the fibre of a Whitney sum of bundles over a point is equivariant. -/
theorem pointFiber_smul_fst (E F : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit) (g : G)
    (v : (E.whitneySum F).PointFiber) :
    (show E.PointFiber from (show E.PointFiber × F.PointFiber from g • v).1) =
      g • (show E.PointFiber from (show E.PointFiber × F.PointFiber from v).1) :=
  TotalSpace.mk_injective (F := Unit) (E := E.Fiber) PUnit.unit
    ((congrArg (E.sumFst F) ((E.whitneySum F).pointMk_smul g v)).trans
      ((E.sumFst_smul F g _).trans (E.pointMk_smul g _).symm))

theorem pointFiber_smul_snd (E F : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit) (g : G)
    (v : (E.whitneySum F).PointFiber) :
    (show F.PointFiber from (show E.PointFiber × F.PointFiber from g • v).2) =
      g • (show F.PointFiber from (show E.PointFiber × F.PointFiber from v).2) :=
  TotalSpace.mk_injective (F := Unit) (E := F.Fiber) PUnit.unit
    ((congrArg (E.sumSnd F) ((E.whitneySum F).pointMk_smul g v)).trans
      ((E.sumSnd_smul F g _).trans (F.pointMk_smul g _).symm))

end Representations

/-! ### The complexification of the representation ring -/

section Complexification

/-- `ℂ ⊗ (V × W) = ℂ ⊗ V × ℂ ⊗ W`. -/
def complexifiedProd (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] :
    ComplexifiedSpace (V × W) ≃ₗ[ℂ] ComplexifiedSpace V × ComplexifiedSpace W :=
  TensorProduct.prodRight ℝ ℂ ℂ V W

theorem complexifiedProd_fst (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (v : ComplexifiedSpace (V × W)) :
    (complexifiedProd V W v).1 = complexifiedMap (LinearMap.fst ℝ V W) v := by
  have h : ((LinearMap.fst ℂ _ _ ∘ₗ (complexifiedProd V W).toLinearMap).restrictScalars ℝ :
      ℂ ⊗[ℝ] (V × W) →ₗ[ℝ] ℂ ⊗[ℝ] V) =
        ((LinearMap.fst ℝ V W).baseChange ℂ).restrictScalars ℝ :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h v

theorem complexifiedProd_snd (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (v : ComplexifiedSpace (V × W)) :
    (complexifiedProd V W v).2 = complexifiedMap (LinearMap.snd ℝ V W) v := by
  have h : ((LinearMap.snd ℂ _ _ ∘ₗ (complexifiedProd V W).toLinearMap).restrictScalars ℝ :
      ℂ ⊗[ℝ] (V × W) →ₗ[ℝ] ℂ ⊗[ℝ] W) =
        ((LinearMap.snd ℝ V W).baseChange ℂ).restrictScalars ℝ :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h v

/-- The complexification of a direct sum of representations is the direct sum of the
complexifications. -/
theorem cls_complexRep_whitneySum (E F : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit) :
    (complexRep (E.whitneySum F)).cls = (complexRep E).cls + (complexRep F).cls := by
  let L : (complexRep (E.whitneySum F)).PointFiber ≃ₗ[ℂ]
      ((complexRep E).whitneySum (complexRep F)).PointFiber :=
    complexifiedProd E.PointFiber F.PointFiber
  refine cls_eq_of_pointEquiv (F := (complexRep E).whitneySum (complexRep F)) L fun g v => ?_
  have h1 : L (g • v) = complexifiedProd E.PointFiber F.PointFiber
      (complexifiedMap ((E.whitneySum F).pointFiberRep g) v) :=
    congrArg L (pointFiberRep_complexRep (E.whitneySum F) g v)
  have hf : (LinearMap.fst ℝ E.PointFiber F.PointFiber) ∘ₗ (E.whitneySum F).pointFiberRep g =
      E.pointFiberRep g ∘ₗ LinearMap.fst ℝ E.PointFiber F.PointFiber :=
    LinearMap.ext fun w => pointFiber_smul_fst E F g w
  have hs : (LinearMap.snd ℝ E.PointFiber F.PointFiber) ∘ₗ (E.whitneySum F).pointFiberRep g =
      F.pointFiberRep g ∘ₗ LinearMap.snd ℝ E.PointFiber F.PointFiber :=
    LinearMap.ext fun w => pointFiber_smul_snd E F g w
  rw [h1]
  refine Prod.ext ?_ ?_
  · refine (complexifiedProd_fst _ _ _).trans ((complexifiedMap_comp _ _ _).trans ?_)
    refine Eq.trans ?_ (pointFiber_smul_fst (complexRep E) (complexRep F) g (L v)).symm
    refine Eq.trans ?_ (pointFiberRep_complexRep E g (complexifiedProd _ _ v).1).symm
    exact (congrArg (fun T : E.PointFiber × F.PointFiber →ₗ[ℝ] E.PointFiber =>
      complexifiedMap T v) hf).trans ((complexifiedMap_comp _ _ _).symm.trans
        (congrArg (complexifiedMap (E.pointFiberRep g)) (complexifiedProd_fst _ _ v).symm))
  · refine (complexifiedProd_snd _ _ _).trans ((complexifiedMap_comp _ _ _).trans ?_)
    refine Eq.trans ?_ (pointFiber_smul_snd (complexRep E) (complexRep F) g (L v)).symm
    refine Eq.trans ?_ (pointFiberRep_complexRep F g (complexifiedProd _ _ v).2).symm
    exact (congrArg (fun T : E.PointFiber × F.PointFiber →ₗ[ℝ] F.PointFiber =>
      complexifiedMap T v) hs).trans ((complexifiedMap_comp _ _ _).symm.trans
        (congrArg (complexifiedMap (F.pointFiberRep g)) (complexifiedProd_snd _ _ v).symm))

variable (G) in
/-- The complexification of representations, on isomorphism classes. -/
def complexClasses : IsoClasses.{0, 0, 0, 0} ℝ G PUnit →+ IsoClasses.{0, 0, 0, 0} ℂ G PUnit where
  toFun := Quotient.map complexRep fun E F ⟨i⟩ =>
    ⟨complexifiedTrivialIso (E.pointIso ≪≫ i ≪≫ F.pointIso.symm)⟩
  map_zero' := cls_eq_zero (complexRep (zeroBundle ℝ G PUnit)) fun _ => by
    have h : Subsingleton (zeroBundle.{0, 0, 0, 0} ℝ G PUnit).PointFiber :=
      inferInstanceAs (Subsingleton PUnit)
    exact inferInstanceAs (Subsingleton (ℂ ⊗[ℝ] (zeroBundle.{0, 0, 0, 0} ℝ G PUnit).PointFiber))
  map_add' := by
    rintro ⟨E⟩ ⟨F⟩
    exact cls_complexRep_whitneySum E F

variable (G) in
/-- **The complexification** `RO(G) → R(G)`, `[V] ↦ [ℂ ⊗ V]`, where the representation groups are
the groups `KO_G(pt)` and `K_G(pt)`. -/
def complexGroup : KGroup.{0, 0, 0, 0} ℝ G PUnit →+ KGroup.{0, 0, 0, 0} ℂ G PUnit :=
  mapGroup (complexClasses G)

theorem complexGroup_of (V : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit) :
    complexGroup G (GrothendieckAddGroup.of V.cls) = GrothendieckAddGroup.of (complexRep V).cls :=
  mapGroup_of _ _

/-- The characters of the elements of the image of `RO(G) → R(G)` are real. -/
theorem star_traceHom_complexGroup (a : KGroup.{0, 0, 0, 0} ℝ G PUnit) (g : G) :
    star (traceHom g (complexGroup G a)) = traceHom g (complexGroup G a) := by
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨V, rfl⟩ := cls_surjective b
  obtain ⟨W, rfl⟩ := cls_surjective c
  rw [map_sub, map_sub, complexGroup_of, complexGroup_of, traceHom_complexRep, traceHom_complexRep,
    star_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  [ChartedSpace HG G] [LieGroup J ∞ G] [CompactSpace G] [T2Space G]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X]

include J in
/-- **The kernel of `RO(G) → KO_G(X)` and the complexification**: if a real virtual representation
is zero in `KO_G(X)`, then its complexification is zero in `K_G(X)`. -/
theorem pointPullback_complexGroup_eq_zero {a : KGroup.{0, 0, 0, 0} ℝ G PUnit}
    (h : pointPullback ℝ G X a = 0) : pointPullback ℂ G X (complexGroup G a) = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨V, rfl⟩ := cls_surjective b
  obtain ⟨W, rfl⟩ := cls_surjective c
  let q : IsoClasses.{0, 0, 0, 0} ℝ G PUnit →+ IsoClasses.{0, 0, 0, 0} ℝ G X :=
    pullbackClasses (.const X PUnit.unit) fun _ _ => rfl
  have hq : ∀ R : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit,
      q R.cls = (trivial ℝ G X R.PointFiber).cls := fun R => by
    rw [← cls_eq_cls_iff.2 ⟨R.pointIso⟩]
    exact (cls_eq_cls_iff.2 ⟨trivialPullbackIso R.PointFiber _ _⟩).symm
  rw [map_sub, pointPullback_of, pointPullback_of, sub_eq_zero] at h
  obtain ⟨k, hk⟩ := grothendieck_of_eq_of_iff.1 h
  obtain ⟨K, rfl⟩ := cls_surjective k
  obtain ⟨K', hK'⟩ := K.exists_isInverse_of_compactSpace J
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, i⟩ := hK'
  let R : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit := trivial ℝ G PUnit U
  have hR : q R.cls = K.cls + K'.cls := by
    rw [← cls_whitneySum, cls_eq_cls_iff.2 i]
    exact (cls_eq_cls_iff.2 ⟨trivialPullbackIso U _ _⟩).symm
  have h1 : q (R.whitneySum V).cls = q (R.whitneySum W).cls := by
    rw [cls_whitneySum, cls_whitneySum, map_add, map_add, hR, hq, hq, add_right_comm, hk,
      add_right_comm]
  rw [hq, hq] at h1
  obtain ⟨φ⟩ := cls_eq_cls_iff.1 h1
  have h2 : pointPullback ℂ G X (complexGroup G (GrothendieckAddGroup.of (R.whitneySum V).cls)) =
      pointPullback ℂ G X (complexGroup G (GrothendieckAddGroup.of (R.whitneySum W).cls)) := by
    rw [complexGroup_of, complexGroup_of, complexRep, complexRep, pointPullback_trivial,
      pointPullback_trivial]
    exact congrArg _ (cls_eq_cls_iff.2 ⟨complexifiedTrivialIso φ⟩)
  rw [cls_whitneySum, cls_whitneySum] at h2
  simp only [map_add] at h2
  rw [map_sub, map_sub, add_left_cancel h2, sub_self]

end Complexification

end EquivariantVectorBundle

open EquivariantVectorBundle

/-! ### Bundles over the suspension of a sphere -/

section Suspension

variable {𝕜 : Type} [RCLike 𝕜] {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [J.Boundaryless] {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [CompactSpace G] {χ : G →ₜ* Circle} {n : ℕ}
  [MulAction G (CSphere n)] [ContinuousSMul G (CSphere n)]

include J in
/-- **The fixed points of a bundle over a suspension whose underlying bundle is stably trivial.**
Let `x ∈ K_G(S S(n))`, `n ≥ 1`, where `G` acts on `S(n)` through the injective character `χ`. If
the image of `x` in `K(S S(n))` is a multiple of the class of the trivial line bundle, then `β(x)`
is in the kernel of `K_G(pt) → K_G(CyclicSkeleton χ n)` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem VI.11.3 (p. 361)). -/
theorem pointPullback_suspensionBeta_skeleton_eq_zero (hχ : Injective χ)
    (hact : ∀ (g : G) (z : CSphere n), g • z = unitCharacter χ g • z) (hn : n ≠ 0)
    (x : KGroup.{0, 0, 0, 0} 𝕜 G (Suspension (CSphere n)))
    (hx : ∃ m : ℤ, forgetGroup 𝕜 G _ x =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _)) :
    pointPullback 𝕜 G (CyclicSkeleton χ n) (suspensionBeta 𝕜 G (CSphere n) x) = 0 := by
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨E, rfl⟩ := cls_surjective b
  obtain ⟨F, rfl⟩ := cls_surjective c
  obtain ⟨F', hF'⟩ := F.exists_isInverse_of_compactSpace J
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, i⟩ := hF'
  let R : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit := trivial 𝕜 G PUnit V
  let D := E.whitneySum F'
  -- `x` is the difference of `[E ⊕ F']` and the class of a representation
  have h1 : (GrothendieckAddGroup.of E.cls - GrothendieckAddGroup.of F.cls :
      KGroup.{0, 0, 0, 0} 𝕜 G (Suspension (CSphere n))) = GrothendieckAddGroup.of D.cls -
        pointPullback 𝕜 G _ (GrothendieckAddGroup.of R.cls) := by
    rw [pointPullback_trivial, ← cls_eq_cls_iff.2 i, cls_whitneySum, cls_whitneySum, map_add,
      map_add, add_sub_add_right_eq_sub]
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', hm'⟩ := forgetGroup_pointPullback (X := Suspension (CSphere n))
    (GrothendieckAddGroup.of R.cls)
  have h2 : D.toTopVectorBundle.IsStablyTrivial := by
    refine (TopVectorBundle.exists_of_eq_zsmul_iff _).1 ⟨m + m', ?_⟩
    rw [h1, map_sub, hm', sub_eq_iff_eq_add, ← add_smul, forgetGroup_of] at hm
    exact hm
  obtain ⟨a, d, i2⟩ := h2
  -- the sum with a trivial bundle
  let L : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit :=
    (TopVectorBundle.product 𝕜 PUnit (Fin a → 𝕜)).invariantPullback (.id PUnit) fun _ _ => rfl
  let P : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G (Suspension (CSphere n)) :=
    trivial 𝕜 G _ L.PointFiber
  let ζ := D.whitneySum P
  have h3 : ζ.toTopVectorBundle.cls =
      (TopVectorBundle.product 𝕜 (Suspension (CSphere n)) (Fin d → 𝕜)).cls := by
    have h4 : P.toTopVectorBundle.cls =
        (TopVectorBundle.product 𝕜 (Suspension (CSphere n)) (Fin a → 𝕜)).cls := by
      have h8 : Module.finrank 𝕜 L.PointFiber = Module.finrank 𝕜 (Fin a → 𝕜) := rfl
      have h9 := TopVectorBundle.cls_product (𝕜 := 𝕜) (X := Suspension (CSphere n)) L.PointFiber
      rw [TopVectorBundle.cls_product, ← h8]
      exact h9
    rw [← TopVectorBundle.cls_eq_cls_iff.2 i2]
    exact congrArg (D.toTopVectorBundle.cls + ·) h4
  obtain ⟨T⟩ := TopVectorBundle.cls_eq_cls_iff.1 h3
  have h5 := nonempty_trivial_iso_cyclicSkeleton J hχ hact hn ζ T
  have h6 : pointPullback 𝕜 G (CyclicSkeleton χ n) (suspensionBeta 𝕜 G (CSphere n)
      (GrothendieckAddGroup.of ζ.cls)) = 0 := by
    rw [suspensionBeta_apply, map_sub, sub_eq_zero, fixedPointPullback_of, fixedPointPullback_of,
      pointPullback_of, pointPullback_of]
    exact congrArg _ (cls_eq_cls_iff.2 h5).symm
  have h7 : (GrothendieckAddGroup.of ζ.cls : KGroup.{0, 0, 0, 0} 𝕜 G (Suspension (CSphere n))) =
      GrothendieckAddGroup.of D.cls + pointPullback 𝕜 G _ (GrothendieckAddGroup.of L.cls) := by
    rw [pointPullback_of, ← map_add]
    rfl
  rw [h7, map_add, suspensionBeta_pointPullback, add_zero] at h6
  rw [h1, map_sub, suspensionBeta_pointPullback, sub_zero, h6]

end Suspension

end TopComb
