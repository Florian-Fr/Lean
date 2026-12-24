module

public import TopComb.KTheory.LensSpaceKernelBundles
public import TopComb.TransformationGroups.SuspensionKTheory
public import TopComb.TransformationGroups.SuspensionKTheoryHomotopy

@[expose] public section

/-!
# Underlying vector bundles

* `TopComb.EquivariantVectorBundle.forgetGroup`: the homomorphism `K_G(X) → K(X)`, for `𝕜 = ℝ` or
  `ℂ`, which assigns to a `G`-vector bundle the underlying vector bundle (the map `ψ` of G. E.
  Bredon, *Introduction to Compact Transformation Groups*, p. 360, before the passage to reduced
  groups).
* `TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic`: homotopic maps have isomorphic
  pull-backs.
* `TopComb.TopVectorBundle.exists_whitneySum_iso_product`: every vector bundle over a compact
  Hausdorff space is a summand of a trivial bundle.
* `TopComb.TopVectorBundle.exists_of_eq_zsmul_iff`: the class of a vector bundle in `K(X)` is a
  multiple of the class of the trivial line bundle if and only if the bundle is stably trivial.

Vector bundles are considered as equivariant vector bundles for the trivial group.
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle KTheory

namespace TopVectorBundle

variable {𝕜 : Type} [RCLike 𝕜] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Vector bundles as equivariant bundles for the trivial group -/

section TrivialGroup

/-- The pull-back along the identity. -/
def pullbackIdIso (D : TopVectorBundle.{0, 0, 0} 𝕜 X) : D.pullback (.id X) ≅ D :=
  isoMk (D.pullbackMap (.id X)) (D.continuous_pullbackMap _) (D.linearEquivAt_pullbackMap _)

/-- The pull-back of a pull-back. -/
def pullbackPullbackIso {Z : Type} [TopologicalSpace Z] (D : TopVectorBundle.{0, 0, 0} 𝕜 X)
    (f : C(Y, X)) (g : C(Z, Y)) : (D.pullback f).pullback g ≅ D.pullback (f.comp g) :=
  isoMk (fun e => ⟨e.proj, e.2⟩)
    (continuous_pullback_iff.2 ⟨((D.pullback f).pullback g).continuous_proj,
      (D.continuous_pullbackMap f).comp ((D.pullback f).continuous_pullbackMap g)⟩)
    fun z => ⟨.refl 𝕜 (D.Fiber (f (g z))), fun _ => rfl⟩

theorem lieGroup_punit : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PUnit.{1},
    LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) ∞ PUnit.{1} :=
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PUnit.{1} := ChartedSpace.ofDiscreteTopology
  ⟨inferInstance,
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }⟩

/-- Homotopy invariance of vector bundles over a compact Hausdorff space. -/
theorem nonempty_pullback_iso_of_homotopic_of_compactSpace [CompactSpace X]
    [CompactSpace Y] [T2Space Y]
    (D : TopVectorBundle.{0, 0, 0} 𝕜 Y) {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) :
    Nonempty (D.pullback f₀ ≅ D.pullback f₁) := by
  obtain ⟨H⟩ := h
  let _ : MulAction PUnit.{1} X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let _ : MulAction PUnit.{1} Y :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have _ : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  have _ : ContinuousSMul PUnit.{1} Y := ⟨continuous_snd⟩
  obtain ⟨_, _⟩ := lieGroup_punit
  let E : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 PUnit.{1} Y :=
    D.invariantPullback (.id Y) fun _ _ => rfl
  obtain ⟨i⟩ := EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) E (X := X)
    ⟨fun p => H (p.2, p.1), by fun_prop⟩ (fun _ _ _ => rfl) f₀ f₁ (fun _ _ => rfl)
    (fun _ _ => rfl) H.apply_zero H.apply_one
  exact ⟨(D.pullbackPullbackIso (.id Y) f₀).symm ≪≫
    (EquivariantVectorBundle.forget 𝕜 PUnit.{1} X).mapIso i ≪≫
      D.pullbackPullbackIso (.id Y) f₁⟩

/-- **Homotopy invariance of vector bundles**: the pull-backs of a vector bundle along homotopic
maps on a compact Hausdorff space are isomorphic. -/
theorem nonempty_pullback_iso_of_homotopic [CompactSpace X] [T2Space X]
    (D : TopVectorBundle.{0, 0, 0} 𝕜 Y) {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) :
    Nonempty (D.pullback f₀ ≅ D.pullback f₁) := by
  obtain ⟨H⟩ := h
  let j : unitInterval → C(X, unitInterval × X) := fun s => ⟨fun x => (s, x), by fun_prop⟩
  let K : C(unitInterval × X, Y) := H.toContinuousMap
  have h0 : f₀ = K.comp (j 0) := ContinuousMap.ext fun x => (H.apply_zero x).symm
  have h1 : f₁ = K.comp (j 1) := ContinuousMap.ext fun x => (H.apply_one x).symm
  obtain ⟨i⟩ := nonempty_pullback_iso_of_homotopic_of_compactSpace (D.pullback K)
    (f₀ := j 0) (f₁ := j 1) ⟨⟨⟨fun p => p, continuous_id⟩, fun _ => rfl, fun _ => rfl⟩⟩
  clear_value K
  subst h0 h1
  exact ⟨(D.pullbackPullbackIso _ _).symm ≪≫ i ≪≫ D.pullbackPullbackIso _ _⟩

/-- The product bundles of isomorphic vector spaces are isomorphic. -/
def productIso {V W : Type} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]
    (L : V ≃L[𝕜] W) : product 𝕜 X V ≅ product 𝕜 X W :=
  isoMk (fun e => (productHomeomorph 𝕜 X W).symm (e.proj, L (productHomeomorph 𝕜 X V e).2))
    ((productHomeomorph 𝕜 X W).symm.continuous.comp ((product 𝕜 X V).continuous_proj.prodMk
      (L.continuous.comp (continuous_snd.comp (productHomeomorph 𝕜 X V).continuous))))
    fun _ => ⟨L.toLinearEquiv, fun _ => rfl⟩

/-- `X × (V × W)` is the Whitney sum of `X × V` and `X × W`. -/
def productProdIso (V W : Type) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W] :
    product 𝕜 X (V × W) ≅ (product 𝕜 X V).whitneySum (product 𝕜 X W) :=
  isoMk (fun e => ⟨e.proj, (productHomeomorph 𝕜 X (V × W) e).2⟩)
    (continuous_whitneySum_iff.2 ⟨(product 𝕜 X (V × W)).continuous_proj,
      (productHomeomorph 𝕜 X V).symm.continuous.comp
        ((product 𝕜 X (V × W)).continuous_proj.prodMk (continuous_fst.comp
          (continuous_snd.comp (productHomeomorph 𝕜 X (V × W)).continuous))),
      (productHomeomorph 𝕜 X W).symm.continuous.comp
        ((product 𝕜 X (V × W)).continuous_proj.prodMk (continuous_snd.comp
          (continuous_snd.comp (productHomeomorph 𝕜 X (V × W)).continuous)))⟩)
    fun _ => ⟨.refl 𝕜 (V × W), fun _ => rfl⟩

/-- The pull-back of a trivial bundle. -/
def pullbackProductIso (V : Type) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
    (f : C(Y, X)) : (product 𝕜 X V).pullback f ≅ product 𝕜 Y V :=
  isoMk (fun e => (productHomeomorph 𝕜 Y V).symm
      (e.proj, (productHomeomorph 𝕜 X V ((product 𝕜 X V).pullbackMap f e)).2))
    ((productHomeomorph 𝕜 Y V).symm.continuous.comp
      (((product 𝕜 X V).pullback f).continuous_proj.prodMk (continuous_snd.comp
        ((productHomeomorph 𝕜 X V).continuous.comp ((product 𝕜 X V).continuous_pullbackMap f)))))
    fun _ => ⟨.refl 𝕜 V, fun _ => rfl⟩

theorem cls_pullback_whitneySum_product (D : TopVectorBundle.{0, 0, 0} 𝕜 X) (V : Type)
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
    (f : C(Y, X)) : ((D.whitneySum (product 𝕜 X V)).pullback f).cls =
      ((D.pullback f).whitneySum (product 𝕜 Y V)).cls :=
  (cls_eq_cls_iff.2 ⟨pullbackSumIso f D (product 𝕜 X V)⟩).trans
    (congrArg ((D.pullback f).cls + ·) (cls_eq_cls_iff.2 ⟨pullbackProductIso V f⟩))

variable (𝕜 X) in
/-- The class of the trivial line bundle. -/
def lineClass : IsoClasses.{0, 0, 0} 𝕜 X := cls (product 𝕜 X 𝕜)

/-- **The class of a trivial bundle** `X × V` is `dim V` times the class of the trivial line
bundle. -/
theorem cls_product (V : Type) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] :
    (product 𝕜 X V : TopVectorBundle.{0, 0, 0} 𝕜 X).cls =
      Module.finrank 𝕜 V • lineClass 𝕜 X := by
  have h : ∀ n : ℕ, (product 𝕜 X (Fin n → 𝕜) : TopVectorBundle.{0, 0, 0} 𝕜 X).cls =
      n • lineClass 𝕜 X := fun n => by
    induction n with
    | zero =>
      rw [zero_smul]
      exact cls_eq_zero _ fun _ => inferInstanceAs (Subsingleton (Fin 0 → 𝕜))
    | succ n ih =>
      let L : (Fin (n + 1) → 𝕜) ≃L[𝕜] (Fin n → 𝕜) × 𝕜 :=
        .ofFinrankEq (by simp)
      rw [cls_eq_cls_iff.2 ⟨productIso L ≪≫ productProdIso (Fin n → 𝕜) 𝕜⟩, cls_whitneySum, ih,
        succ_nsmul, lineClass]
  exact (cls_eq_cls_iff.2 ⟨productIso (EquivariantVectorBundle.coordinates 𝕜 V)⟩).trans (h _)

/-- **Every vector bundle over a compact Hausdorff space is a summand of a trivial bundle.** -/
theorem exists_whitneySum_iso_product [CompactSpace X] [T2Space X]
    (D : TopVectorBundle.{0, 0, 0} 𝕜 X) : ∃ (D' : TopVectorBundle.{0, 0, 0} 𝕜 X) (n : ℕ),
      Nonempty (D.whitneySum D' ≅ product 𝕜 X (Fin n → 𝕜)) := by
  let _ : MulAction PUnit.{1} X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have _ : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  obtain ⟨_, _⟩ := lieGroup_punit
  let E : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 PUnit.{1} X :=
    D.invariantPullback (.id X) fun _ _ => rfl
  obtain ⟨F, hF⟩ := E.exists_isInverse_of_compactSpace
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, ⟨i⟩⟩ := hF
  exact ⟨F.toTopVectorBundle, Module.finrank 𝕜 V,
    ⟨sumCongrIso D.pullbackIdIso.symm (Iso.refl _) ≪≫
      (EquivariantVectorBundle.forget 𝕜 PUnit.{1} X).mapIso i ≪≫
        productIso (EquivariantVectorBundle.coordinates 𝕜 V)⟩⟩

/-- A vector bundle over a compact Hausdorff space is a retract of a trivial bundle. -/
theorem exists_retraction [CompactSpace X] [T2Space X] (D : TopVectorBundle.{0, 0, 0} 𝕜 X) :
    ∃ (n : ℕ) (i : D ⟶ product 𝕜 X (Fin n → 𝕜)) (r : product 𝕜 X (Fin n → 𝕜) ⟶ D),
      i ≫ r = 𝟙 D := by
  obtain ⟨D', n, ⟨φ⟩⟩ := D.exists_whitneySum_iso_product
  let j : D ⟶ D.whitneySum D' :=
    { app := fun x => LinearMap.inl 𝕜 (D.Fiber x) (D'.Fiber x)
      continuous_total := continuous_whitneySum_mk D.continuous_proj continuous_id
        (D'.continuous_zero.comp D.continuous_proj) }
  let q : D.whitneySum D' ⟶ D :=
    { app := fun x => LinearMap.fst 𝕜 (D.Fiber x) (D'.Fiber x)
      continuous_total := D.continuous_whitneyFst D' }
  have h : j ≫ q = 𝟙 D := hom_ext fun _ => rfl
  exact ⟨n, j ≫ φ.hom, φ.inv ≫ q, by rw [Category.assoc, φ.hom_inv_id_assoc, h]⟩

end TrivialGroup

/-! ### Stable triviality -/

section Stable

/-- A vector bundle is **stably trivial** if its Whitney sum with a trivial bundle is trivial. -/
def IsStablyTrivial (D : TopVectorBundle.{0, 0, 0} 𝕜 X) : Prop :=
  ∃ m n : ℕ, Nonempty (D.whitneySum (product 𝕜 X (Fin m → 𝕜)) ≅ product 𝕜 X (Fin n → 𝕜))

/-- A vector bundle is **stably divisible by `p`** if its Whitney sum with a trivial bundle is
isomorphic to the direct sum of `p` copies of a vector bundle. The condition is an equation between
isomorphism classes, where `cls D + cls D'` is the class of `D ⊕ D'`. -/
def IsStablyDivisible (p : ℕ) (D : TopVectorBundle.{0, 0, 0} 𝕜 X) : Prop :=
  ∃ (m : ℕ) (E : TopVectorBundle.{0, 0, 0} 𝕜 X),
    (D.whitneySum (product 𝕜 X (Fin m → 𝕜))).cls = p • E.cls

theorem IsStablyDivisible.pullback {p : ℕ} {D : TopVectorBundle.{0, 0, 0} 𝕜 X}
    (h : D.IsStablyDivisible p) (f : C(Y, X)) : (D.pullback f).IsStablyDivisible p := by
  obtain ⟨m, E, h⟩ := h
  refine ⟨m, E.pullback f, ?_⟩
  have h1 := congrArg (pullbackClasses f) h
  rw [map_nsmul, pullbackClasses_cls, pullbackClasses_cls] at h1
  rw [← h1]
  exact (cls_pullback_whitneySum_product D _ f).symm

theorem IsStablyTrivial.pullback {D : TopVectorBundle.{0, 0, 0} 𝕜 X} (h : D.IsStablyTrivial)
    (f : C(Y, X)) : (D.pullback f).IsStablyTrivial := by
  obtain ⟨m, n, ⟨i⟩⟩ := h
  let j : (D.whitneySum (product 𝕜 X (Fin m → 𝕜))).pullback f ≅
      (product 𝕜 X (Fin n → 𝕜)).pullback f := (pullbackFunctor 𝕜 f).mapIso i
  exact ⟨m, n, cls_eq_cls_iff.1 ((cls_pullback_whitneySum_product D _ f).symm.trans
    (cls_eq_cls_iff.2 ⟨j ≪≫ pullbackProductIso _ f⟩))⟩

theorem IsStablyDivisible.of_iso {p : ℕ} {D D' : TopVectorBundle.{0, 0, 0} 𝕜 X}
    (h : D.IsStablyDivisible p) (i : D ≅ D') : D'.IsStablyDivisible p := by
  obtain ⟨m, E, h⟩ := h
  exact ⟨m, E, (congrArg (· + (product 𝕜 X (Fin m → 𝕜)).cls)
    (cls_eq_cls_iff.2 ⟨i⟩ : D.cls = D'.cls)).symm.trans h⟩

/-- The class in `K(X)` of a bundle which is stably divisible by `p`. -/
theorem IsStablyDivisible.exists_of_eq {p : ℕ} {D : TopVectorBundle.{0, 0, 0} 𝕜 X}
    (h : D.IsStablyDivisible p) : ∃ (a : KGroup.{0, 0, 0} 𝕜 X) (m : ℤ),
      GrothendieckAddGroup.of D.cls = p • a + m • GrothendieckAddGroup.of (lineClass 𝕜 X) := by
  obtain ⟨m, E, h⟩ := h
  refine ⟨GrothendieckAddGroup.of E.cls, -m, ?_⟩
  have h1 : D.cls + m • lineClass 𝕜 X = p • E.cls := by
    have h2 := cls_product (𝕜 := 𝕜) (X := X) (Fin m → 𝕜)
    rw [Module.finrank_fin_fun] at h2
    rw [← h, ← h2]
    rfl
  have h2 := congrArg GrothendieckAddGroup.of h1
  rw [map_add, map_nsmul, map_nsmul] at h2
  rw [← h2, neg_smul, natCast_zsmul, add_neg_cancel_right]

theorem IsStablyTrivial.of_iso {D D' : TopVectorBundle.{0, 0, 0} 𝕜 X}
    (h : D.IsStablyTrivial) (i : D ≅ D') : D'.IsStablyTrivial := by
  obtain ⟨m, n, ⟨j⟩⟩ := h
  exact ⟨m, n, cls_eq_cls_iff.1 ((congrArg (· + (product 𝕜 X (Fin m → 𝕜)).cls)
    (cls_eq_cls_iff.2 ⟨i⟩ : D.cls = D'.cls)).symm.trans (cls_eq_cls_iff.2 ⟨j⟩))⟩

variable [CompactSpace X] [T2Space X]

/-- **Stable equality**: two classes of vector bundles over a compact Hausdorff space have the same
image in `K(X)` if and only if they are equal after the addition of a trivial bundle. -/
theorem of_eq_of_iff {a b : IsoClasses.{0, 0, 0} 𝕜 X} :
    (GrothendieckAddGroup.of a : KGroup 𝕜 X) = GrothendieckAddGroup.of b ↔
      ∃ n : ℕ, a + n • lineClass 𝕜 X = b + n • lineClass 𝕜 X := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := grothendieck_of_eq_of_iff.1 h
    obtain ⟨K, rfl⟩ := cls_surjective c
    obtain ⟨K', n, i⟩ := K.exists_whitneySum_iso_product
    have h1 : K.cls + K'.cls = n • lineClass 𝕜 X := by
      rw [← cls_whitneySum, cls_eq_cls_iff.2 i, cls_product, Module.finrank_fin_fun]
    refine ⟨n, ?_⟩
    rw [← h1, ← add_assoc, ← add_assoc, add_comm a, add_comm b, hc]
  · rintro ⟨n, h⟩
    exact grothendieck_of_eq_of_iff.2 ⟨n • lineClass 𝕜 X, by rw [add_comm, h, add_comm]⟩

/-- **The class of a bundle in `K(X)` is a multiple of the class of the trivial line bundle if and
only if the bundle is stably trivial.** -/
theorem exists_of_eq_zsmul_iff (D : TopVectorBundle.{0, 0, 0} 𝕜 X) :
    (∃ m : ℤ, (GrothendieckAddGroup.of D.cls : KGroup 𝕜 X) =
      m • GrothendieckAddGroup.of (lineClass 𝕜 X)) ↔ D.IsStablyTrivial := by
  constructor
  · rintro ⟨m, h⟩
    have h1 : (GrothendieckAddGroup.of (D.cls + (-m).toNat • lineClass 𝕜 X) : KGroup 𝕜 X) =
        GrothendieckAddGroup.of (m.toNat • lineClass 𝕜 X) := by
      rw [map_add, map_nsmul, map_nsmul, h, ← natCast_zsmul, ← natCast_zsmul, ← add_smul]
      congr 1
      omega
    obtain ⟨n, hn⟩ := of_eq_of_iff.1 h1
    rw [add_assoc, ← add_smul, ← add_smul] at hn
    refine ⟨(-m).toNat + n, m.toNat + n, cls_eq_cls_iff.1 ?_⟩
    rw [cls_whitneySum, cls_product, cls_product, Module.finrank_fin_fun, Module.finrank_fin_fun,
      hn]
  · rintro ⟨m, n, i⟩
    have h := cls_eq_cls_iff.2 i
    rw [cls_whitneySum, cls_product, cls_product, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    refine ⟨n - m, ?_⟩
    have h1 := congrArg (GrothendieckAddGroup.of : IsoClasses 𝕜 X → KGroup 𝕜 X) h
    rw [map_add, map_nsmul, map_nsmul] at h1
    rw [sub_smul, natCast_zsmul, natCast_zsmul, ← h1, add_sub_cancel_right]

end Stable

end TopVectorBundle

/-! ### The forgetful homomorphism -/

namespace EquivariantVectorBundle

section Forget

variable (𝕜 : Type) [RCLike 𝕜] (G : Type) [Group G] [TopologicalSpace G]
  (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The additive map from the isomorphism classes of `G`-vector bundles to the isomorphism classes
of vector bundles which forgets the action. -/
def forgetClasses : IsoClasses.{0, 0, 0, 0} 𝕜 G X →+ TopVectorBundle.IsoClasses.{0, 0, 0} 𝕜 X where
  toFun := Quotient.map (fun E => E.toTopVectorBundle) fun _ _ ⟨i⟩ => ⟨(forget 𝕜 G X).mapIso i⟩
  map_zero' := TopVectorBundle.cls_eq_zero (zeroBundle 𝕜 G X).toTopVectorBundle fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  map_add' := by
    rintro ⟨E⟩ ⟨F⟩
    rfl

/-- **The forgetful homomorphism** `K_G(X) → K(X)`, which assigns to a `G`-vector bundle the
underlying vector bundle (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 360). -/
def forgetGroup : KGroup.{0, 0, 0, 0} 𝕜 G X →+ TopVectorBundle.KGroup.{0, 0, 0} 𝕜 X :=
  mapGroup (forgetClasses 𝕜 G X)

variable {𝕜 G X}

theorem forgetGroup_of (E : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G X) :
    forgetGroup 𝕜 G X (GrothendieckAddGroup.of E.cls) =
      GrothendieckAddGroup.of E.toTopVectorBundle.cls :=
  mapGroup_of _ _

/-- The underlying bundle of the bundle defined by a representation is trivial. -/
theorem forgetGroup_pointPullback (a : KGroup.{0, 0, 0, 0} 𝕜 G PUnit) :
    ∃ m : ℤ, forgetGroup 𝕜 G X (pointPullback 𝕜 G X a) =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 X) := by
  have h : ∀ V : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit,
      forgetGroup 𝕜 G X (pointPullback 𝕜 G X (GrothendieckAddGroup.of V.cls)) =
        (Module.finrank 𝕜 V.PointFiber : ℤ) •
          GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 X) := fun V => by
    rw [pointPullback_of, forgetGroup_of, natCast_zsmul, ← map_nsmul,
      ← TopVectorBundle.cls_product]
    rfl
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨V, rfl⟩ := cls_surjective b
  obtain ⟨W, rfl⟩ := cls_surjective c
  exact ⟨_, by rw [map_sub, map_sub, h, h, ← sub_smul]⟩

end Forget

end EquivariantVectorBundle

end TopComb
