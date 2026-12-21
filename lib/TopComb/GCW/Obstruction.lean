module

public import TopComb.GCW.CellularChains

/-!
# The obstruction cocycle of an equivariant map on a skeleton

T. tom Dieck, *Transformation Groups*, II(3.11), (3.12), for a discrete group `G`, in the
homological form: for a relative `G`-complex `(X, A)` and a `G`-map
`h : Xₙ → Y` the obstruction cochain is the composite
`c^{n+1}(h) = h_* ∘ ∂ : Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Xₙ) → Hₙ(Y)`,
an equivariant cochain with values in the representation `Hₙ(Y; R)`
(`TopComb.RelGCWComplex.obstructionCochain`). For an `(n − 1)`-connected `n`-simple `Y` the
Hurewicz isomorphism identifies `Hₙ(Y; ℤ)` with the book's coefficients `πₙ Y`.

* (3.11), cellular description: the value of `c^{n+1}(h)` on the basis vector of an ordinary cell
  is the class of the attaching sphere followed by `h`
  (`TopComb.RelGCWComplex.obstructionCochain_basis`);
* (3.11), one half of the exactness: `c^{n+1}(h) = 0` when `h` extends over `Xₙ₊₁`
  (`TopComb.RelGCWComplex.obstructionCochain_eq_zero_of_extends`);
* (3.12): `c^{n+1}(h)` is a cocycle (`TopComb.RelGCWComplex.obstructionCochain_isCocycle`);
* naturality in `Y` (`TopComb.RelGCWComplex.obstructionCochain_comp`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TopComb

section HomologyRep

variable (G : Type u) [Group G] (R : Type u) [CommRing R]
  (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- Translation by `g` on `Y`. -/
def smulTop (g : G) : TopCat.of Y ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun y ↦ g • y, continuous_const_smul g⟩

/-- The singular homology `Hₙ(Y; R)` of a `G`-space, as a representation of `G`. -/
def homologyRep (n : ℕ) : Rep R G :=
  Rep.of (X := ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of R R) n : ModuleCat R))
    { toFun g := (SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) n).hom
      map_one' := by
        have : smulTop G Y 1 = 𝟙 _ := by
          ext y
          exact one_smul G y
        rw [this, CategoryTheory.Functor.map_id, SSet.homologyMap_id]
        rfl
      map_mul' g h := by
        have : smulTop G Y (g * h) = smulTop G Y h ≫ smulTop G Y g := by
          ext y
          exact mul_smul g h y
        rw [this, CategoryTheory.Functor.map_comp, SSet.homologyMap_comp]
        rfl }

theorem homologyRep_ρ (n : ℕ) (g : G) :
    (homologyRep G R Y n).ρ g =
      (SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) n).hom := rfl

end HomologyRep

namespace RelGCWComplex

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- An equivariant map `h : Xₙ → Y` on the `n`-skeleton `Xₙ = skeletonLT (n + 1)`. -/
structure SkeletonGMap (n : ℕ) where
  /-- The underlying map. -/
  toFun : C(K.skeletonLT (n + 1), Y)
  map_smul : ∀ (g : G) (x : K.skeletonLT (n + 1)),
    toFun ⟨g • (x : X), K.smul_mem_skeletonLT g x.2⟩ = g • toFun x

variable {K}

/-- The map `h` on the classical `n`-skeleton, as a morphism of `TopCat`. -/
def SkeletonGMap.top {n : ℕ} (h : SkeletonGMap K (Y := Y) n) :
    letI := K.toRelCWComplex
    TauCeti.skeletonObj C (n + 1) ⟶ TopCat.of Y :=
  letI := K.toRelCWComplex
  TopCat.ofHom (h.toFun.comp ⟨Set.inclusion (by
    rw [show ((n + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) from rfl,
      K.coe_skeletonLT_toRelCWComplex (n + 1)]), continuous_inclusion _⟩)

omit [ContinuousConstSMul G Y] in
theorem SkeletonGMap.top_apply {n : ℕ} (h : SkeletonGMap K (Y := Y) n) (x) :
    letI := K.toRelCWComplex
    h.top x = h.toFun ⟨x.1, by
      rw [← K.coe_skeletonLT_toRelCWComplex (n + 1)]
      exact x.2⟩ := rfl

/-- Translation commutes with `h`, as morphisms of `TopCat` on the classical skeleton. -/
theorem SkeletonGMap.skeletonMap_comp_top {n : ℕ} (h : SkeletonGMap K (Y := Y) n) (g : G) :
    letI := K.toRelCWComplex
    TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1) ≫ h.top =
      h.top ≫ smulTop G Y g := by
  let := K.toRelCWComplex
  ext x
  change h.top ((TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1)).hom.toFun x) =
    g • h.top x
  rw [TauCeti.skeletonMap_apply]
  change h.toFun ⟨g • (x : X), _⟩ = g • h.toFun ⟨(x : X), _⟩
  exact h.map_smul g ⟨(x : X), by rw [← K.coe_skeletonLT_toRelCWComplex (n + 1)]; exact x.2⟩

variable (K)

/-- **tom Dieck II(3.11).** The obstruction cochain `c^{n+1}(h) : Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Y)`,
`h_* ∘ ∂`, as a morphism of representations. -/
def obstructionCochain {n : ℕ} (h : SkeletonGMap K (Y := Y) n) :
    (K.cellularChains R).X (n + 1) ⟶ homologyRep G R Y n :=
  letI := K.toRelCWComplex
  Rep.ofHom
    { toLinearMap := (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
        SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n).hom
      isIntertwining' g := by
        change (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
            SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n).hom ∘ₗ
            (TauCeti.cellularChainGroupMap C C (K.isCellular_smulHom g)
              (ModuleCat.of R R) (n + 1)).hom =
          (SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) n).hom ∘ₗ
            (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
              SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n).hom
        rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
        congr 1
        have hn0 := TopPair.singularHomologyδ_naturality
          (f := TauCeti.skeletonPairMap C C (K.isCellular_smulHom g) (n + 1))
          (R := ModuleCat.of R R) (n := n + 1) (m := n)
        have e1 : SSet.homologyMap (TopCat.toSSet.map
            (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1))) (ModuleCat.of R R) n ≫
            SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n =
            SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n ≫
            SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) n := by
          rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp,
            ← Functor.map_comp, h.skeletonMap_comp_top]
        rw [TauCeti.skeletonPairMap_snd] at hn0
        rw [TauCeti.cellularChainGroupMap_def]
        erw [← Category.assoc, ← hn0, Category.assoc, e1, Category.assoc] }

theorem obstructionCochain_hom {n : ℕ} (h : SkeletonGMap K (Y := Y) n) :
    letI := K.toRelCWComplex
    (K.obstructionCochain R h).hom.toLinearMap =
      (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
        SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n).hom := rfl

/-- **tom Dieck II(3.11), cellular description.** On the basis vector of an ordinary
`(n + 1)`-cell, the obstruction cochain is the image of the generator of `Hₙ(Sⁿ)` under the
attaching map of the cell followed by `h`. -/
theorem obstructionCochain_basis {n : ℕ} (h : SkeletonGMap K (Y := Y) n)
    (i : K.OrdCell (n + 1)) :
    letI := K.toRelCWComplex
    (K.obstructionCochain R h).hom (K.cellularBasis R (n + 1) i) =
      SSet.homologyMap (TopCat.toSSet.map (TauCeti.cellAttachingMap (C := C) i ≫ h.top))
        (ModuleCat.of R R) n
        ((TauCeti.reducedSingularHomologyι (ModuleCat.of R R) n).app
          (TopCat.diskBoundary.{u} (n + 1))
          ((TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1)) := by
  let := K.toRelCWComplex
  change (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
    SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n).hom
      (TauCeti.cellularChainBasis C R (n + 1) i) = _
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.skeletonPairδ_cellularChainBasis,
    Functor.map_comp, SSet.homologyMap_comp]
  rfl

/-- **tom Dieck II(3.12).** The obstruction cochain is a cocycle: `c^{n+1}(h) ∘ d = 0`. -/
theorem obstructionCochain_isCocycle {n : ℕ} (h : SkeletonGMap K (Y := Y) n) :
    (K.cellularChains R).d (n + 2) (n + 1) ≫ K.obstructionCochain R h = 0 := by
  let := K.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [Rep.hom_comp_toLinearMap, obstructionCochain_hom, cellularChains_d_hom,
    TauCeti.cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ]
  have h0 : (TauCeti.skeletonPairδ C (ModuleCat.of R R) (n + 1) ≫
      TauCeti.skeletonPairπ C (ModuleCat.of R R) (n + 1)) ≫
      (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
        SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n) = 0 := by
    rw [Category.assoc, ← Category.assoc (TauCeti.skeletonPairπ C (ModuleCat.of R R) (n + 1)),
      TauCeti.skeletonPairπ_comp_skeletonPairδ, zero_comp, comp_zero]
  exact (congrArg ModuleCat.Hom.hom h0).trans rfl

/-- **tom Dieck II(3.12)**, as a statement about the cochain complex `C_G(X, A; Hₙ Y)`: the
obstruction cochain is a cocycle. -/
theorem obstructionCochain_mem_cycles {n : ℕ} (h : SkeletonGMap K (Y := Y) n) :
    (K.cellularCochains R (homologyRep G R Y n)).d (n + 1) (n + 2)
      (K.obstructionCochain R h) = 0 :=
  K.obstructionCochain_isCocycle R h

/-- **tom Dieck II(3.11)**, the easy half of exactness: if `h` is the restriction of a map
`h' : Xₙ₊₁ → Y`, then `c^{n+1}(h) = 0`. -/
theorem obstructionCochain_eq_zero_of_extends {n : ℕ} (h : SkeletonGMap K (Y := Y) n)
    (h' : C(K.skeletonLT (n + 2), Y))
    (hext : ∀ x : K.skeletonLT (n + 1),
      h' ⟨x.1, K.skeletonLT_subset_succ (n + 1) x.2⟩ = h.toFun x) :
    K.obstructionCochain R h = 0 := by
  let := K.toRelCWComplex
  let h'top : TauCeti.skeletonObj C (n + 2) ⟶ TopCat.of Y :=
    TopCat.ofHom (h'.comp ⟨Set.inclusion (by
      rw [show ((n + 2 : ℕ) : ℕ∞) = ((n + 2 : ℕ) : ℕ∞) from rfl,
        K.coe_skeletonLT_toRelCWComplex (n + 2)]), continuous_inclusion _⟩)
  let ι : TauCeti.skeletonObj C (n + 1) ⟶ TauCeti.skeletonObj C (n + 2) :=
    (TauCeti.skeletonPair C (n + 1)).map
  have hfac : h.top = ι ≫ h'top := by
    ext x
    exact (hext _).symm
  have hδ : TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
      SSet.homologyMap (TopCat.toSSet.map ι) (ModuleCat.of R R) n = 0 :=
    TopPair.singularHomologyδ_comp _ _ _ _
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  have h0 : TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
      SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n = 0 := by
    rw [hfac, Functor.map_comp, SSet.homologyMap_comp, ← Category.assoc, hδ, zero_comp]
  rw [obstructionCochain_hom]
  exact (congrArg ModuleCat.Hom.hom h0).trans rfl

/-- The composite of an equivariant map on the `n`-skeleton with a `G`-map `k : Y → Y'`. -/
def SkeletonGMap.postcomp {Y' : Type u} [TopologicalSpace Y'] [MulAction G Y'] {n : ℕ}
    (h : SkeletonGMap K (Y := Y) n) (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y) :
    SkeletonGMap K (Y := Y') n :=
  ⟨k.comp h.toFun, fun g x ↦ by simp [h.map_smul, hk]⟩

/-- **tom Dieck p. 116**, naturality in `Y`: for a `G`-map `k : Y → Y'`,
`c^{n+1}(k h) = k_* c^{n+1}(h)`. -/
theorem obstructionCochain_comp {Y' : Type u} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousConstSMul G Y'] {n : ℕ} (h : SkeletonGMap K (Y := Y) n) (k : C(Y, Y'))
    (hk : ∀ (g : G) y, k (g • y) = g • k y) :
    (K.obstructionCochain R (SkeletonGMap.postcomp K h k hk)).hom.toLinearMap =
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom k)) (ModuleCat.of R R) n).hom ∘ₗ
        (K.obstructionCochain R h).hom.toLinearMap := by
  let := K.toRelCWComplex
  have e : (SkeletonGMap.postcomp K h k hk).top = h.top ≫ TopCat.ofHom k := rfl
  have h0 : TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫ SSet.homologyMap
      (TopCat.toSSet.map (SkeletonGMap.postcomp K h k hk).top) (ModuleCat.of R R) n =
      (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
        SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n) ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom k)) (ModuleCat.of R R) n := by
    rw [e, Functor.map_comp, SSet.homologyMap_comp, Category.assoc]
  exact congrArg ModuleCat.Hom.hom h0

end RelGCWComplex

end TopComb
