module

public import TopComb.EquivariantHopf.SimpleTargets.SkeletonPairs
public import TopComb.GCW.ObstructionExtension

/-!
# The obstruction cochain of an equivariant map to an `n`-simple space

T. tom Dieck, *Transformation Groups*, II(3.11), (3.12), for a discrete group `G` and `n ≥ 2`. Let
`Y` be a path connected `n`-simple `G`-space. No connectivity below dimension `n` is assumed. The
group `πₙ(Y)` is a representation of `G`, since for `n`-simple spaces it is the set `[Sⁿ, Y]` of
free homotopy classes (`TopComb.SimpleTarget.homotopyRep`). For a relative `G`-complex `(X, A)`
and a `G`-map `h : Xₙ → Y` the obstruction cochain
`c^{n+1}(h) : Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)` sends the basis vector of a cell with attaching map `φ` to
`[h ∘ φ]` (`TopComb.RelGCWComplex.simpleObstructionCochain`). For the pairs of skeleta the
homomorphism `TopComb.SimpleTarget.exists_pairValue` shows that `c^{n+1}(h)` is described in the
same way on all maps of pairs `(Dⁿ⁺¹, Sⁿ) → (Xₙ₊₁, Xₙ)`, which gives

* the naturality in the complex (`TopComb.RelGCWComplex.simpleObstructionCochain_precomp`);
* the cocycle property (3.12) (`TopComb.RelGCWComplex.simpleObstructionCochain_isCocycle`).

The exactness (3.11), that `h` extends over `Xₙ₊₁` if and only if `c^{n+1}(h) = 0`, holds for free
cells (`TopComb.RelGCWComplex.simpleObstructionCochain_eq_zero_iff_exists_extend`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Metric TauCeti
open scoped Topology.Homotopy

namespace TopComb

namespace SimpleTarget

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  [MulAction G Y] [ContinuousConstSMul G Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

/-- The map induced by `f : Y → Y'` on homotopy groups of `n`-simple spaces, with respect to
arbitrary base points. -/
def valueMap {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y') (f : C(Y, Y')) :
    Additive (π_ (d + 2) Y y₀) →+ Additive (π_ (d + 2) Y' y₁) :=
  ((hY'.homotopyGroupMulEquiv (f y₀) y₁).toMonoidHom.comp (HomotopyGroup.mapHom f rfl)).toAdditive

/-- `valueMap` is the composition with `f` on free homotopy classes of maps `Sⁿ → Y`. -/
theorem valueMap_sphereValue {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y') (f : C(Y, Y')) (x) :
    valueMap y₀ hY' y₁ f (.ofMul (sphereValue hY y₀ x)) =
      .ofMul (sphereValue hY' y₁ (.mapRight f x)) :=
  congrArg Additive.ofMul (sphereValue_mapRight hY y₀ hY' y₁ f x).symm

/-- Translation by `g` on `Y`. -/
def translation (g : G) : C(Y, Y) := ⟨fun y ↦ g • y, continuous_const_smul g⟩

variable (G)

/-- The homotopy group `πₙ(Y)` of an `n`-simple `G`-space, as a representation of `G`: an element
`g` acts by composition with the translation on the set `[Sⁿ, Y]` of free homotopy classes. -/
def homotopyRep : Rep ℤ G :=
  Rep.of (X := Additive (π_ (d + 2) Y y₀))
    { toFun g := (valueMap y₀ hY y₀ (translation g)).toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        obtain ⟨z, rfl⟩ : ∃ z, .ofMul (sphereValue hY y₀ z) = x :=
          ⟨_, (sphereValue hY y₀).apply_symm_apply x.toMul⟩
        refine (valueMap_sphereValue hY y₀ hY y₀ _ z).trans ?_
        have h1 : translation (1 : G) = .id Y := ContinuousMap.ext fun y ↦ one_smul G y
        rw [h1, ContinuousMap.FreeHomotopySet.mapRight_id]
        rfl
      map_mul' g h := LinearMap.ext fun x ↦ by
        obtain ⟨z, rfl⟩ : ∃ z, .ofMul (sphereValue hY y₀ z) = x :=
          ⟨_, (sphereValue hY y₀).apply_symm_apply x.toMul⟩
        refine (valueMap_sphereValue hY y₀ hY y₀ _ z).trans ?_
        have h1 : translation (Y := Y) (g * h) = (translation g).comp (translation h) :=
          ContinuousMap.ext fun y ↦ mul_smul g h y
        rw [h1, ContinuousMap.FreeHomotopySet.mapRight_comp]
        refine (valueMap_sphereValue hY y₀ hY y₀ _ _).symm.trans ?_
        exact congrArg _ (valueMap_sphereValue hY y₀ hY y₀ _ z).symm }

theorem homotopyRep_ρ_sphereValue (g : G) (x) :
    (homotopyRep G hY y₀).ρ g (.ofMul (sphereValue hY y₀ x)) =
      .ofMul (sphereValue hY y₀ (.mapRight (translation g) x)) :=
  valueMap_sphereValue hY y₀ hY y₀ _ x

end SimpleTarget

namespace RelGCWComplex

open SimpleTarget

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

variable {K} in
omit [PathConnectedSpace Y] [ContinuousConstSMul G Y] in
/-- The composite of `h : Xₙ → Y` with the attaching map of an ordinary `(n + 1)`-cell, as a map of
the standard sphere. -/
def SkeletonGMap.attach {n : ℕ} (h : SkeletonGMap K (Y := Y) n) (i : K.OrdCell (n + 1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Y) :=
  letI := K.toRelCWComplex
  h.top.hom.comp ((cellAttachingMap (C := C) i).hom.comp (sphereUp n))

variable {K} in
omit [PathConnectedSpace Y] in
/-- The attaching map of the cell `(j, gqH_j)` is the translate of that of the cell `(j, qH_j)`. -/
theorem SkeletonGMap.attach_smul {n : ℕ} (h : SkeletonGMap K (Y := Y) n)
    (i : K.OrdCell (n + 1)) (g : G) :
    h.attach ⟨i.1, g • i.2⟩ = (translation g).comp (h.attach i) := by
  let := K.toRelCWComplex
  refine ContinuousMap.ext fun x ↦ ?_
  refine Eq.trans (congrArg h.toFun (Subtype.ext ?_)) (h.map_smul g
    ⟨(cellAttachingMap (C := C) i (sphereUp n x)).1, by
      rw [← K.coe_skeletonLT_toRelCWComplex (n + 1)]
      exact (cellAttachingMap (C := C) i (sphereUp n x)).2⟩)
  refine (coe_cellAttachingMap_apply (C := C) (⟨i.1, g • i.2⟩ : K.OrdCell (n + 1)) _).trans ?_
  refine Eq.trans ?_ (congrArg (g • ·) (coe_cellAttachingMap_apply (C := C) i (sphereUp n x))).symm
  exact ((K.cells (n + 1)).smul_ordMap g i _).symm

/-- The linear map underlying the obstruction cochain: the basis vector of a cell with attaching
map `φ` is sent to the class of `h ∘ φ`. -/
def simpleObstructionLinearMap (h : SkeletonGMap K (Y := Y) (d + 2)) :
    ((K.cellularChains ℤ).X (d + 3)) →ₗ[ℤ] Additive (HomotopyGroup.Pi (d + 2) Y y₀) :=
  (K.cellularBasis ℤ (d + 3)).constr ℤ fun i ↦
    Additive.ofMul (sphereValue hY y₀ (.mk (h.attach i)))

omit [ContinuousConstSMul G Y] in
theorem simpleObstructionLinearMap_basis (h : SkeletonGMap K (Y := Y) (d + 2))
    (i : K.OrdCell (d + 3)) :
    K.simpleObstructionLinearMap hY y₀ h (K.cellularBasis ℤ (d + 3) i) =
      Additive.ofMul (sphereValue hY y₀ (.mk (h.attach i))) :=
  (K.cellularBasis ℤ (d + 3)).constr_basis ..

/-- **tom Dieck II(3.11), for `n`-simple targets.** The obstruction cochain
`c^{n+1}(h) : Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)`, `n = d + 2`, of a `G`-map `h : Xₙ → Y`: the basis vector
of an ordinary cell with the attaching map `φ` is sent to the class of `h ∘ φ`. -/
def simpleObstructionCochain (h : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.cellularChains ℤ).X (d + 3) ⟶ homotopyRep G hY y₀ :=
  Rep.ofHom
    { toLinearMap := K.simpleObstructionLinearMap hY y₀ h
      isIntertwining' g := (K.cellularBasis ℤ (d + 3)).ext fun i ↦
        (congrArg (K.simpleObstructionLinearMap hY y₀ h)
          (K.cellularChains_basis ℤ (d + 3) g i)).trans <|
        (K.simpleObstructionLinearMap_basis hY y₀ h _).trans <|
        ((congrArg (fun f ↦ Additive.ofMul (sphereValue hY y₀ (.mk f)))
          (h.attach_smul i g)).trans
            (homotopyRep_ρ_sphereValue G hY y₀ g (.mk (h.attach i))).symm).trans <|
        congrArg ((homotopyRep G hY y₀).ρ g)
          (K.simpleObstructionLinearMap_basis hY y₀ h i).symm }

/-- The value of the obstruction cochain on the basis vector of a cell. -/
theorem simpleObstructionCochain_basis (h : SkeletonGMap K (Y := Y) (d + 2))
    (i : K.OrdCell (d + 3)) :
    (K.simpleObstructionCochain hY y₀ h).hom (K.cellularBasis ℤ (d + 3) i) =
      Additive.ofMul (sphereValue hY y₀ (.mk (h.attach i))) :=
  K.simpleObstructionLinearMap_basis hY y₀ h i

/-- Two cochains with values in `πₙ(Y)` are equal if they agree on the basis vectors. -/
theorem simpleCochain_ext {n : ℕ} {M : Rep ℤ G} {c c' : (K.cellularChains ℤ).X n ⟶ M}
    (h : ∀ i, c.hom (K.cellularBasis ℤ n i) = c'.hom (K.cellularBasis ℤ n i)) : c = c' :=
  Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    ((K.cellularBasis ℤ n).ext h))

/-- The obstruction cochain depends only on the homotopy class of `h`. -/
theorem simpleObstructionCochain_congr {h h' : SkeletonGMap K (Y := Y) (d + 2)}
    (hh : h.toFun.Homotopic h'.toFun) :
    K.simpleObstructionCochain hY y₀ h = K.simpleObstructionCochain hY y₀ h' := by
  refine K.simpleCochain_ext fun i ↦ ?_
  rw [simpleObstructionCochain_basis, simpleObstructionCochain_basis]
  congr 2
  let := K.toRelCWComplex
  have h1 : h.top.hom.Homotopic h'.top.hom := hh.comp (.refl _)
  exact ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.2 (h1.comp (.refl _))

/-- **tom Dieck p. 116**, naturality in the target: `c^{n+1}(k ∘ h) = k_* c^{n+1}(h)`. -/
theorem simpleObstructionCochain_comp {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousConstSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y')
    (y₁ : Y') (h : SkeletonGMap K (Y := Y) (d + 2)) (k : C(Y, Y'))
    (hk : ∀ (g : G) y, k (g • y) = g • k y) (x : (K.cellularChains ℤ).X (d + 3)) :
    (K.simpleObstructionCochain hY' y₁ (SkeletonGMap.postcomp K h k hk)).hom x =
      valueMap y₀ hY' y₁ k ((K.simpleObstructionCochain hY y₀ h).hom x) := by
  refine LinearMap.congr_fun (f := (K.simpleObstructionCochain hY' y₁
    (SkeletonGMap.postcomp K h k hk)).hom.toLinearMap)
    (g := (valueMap y₀ hY' y₁ k).toIntLinearMap ∘ₗ
      (K.simpleObstructionCochain hY y₀ h).hom.toLinearMap)
    ((K.cellularBasis ℤ (d + 3)).ext fun i ↦ ?_) x
  refine (K.simpleObstructionCochain_basis hY' y₁ _ i).trans (Eq.trans ?_ (congrArg
    (valueMap y₀ hY' y₁ k) (K.simpleObstructionCochain_basis hY y₀ h i)).symm)
  exact (valueMap_sphereValue hY y₀ hY' y₁ k (.mk (h.attach i))).symm

/-- **The obstruction cochain on maps of pairs.** For every map of pairs
`ς : (Dⁿ⁺¹, Sⁿ) → (Xₙ₊₁, Xₙ)` the image of the generator of `Hₙ₊₁(Dⁿ⁺¹, Sⁿ)` is sent to the class of
`h ∘ ς` on `Sⁿ`, and the images of spherical classes of `Hₙ₊₁(Xₙ₊₁)` are sent to `0`. -/
theorem simpleObstructionCochain_pairs (h : SkeletonGMap K (Y := Y) (d + 2)) :
    letI := K.toRelCWComplex
    (∀ ς : diskBoundaryPair.{0} (d + 3) ⟶ skeletonPair C (d + 3),
      (K.simpleObstructionCochain hY y₀ h).hom
        (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3)
          ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
        Additive.ofMul (sphereValue hY y₀
          (.mk (h.top.hom.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2))))))) ∧
      ∀ f : TopCat.diskBoundary.{0} (d + 4) ⟶ skeletonObj C (d + 4),
        (K.simpleObstructionCochain hY y₀ h).hom (skeletonPairπ C (ModuleCat.of ℤ ℤ) (d + 3)
          (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) (d + 3)
            ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (d + 3)).app
              (TopCat.diskBoundary.{0} (d + 4))
              ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)))) =
          0 := by
  let := K.toRelCWComplex
  obtain ⟨φ, h1, h2⟩ := exists_pairValue hY y₀ (P := skeletonPair C (d + 3)) h.top.hom
    (exists_joined_skeletonPair C (d + 2)) (nonempty_subspaceCubeDeformation_skeletonPair C (d + 2))
  have h3 : (K.simpleObstructionCochain hY y₀ h).hom.toLinearMap = φ := by
    refine (K.cellularBasis ℤ (d + 3)).ext fun i ↦ ?_
    refine (K.simpleObstructionCochain_basis hY y₀ h i).trans ?_
    have h4 : K.cellularBasis ℤ (d + 3) i = TopPair.singularHomologyMap
        (characteristicCellPairMap C i) (ModuleCat.of ℤ ℤ) (d + 3)
          ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1) :=
      (cellularChainBasis_apply C ℤ (d + 3) i).trans (ConcreteCategory.congr_hom
        (ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap C
          (ModuleCat.of ℤ ℤ) (d + 3) i) 1)
    rw [h4]
    refine Eq.trans ?_ (h1 _).symm
    rw [characteristicCellPairMap_snd]
    rfl
  exact ⟨fun ς ↦ (LinearMap.congr_fun h3 _).trans (h1 ς),
    fun f ↦ (LinearMap.congr_fun h3 _).trans (h2 f)⟩

/-- **tom Dieck II(3.12), for `n`-simple targets.** The obstruction cochain is a cocycle. -/
theorem simpleObstructionCochain_isCocycle (h : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.cellularChains ℤ).d (d + 4) (d + 3) ≫ K.simpleObstructionCochain hY y₀ h = 0 := by
  let := K.toRelCWComplex
  refine K.simpleCochain_ext fun i ↦ ?_
  have h1 : ((K.cellularChains ℤ).d (d + 4) (d + 3)).hom (K.cellularBasis ℤ (d + 4) i) =
      skeletonPairπ C (ModuleCat.of ℤ ℤ) (d + 3) (skeletonPairδ C (ModuleCat.of ℤ ℤ) (d + 3)
        (cellularChainBasis C ℤ (d + 4) i)) :=
    (LinearMap.congr_fun (K.cellularChains_d_hom ℤ (d + 3)) _).trans (ConcreteCategory.congr_hom
      (cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ C (ModuleCat.of ℤ ℤ) (d + 3)) _)
  refine (congrArg (K.simpleObstructionCochain hY y₀ h).hom h1).trans ?_
  rw [skeletonPairδ_cellularChainBasis]
  exact (K.simpleObstructionCochain_pairs hY y₀ h).2 _

/-- **tom Dieck II(3.12)**, as a statement about the cochain complex `C_G(X, A; πₙ Y)`. -/
theorem simpleObstructionCochain_mem_cycles (h : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.cellularCochains ℤ (homotopyRep G hY y₀)).d (d + 3) (d + 4)
      (K.simpleObstructionCochain hY y₀ h) = 0 :=
  K.simpleObstructionCochain_isCocycle hY y₀ h

/-- **tom Dieck II(3.11), naturality in the complex.** For a cellular `G`-map
`f : (X', A') → (X, A)` the obstruction cochain of `h ∘ f` is `c^{n+1}(h) ∘ f_♯`. -/
theorem simpleObstructionCochain_precomp {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (h : SkeletonGMap K (Y := Y) (d + 2)) (f : CellularGMap K' K) :
    K'.simpleObstructionCochain hY y₀ (h.precomp f) =
      (cellularChainsMap ℤ f).f (d + 3) ≫ K.simpleObstructionCochain hY y₀ h := by
  let := K.toRelCWComplex
  let := K'.toRelCWComplex
  refine K'.simpleCochain_ext fun i ↦ ?_
  let R := ModuleCat.of ℤ ℤ
  have h1 : ((cellularChainsMap ℤ f).f (d + 3)).hom (K'.cellularBasis ℤ (d + 3) i) =
      TopPair.singularHomologyMap (characteristicCellPairMap C' i ≫
        skeletonPairMap C' C f.isCellular (d + 3)) R (d + 3)
          ((singularHomologyDiskBoundaryPairIso R (d + 3)).inv 1) := by
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
    refine (ConcreteCategory.congr_hom (cellularChainGroupMap_def C' C f.isCellular R (d + 3))
      (cellularChainBasis C' ℤ (d + 3) i)).trans ?_
    refine congrArg (TopPair.singularHomologyMap (skeletonPairMap C' C f.isCellular (d + 3))
      R (d + 3)) ?_
    exact (cellularChainBasis_apply C' ℤ (d + 3) i).trans (ConcreteCategory.congr_hom
      (ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap C'
        (ModuleCat.of ℤ ℤ) (d + 3) i) 1)
  refine Eq.trans ?_ (congrArg (K.simpleObstructionCochain hY y₀ h).hom h1).symm
  refine Eq.trans ?_ ((K.simpleObstructionCochain_pairs hY y₀ h).1 _).symm
  refine (K'.simpleObstructionCochain_basis hY y₀ _ i).trans ?_
  congr 3
  refine ContinuousMap.ext fun x ↦ ?_
  have h2 : TopPair.Hom.snd (characteristicCellPairMap C' i ≫
      skeletonPairMap C' C f.isCellular (d + 3)) =
      cellAttachingMap (C := C') i ≫ skeletonMap C' C f.isCellular (d + 3) :=
    congrArg₂ (· ≫ ·) (characteristicCellPairMap_snd C' i)
      (skeletonPairMap_snd C' C f.isCellular (d + 3))
  have h3 : skeletonMap C' C f.isCellular (d + 3) ≫ h.top = (h.precomp f).top := by
    ext x
    change h.top ((skeletonMap C' C f.isCellular (d + 3)).hom.toFun x) = _
    rw [skeletonMap_apply]
    rfl
  rw [h2]
  exact (ConcreteCategory.congr_hom h3 (cellAttachingMap (C := C') i (sphereUp (d + 2) x))).symm

/-- **tom Dieck II(3.11), exactness**, for `n`-simple targets, `n = d + 2`, and free
`(n + 1)`-cells: a `G`-map `h : Xₙ → Y` extends to a `G`-map `Xₙ₊₁ → Y` if and only if
`c^{n+1}(h) = 0`. -/
theorem simpleObstructionCochain_eq_zero_iff_exists_extend
    (hfree : ∀ j, K.isotropy (d + 3) j = ⊥) (h : SkeletonGMap K (Y := Y) (d + 2)) :
    K.simpleObstructionCochain hY y₀ h = 0 ↔ ∃ h' : SkeletonGMap K (Y := Y) (d + 3),
      ∀ x : K.skeletonLT (d + 3),
        h'.toFun ⟨x.1, K.skeletonLT_subset_succ (d + 3) x.2⟩ = h.toFun x := by
  let := K.toRelCWComplex
  have : ContinuousSMul G Y := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  have hnull (i : K.OrdCell (d + 3)) :
      (K.simpleObstructionCochain hY y₀ h).hom (K.cellularBasis ℤ (d + 3) i) = 0 ↔
        (cellAttachingMap (C := C) i ≫ h.top).hom.Nullhomotopic := by
    rw [simpleObstructionCochain_basis]
    refine (ofMul_eq_zero (A := HomotopyGroup.Pi (d + 2) Y y₀)).trans
      ((sphereValue_eq_one_iff hY y₀).trans ?_)
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.comp (.refl (sphereUp (d + 2)))⟩⟩
    exact hy.comp (.refl (⟨ULift.down, continuous_uliftDown⟩ : C(_, _)))
  constructor
  · intro hc
    choose k hk using fun j ↦ K.exists_cubeDisk_extension h j
      ((hnull (⟨j, ((1 : G) : G ⧸ K.isotropy (d + 3) j)⟩ : K.OrdCell (d + 3))).1 (by rw [hc]; rfl))
    exact K.exists_extend_of_cubeDisk_extension hfree h k hk
  · rintro ⟨h', hext⟩
    refine K.simpleCochain_ext fun i ↦ ((hnull i).2 ?_).trans rfl
    refine (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).2
      ⟨cellDiskHom (C := C) i ≫ h'.top, ?_⟩
    ext x
    have h0 : (cellAttachingMap (C := C) i x).1 ∈ K.skeletonLT (d + 3) := by
      rw [← K.coe_skeletonLT_toRelCWComplex (d + 3)]
      exact (cellAttachingMap (C := C) i x).2
    have h1 : (⟨(cellDiskHom (C := C) i (TopCat.diskBoundaryInclusion (d + 3) x)).1, by
        rw [← K.coe_skeletonLT_toRelCWComplex (d + 4)]
        exact (cellDiskHom (C := C) i _).2⟩ : K.skeletonLT (d + 4)) =
        ⟨(cellAttachingMap (C := C) i x).1, K.skeletonLT_subset_succ (d + 3) h0⟩ :=
      Subtype.ext (by
        exact (coe_cellDiskHom_apply (C := C) i _).trans
          (coe_cellAttachingMap_apply (C := C) i x).symm)
    exact (congrArg h'.toFun h1).trans (hext ⟨_, h0⟩)

end RelGCWComplex

end TopComb
