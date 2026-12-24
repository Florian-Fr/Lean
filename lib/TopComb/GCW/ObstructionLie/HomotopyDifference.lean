module

public import TopComb.EquivariantHopf.SimpleDifferences.DifferenceProperties
public import TopComb.EquivariantHopf.SimpleDifferences.PrismRealization
public import TopComb.GCW.ObstructionLie.HomotopyCochain

/-!
# Difference cochains with values in homotopy groups over the component group

T. tom Dieck, *Transformation Groups*, pp. 116–118 and II(3.14), for a topological group `G`, a
path-connected normal subgroup `N` with discrete quotient, and a path connected `n`-simple `G`-space
`Y`, `n = d + 2 ≥ 2`.

Two `G`-maps `a, b : Xₙ → Y` and a `G`-homotopy `k` between their restrictions to `Xₙ₋₁` are a map
on `∂I × Xₙ ∪ I × Xₙ₋₁` (`TopComb.HomotopyObstruction.prismMap`). The difference cochain is, up to
the sign, the composite of the suspension `Hₙ(Xₙ, Xₙ₋₁) → Hₙ₊₁((I, ∂I) × (Xₙ, Xₙ₋₁))` with the
homomorphism to `πₙ(Y)` defined by this map (`TopComb.HomotopyObstruction.difference`). Its value on
the class of a map of pairs `ς` from `(Dⁿ, Sⁿ⁻¹)` is the class of the map given by `a ∘ ς`, `k ∘ ς`
and `b ∘ ς` on the sphere `∂(I × Dⁿ)` (`TopComb.HomotopyObstruction.difference_disk`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti unitInterval
open scoped Topology.Homotopy

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap RelGCWComplex.PairDifference SimpleTarget

namespace HomotopyObstruction

/-! ### The map on the prism -/

section Prism

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

/-- The passage to the truncated complex preserves the skeleton `Xₙ₋₁`. -/
theorem mapsTo_truncationInv (n : ℕ) :
    MapsTo (TopPair.Hom.fst (K.truncationInv (le_refl n)) :
      TopCat.of (K.skeletonLT (n + 1)) ⟶ TopCat.of ((K.truncated n).skeletonLT (n + 1)))
      (K.lowerStage n) ((K.truncated n).lowerStage n) :=
  fun _ hx ↦ ⟨K.skeletonLT_subset_succ n hx, hx⟩

/-- The pair `(I, ∂I) × (Xₙ, Xₙ₋₁)` as a pair of skeleta of the cylinder over the truncated
complex. -/
def prismInclusion (n : ℕ) : RelativeSuspension.pair (K.lowerStage n) ⟶
    (K.truncated n).cylinder.filteredPair (n + 1) :=
  RelativeSuspension.pairMap (TopPair.Hom.fst (K.truncationInv (le_refl n)) :
      TopCat.of (K.skeletonLT (n + 1)) ⟶ TopCat.of ((K.truncated n).skeletonLT (n + 1)))
    (mapsTo_truncationInv K n) ≫ (K.truncated n).cylinderInclusion n

variable {K} {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ}
  {a b : SkeletonGMap K (Y := Y) n}

/-- The map on the cylinder over the truncated complex. -/
def prismExtension (k : a.BelowHomotopy b) :
    SkeletonGMap (K.truncated n).cylinder (Y := Y) n :=
  ((k.precomp (K.truncationMap n)).exists_cylinderMap (K.truncated_full n)).choose

/-- The map on the cylinder has the prescribed ends and sides. -/
theorem traces_prismExtension (k : a.BelowHomotopy b) :
    (k.precomp (K.truncationMap n)).Traces (prismExtension k) :=
  ((k.precomp (K.truncationMap n)).exists_cylinderMap (K.truncated_full n)).choose_spec

/-- The map on `∂I × Xₙ ∪ I × Xₙ₋₁` given by the two maps on the ends and the homotopy. -/
def prismMap (k : a.BelowHomotopy b) : C((RelativeSuspension.pair (K.lowerStage n)).snd, Y) :=
  (prismExtension k).toFun.comp (TopPair.Hom.snd (prismInclusion K n)).hom

/-- The map on the prism is `a` on the bottom end. -/
theorem prismMap_bot (k : a.BelowHomotopy b) (x : K.skeletonLT (n + 1)) (h) :
    prismMap k ⟨(0, x), h⟩ = a.toFun x :=
  (traces_prismExtension k).bot ⟨x.1, x.2, x.2⟩

/-- The map on the prism is `b` on the top end. -/
theorem prismMap_top (k : a.BelowHomotopy b) (x : K.skeletonLT (n + 1)) (h) :
    prismMap k ⟨(1, x), h⟩ = b.toFun x :=
  (traces_prismExtension k).top ⟨x.1, x.2, x.2⟩

/-- The map on the prism is the homotopy `k` on `I × Xₙ₋₁`. -/
theorem prismMap_side (k : a.BelowHomotopy b) (t : I) (x : K.skeletonLT (n + 1))
    (hx : x.1 ∈ K.skeletonLT n) (h) :
    prismMap k ⟨(t, x), h⟩ = k.homotopy (t, ⟨x.1, hx⟩) :=
  (traces_prismExtension k).side t ⟨x.1, x.2, hx⟩

/-- The map on the prism is equivariant. -/
theorem prismMap_smul (k : a.BelowHomotopy b) (g : G) (t : I) (x y : K.skeletonLT (n + 1))
    (hy : y.1 = g • x.1) (h) (h') : prismMap k ⟨(t, y), h'⟩ = g • prismMap k ⟨(t, x), h⟩ := by
  obtain rfl : y = ⟨g • x.1, K.smul_mem_skeletonLT g x.2⟩ := Subtype.ext hy
  rcases h with h | h | h
  · obtain rfl : t = 0 := h
    exact (prismMap_bot k _ _).trans ((a.map_smul g x).trans
      (congrArg (g • ·) (prismMap_bot k x _).symm))
  · obtain rfl : t = 1 := h
    exact (prismMap_top k _ _).trans ((b.map_smul g x).trans
      (congrArg (g • ·) (prismMap_top k x _).symm))
  · exact (prismMap_side k t _ (K.smul_mem_skeletonLT g h) _).trans ((k.map_smul g t ⟨x.1, h⟩).trans
      (congrArg (g • ·) (prismMap_side k t x h _).symm))

/-- The map on the prism of a homotopy pulled back along a cellular map. -/
theorem prismMap_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
    {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'} (k : a.BelowHomotopy b)
    (f : CellularGMap K' K) (t : I) (x : K'.skeletonLT (n + 1)) (h) (h') :
    prismMap (k.precomp f) ⟨(t, x), h⟩ = prismMap k ⟨(t, f.onSkeletonLT (n + 1) x), h'⟩ := by
  rcases h with h | h | h
  · obtain rfl : t = 0 := h
    exact (prismMap_bot _ x _).trans (prismMap_bot k _ _).symm
  · obtain rfl : t = 1 := h
    exact (prismMap_top _ x _).trans (prismMap_top k _ _).symm
  · exact (prismMap_side _ t x h _).trans
      (prismMap_side k t (f.onSkeletonLT (n + 1) x) (f.onSkeletonLT n ⟨x.1, h⟩).2 _).symm

/-- The map on the prism is determined by the ends and the homotopy. -/
theorem prismMap_unique (k : a.BelowHomotopy b) {f : SkeletonGMap K.cylinder (Y := Y) n}
    (hf : k.Traces f) :
    f.toFun.comp (TopPair.Hom.snd (K.cylinderInclusion n)).hom = prismMap k := by
  refine ContinuousMap.ext ?_
  rintro ⟨⟨t, x⟩, h | h | h⟩
  · obtain rfl : t = 0 := h
    exact (hf.bot x).trans (prismMap_bot k x _).symm
  · obtain rfl : t = 1 := h
    exact (hf.top x).trans (prismMap_top k x _).symm
  · exact (hf.side t ⟨x.1, h⟩).trans (prismMap_side k t x h _).symm

end Prism

/-! ### Desuspension of homomorphisms -/

section Desuspension

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

/-- The homomorphism on `Hₙ(Xₙ, Xₙ₋₁)`, `n = d + 2`, defined by a homomorphism on the homology of
`(I, ∂I) × (Xₙ, Xₙ₋₁)`: minus the composite with the suspension. -/
def desuspend (φ : ((RelativeSuspension.pair (K.lowerStage (d + 2))).singularHomology
      (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀)) :
    K.skeletalModule ℤ (d + 2) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀) :=
  -(φ ∘ₗ (TopPair.singularHomologyMap (K.lowerStageIso (d + 2)).inv (ModuleCat.of ℤ ℤ) (d + 2) ≫
    RelativeSuspension.suspension (K.lowerStage (d + 2)) (ModuleCat.of ℤ ℤ) (d + 2)).hom)

omit [ContinuousSMul G X] in
/-- A map of pairs `(Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`, `n = d + 2`, carries the rim into `Xₙ₋₁`. -/
theorem mapsTo_rim (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    MapsTo (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ TopCat.of (K.skeletonLT (d + 2 + 1)))
      (diskRim d) (K.lowerStage (d + 2)) := by
  rintro _ ⟨x, rfl⟩
  have h := congrArg Subtype.val (ConcreteCategory.congr_hom (TopPair.Hom.w ς) x)
  exact (congrArg (· ∈ K.skeletonLT (d + 2)) h).mp (TopPair.Hom.snd ς x).2

/-- The map `h ∘ (id × ς)` on `∂I × Dⁿ ∪ I × Sⁿ⁻¹`. -/
def alongDisk (h : C((RelativeSuspension.pair (K.lowerStage (d + 2))).snd, Y))
    (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    C((RelativeSuspension.pair (diskRim d)).snd, Y) :=
  h.comp (TopPair.Hom.snd (RelativeSuspension.pairMap (TopPair.Hom.fst ς :
    TopCat.disk.{0} (d + 2) ⟶ TopCat.of (K.skeletonLT (d + 2 + 1))) (mapsTo_rim ς))).hom

/-- The class in `πₙ(Y)` of a map on `∂I × Dⁿ ∪ I × Sⁿ⁻¹`, read on the sphere `Sⁿ`, `n = d + 2`. -/
def prismValue (u : C((RelativeSuspension.pair (diskRim d)).snd, Y)) :
    Additive (π_ (d + 2) Y y₀) :=
  .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (u.comp (prismSphereMap d))))

omit [ContinuousSMul G X] in
/-- The value of the desuspended homomorphism on the class of a map of pairs `ς` from `(Dⁿ, Sⁿ⁻¹)`.
-/
theorem desuspend_disk (h : C((RelativeSuspension.pair (K.lowerStage (d + 2))).snd, Y))
    (φ : ((RelativeSuspension.pair (K.lowerStage (d + 2))).singularHomology
      (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀))
    (hφ : ∀ ς, φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3) (diskClass (d + 3))) =
      rimValue hY y₀ h ς) (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    desuspend y₀ φ (K.classOfDisk ς) = prismValue hY y₀ (alongDisk h ς) := by
  have hc : ς ≫ (K.lowerStageIso (d + 2)).inv =
      (diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange.hom ≫ RelativeSuspension.subsetMap
        (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ TopCat.of (K.skeletonLT (d + 2 + 1)))
          (mapsTo_rim ς) := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, K.lowerStageIso_inv_fst, TopPair.Hom.fst_comp,
      TopPair.isoOfSubsetRange_hom_fst]
    rfl
  have h₁ := pairValue_suspension_disk d hY y₀ h φ hφ
    (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ TopCat.of (K.skeletonLT (d + 2 + 1)))
    (mapsTo_rim ς)
  have h₂ : TopPair.singularHomologyMap (K.lowerStageIso (d + 2)).inv (ModuleCat.of ℤ ℤ) (d + 2)
      (K.classOfDisk ς) = TopPair.singularHomologyMap
        ((diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange.hom ≫ RelativeSuspension.subsetMap
          (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ TopCat.of (K.skeletonLT (d + 2 + 1)))
            (mapsTo_rim ς)) (ModuleCat.of ℤ ℤ) (d + 2) (diskClass (d + 2)) := by
    refine Eq.trans ?_ (congrArg (fun ψ ↦ TopPair.singularHomologyMap ψ (ModuleCat.of ℤ ℤ) (d + 2)
      (diskClass (d + 2))) hc)
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
    rfl
  exact (congrArg (fun x ↦ -φ (RelativeSuspension.suspension _ (ModuleCat.of ℤ ℤ) (d + 2) x))
    h₂).trans ((congrArg Neg.neg h₁).trans (neg_neg _))

omit [ContinuousSMul G X] in
/-- The value of the desuspended homomorphism on a class from the sphere. -/
theorem desuspend_sphere (h : C((RelativeSuspension.pair (K.lowerStage (d + 2))).snd, Y))
    (φ : ((RelativeSuspension.pair (K.lowerStage (d + 2))).singularHomology
      (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀))
    (hφ : ∀ ς, φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3) (diskClass (d + 3))) =
      rimValue hY y₀ h ς) (α : TopCat.diskBoundary.{0} (d + 3) ⟶ (K.filteredPair (d + 2)).fst)
    (hα : α (pole d) ∈ K.lowerStage (d + 2)) :
    desuspend y₀ φ (ambientProjection (K.filteredPair (d + 2)) (d + 2)
        (SSet.homologyMap (TopCat.toSSet.map α) (ModuleCat.of ℤ ℤ) (d + 2) (sphereClass d))) =
      .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (h.comp
        ((RelativeSuspension.botBase (K.lowerStage (d + 2))).hom.comp
          (α.hom.comp (sphereToBoundary d)))))) -
      .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (h.comp
        ((RelativeSuspension.topBase (K.lowerStage (d + 2))).hom.comp
          (α.hom.comp (sphereToBoundary d)))))) := by
  let R := ModuleCat.of ℤ ℤ
  let s := SSet.homologyMap (TopCat.toSSet.map α) R (d + 2) (sphereClass d)
  have h₁ : TopPair.singularHomologyMap (K.lowerStageIso (d + 2)).inv R (d + 2)
      (ambientProjection (K.filteredPair (d + 2)) (d + 2) s) =
      (TopPair.ofSubset (K.lowerStage (d + 2))).singularHomologyπ R (d + 2) s := by
    refine (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
      (K.lowerStageIso (d + 2)).inv R (d + 2)) s).symm.trans ?_
    refine congrArg ((TopPair.ofSubset (K.lowerStage (d + 2))).singularHomologyπ R (d + 2)) ?_
    have he (W : TopCat.{0}) : SSet.homologyMap (TopCat.toSSet.map (𝟙 W)) R (d + 2) = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
    rw [K.lowerStageIso_inv_fst]
    exact ConcreteCategory.congr_hom (he _) s
  have h₂ := pairValue_suspension_sphere d hY y₀ h φ hφ α hα
  exact (congrArg (fun x ↦ -φ (RelativeSuspension.suspension _ R (d + 2) x)) h₁).trans
    ((congrArg Neg.neg h₂).trans (neg_sub _ _))

end Desuspension

/-! ### The difference cochain -/

section Difference

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  [MulAction G Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)
  {a b : SkeletonGMap K (Y := Y) (d + 2)}

/-- The homomorphism `Hₙ₊₁((I, ∂I) × (Xₙ, Xₙ₋₁)) → πₙ(Y)` of the map on the prism. -/
def prismHom (k : a.BelowHomotopy b) :
    ((RelativeSuspension.pair (K.lowerStage (d + 2))).singularHomology
      (ModuleCat.of ℤ ℤ) (d + 3) : ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀) :=
  pairHom (K.truncated (d + 2)).cylinder hY y₀ (prismExtension k).toFun ∘ₗ
    (TopPair.singularHomologyMap (prismInclusion K (d + 2)) (ModuleCat.of ℤ ℤ) (d + 3)).hom

/-- The homomorphism of the prism map on the class of a map of pairs from `(Dⁿ⁺¹, Sⁿ)`. -/
theorem prismHom_disk (k : a.BelowHomotopy b)
    (ς : diskBoundaryPair.{0} (d + 3) ⟶ RelativeSuspension.pair (K.lowerStage (d + 2))) :
    prismHom hY y₀ k
      (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3) (diskClass (d + 3))) =
      rimValue hY y₀ (prismMap k) ς := by
  refine Eq.trans ?_ (pairHom_classOfDisk (K.truncated (d + 2)).cylinder hY y₀
    (prismExtension k).toFun (ς ≫ prismInclusion K (d + 2)))
  refine congrArg (pairHom (K.truncated (d + 2)).cylinder hY y₀ (prismExtension k).toFun) ?_
  unfold classOfDisk
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  rfl

/-- The homomorphism underlying the difference cochain. -/
def differenceHom (k : a.BelowHomotopy b) :
    K.skeletalModule ℤ (d + 2) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀) :=
  desuspend y₀ (prismHom hY y₀ k)

/-- The value on the class of a map of pairs `ς : (Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`, `n = d + 2`, is the
class of the map given by `a ∘ ς`, `k ∘ ς` and `b ∘ ς` on the sphere `∂(I × Dⁿ)`. -/
theorem differenceHom_disk (k : a.BelowHomotopy b)
    (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    differenceHom hY y₀ k (K.classOfDisk ς) = prismValue hY y₀ (alongDisk (prismMap k) ς) :=
  desuspend_disk hY y₀ (prismMap k) (prismHom hY y₀ k) (prismHom_disk hY y₀ k) ς

/-- The value on spherical classes, for a map `α : Sⁿ → Xₙ` with a point in `Xₙ₋₁`. -/
theorem differenceHom_sphere_of_mem (k : a.BelowHomotopy b)
    (α : TopCat.diskBoundary.{0} (d + 3) ⟶ (K.filteredPair (d + 2)).fst)
    (hα : α (pole d) ∈ K.lowerStage (d + 2)) :
    differenceHom hY y₀ k (ambientProjection (K.filteredPair (d + 2)) (d + 2)
        (SSet.homologyMap (TopCat.toSSet.map α) (ModuleCat.of ℤ ℤ) (d + 2) (sphereClass d))) =
      .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (a.toFun.comp
        (α.hom.comp (sphereToBoundary d))))) -
      .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (b.toFun.comp
        (α.hom.comp (sphereToBoundary d))))) := by
  refine (desuspend_sphere hY y₀ (prismMap k) (prismHom hY y₀ k) (prismHom_disk hY y₀ k) α
    hα).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact congrArg (fun g ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk g)))
      (ContinuousMap.ext fun x ↦ prismMap_bot k _ _)
  · exact congrArg (fun g ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk g)))
      (ContinuousMap.ext fun x ↦ prismMap_top k _ _)

/-- **The difference cochain on spherical classes.** The value on the image of the class of a map
`α : Sⁿ → Xₙ`, `n = d + 2`, is `[a ∘ α] - [b ∘ α]`. -/
theorem differenceHom_sphere (k : a.BelowHomotopy b)
    (α : TopCat.diskBoundary.{0} (d + 3) ⟶ (K.filteredPair (d + 2)).fst) :
    differenceHom hY y₀ k (ambientProjection (K.filteredPair (d + 2)) (d + 2)
        (SSet.homologyMap (TopCat.toSSet.map α) (ModuleCat.of ℤ ℤ) (d + 2) (sphereClass d))) =
      .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (a.toFun.comp
        (α.hom.comp (sphereToBoundary d))))) -
      .ofMul (SimpleTarget.sphereValue hY y₀ (.mk (b.toFun.comp
        (α.hom.comp (sphereToBoundary d))))) := by
  let R := ModuleCat.of ℤ ℤ
  obtain ⟨c, ⟨γ⟩⟩ := K.exists_joined_filteredPair (d + 1) (α (pole d))
  -- Up to homotopy the map sends the pole to a point of the lower skeleton.
  let p : Ω^ (Fin (d + 2)) (K.filteredPair (d + 2)).fst (α (pole d)) :=
    GenLoop.map α.hom rfl (fundamentalLoop d)
  let q := GenLoop.transport γ p
  let α' := GenLoop.diskBoundaryMap q
  have h1 : α'.hom.Homotopic α.hom := by
    have h2 : GenLoop.diskBoundaryMap p = α := by
      rw [GenLoop.diskBoundaryMap_map α rfl, diskBoundaryMap_fundamentalLoop, Category.id_comp]
    have h3 := (GenLoop.collarHomotopyAlong γ p).homotopic_toSphere.symm.comp
      (.refl (⟨ULift.down, continuous_uliftDown⟩ : C(TopCat.diskBoundary.{0} (d + 3), _)))
    have h5 {y} (r : Ω^ (Fin (d + 2)) (K.filteredPair (d + 2)).fst y) :
        (GenLoop.diskBoundaryMap r).hom =
          (GenLoop.toSphere r).comp ⟨ULift.down, continuous_uliftDown⟩ :=
      ContinuousMap.ext fun x ↦ GenLoop.diskBoundaryMap_apply r x
    rw [← h2, h5, h5]
    exact h3
  have h4 : α' (pole d) ∈ K.lowerStage (d + 2) := by
    have h5 : α' (pole d) = (K.filteredPair (d + 2)).map c :=
      (GenLoop.diskBoundaryMap_apply q _).trans (GenLoop.toSphere_sphereNorthPole q)
    rw [h5]
    exact c.2
  have h6 := differenceHom_sphere_of_mem hY y₀ k α' h4
  obtain ⟨H⟩ := h1
  have h7 : SSet.homologyMap (TopCat.toSSet.map α') R (d + 2) =
      SSet.homologyMap (TopCat.toSSet.map α) R (d + 2) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := α') (g := α) H R (d + 2)
  rw [h7] at h6
  have h8 (g : C(K.skeletonLT (d + 2 + 1), Y)) :
      (.mk (g.comp (α'.hom.comp (sphereToBoundary d))) : ContinuousMap.FreeHomotopySet _ _) =
        .mk (g.comp (α.hom.comp (sphereToBoundary d))) :=
    ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.2
      ((ContinuousMap.Homotopic.refl g).comp (ContinuousMap.Homotopic.comp ⟨H⟩ (.refl _)))
  refine h6.trans (congrArg₂ (· - ·) ?_ ?_)
  · exact congrArg (fun x ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ x)) (h8 a.toFun)
  · exact congrArg (fun x ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ x)) (h8 b.toFun)

variable (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]
  [ContinuousSMul G Y]

/-- **The difference cochain** `d(a, k, b) : Hₙ(Xₙ, Xₙ₋₁) → πₙ(Y)`, `n = d + 2`, over the component
group. -/
def difference (k : a.BelowHomotopy b) :
    (K.componentChains ℤ N).X (d + 2) ⟶ homotopyCoefficients N hY y₀ :=
  Rep.ofHom {
    toLinearMap := differenceHom hY y₀ k
    isIntertwining' := intertwining_of_disks N hY y₀ _ fun g ς ↦ by
      refine (differenceHom_disk hY y₀ k _).trans (Eq.trans ?_ (congrArg
        ((homotopyRep G hY y₀).ρ g) (differenceHom_disk hY y₀ k ς)).symm)
      refine Eq.trans ?_ (homotopyRep_ρ_sphereValue G hY y₀ g
        (.mk ((alongDisk (prismMap k) ς).comp (prismSphereMap d)))).symm
      refine congrArg (fun u ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk u)))
        (ContinuousMap.ext fun x ↦ ?_)
      refine prismMap_smul k g _ _ _ ?_ _ _
      exact congrArg Subtype.val (ConcreteCategory.congr_hom (K.shiftPair_fst (d + 2) g) _) }

/-- **The difference cochain on maps of pairs.** -/
theorem difference_disk (k : a.BelowHomotopy b)
    (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    (difference hY y₀ N k).hom.toLinearMap (K.classOfDisk ς) =
      prismValue hY y₀ (alongDisk (prismMap k) ς) :=
  differenceHom_disk hY y₀ k ς

/-- **II(3.14).** The coboundary of the difference cochain is the difference of the obstruction
cochains, `δ d(a, k, b) = c(a) - c(b)`. -/
theorem d_difference (k : a.BelowHomotopy b) :
    (K.componentChains ℤ N).d (d + 3) (d + 2) ≫ difference hY y₀ N k =
      cochain N hY y₀ a - cochain N hY y₀ b := by
  rw [componentChains_d_eq]
  refine cochain_ext_disks N fun ς ↦ ?_
  refine (congrArg (differenceHom hY y₀ k) (K.skeletalBoundary_classOfDisk (d + 1) ς)).trans ?_
  refine (differenceHom_sphere hY y₀ k (TopPair.Hom.snd ς)).trans ?_
  exact (congrArg₂ (· - ·) (cochain_classOfDisk N hY y₀ a ς) (cochain_classOfDisk N hY y₀ b ς)).symm

/-- The difference cochain is the negative of the desuspended obstruction cochain of a map on the
cylinder with the prescribed ends and sides. -/
theorem difference_cylinder (k : a.BelowHomotopy b)
    (f : SkeletonGMap K.cylinder (Y := Y) (d + 2)) (hf : k.Traces f) :
    difference hY y₀ N k =
      -((K.componentSuspensionIso ℤ N (d + 2)).hom ≫ cochain N hY y₀ f) := by
  refine cochain_ext_disks N fun ς ↦ (difference_disk hY y₀ N k ς).trans ?_
  let φ := pairHom K.cylinder hY y₀ f.toFun ∘ₗ
    (TopPair.singularHomologyMap (K.cylinderInclusion (d + 2)) (ModuleCat.of ℤ ℤ) (d + 3)).hom
  have hφ (ς : diskBoundaryPair.{0} (d + 3) ⟶ RelativeSuspension.pair (K.lowerStage (d + 2))) :
      φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3) (diskClass (d + 3))) =
        rimValue hY y₀ (prismMap k) ς := by
    rw [← prismMap_unique k hf]
    refine Eq.trans ?_ (pairHom_classOfDisk K.cylinder hY y₀ f.toFun
      (ς ≫ K.cylinderInclusion (d + 2)))
    refine congrArg (pairHom K.cylinder hY y₀ f.toFun) ?_
    unfold classOfDisk
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
    rfl
  exact (desuspend_disk hY y₀ (prismMap k) φ hφ ς).symm

end Difference

end HomotopyObstruction

end TopComb
