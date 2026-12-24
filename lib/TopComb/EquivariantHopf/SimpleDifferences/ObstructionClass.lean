module

public import TopComb.EquivariantHopf.SimpleDifferences.DifferenceRealization
public import TopComb.GCW.RealizationSequence

/-!
# The obstruction sequence for `n`-simple targets

T. tom Dieck, *Transformation Groups*, II(3.10), for a discrete group `G`, `n = d + 2 ≥ 2` and a
path connected `n`-simple `G`-space `Y`. The class of the obstruction cochain in
`H^{n+1}_G(X, A; πₙ(Y))` depends only on the homotopy class of the restriction to `Xₙ₋₁`
(`TopComb.RelGCWComplex.simpleObstructionClass_eq_of_belowHomotopy`). Hence it is defined on the
image of `[Xₙ, Y]_G` in `[Xₙ₋₁, Y]_G` (`TopComb.RelGCWComplex.simpleObstructionOnRange`). For free
cells of dimension `n` and `n + 1` the sequence
`[Xₙ₊₁, Y]_G → Im([Xₙ, Y]_G → [Xₙ₋₁, Y]_G) → H^{n+1}_G(X, A; πₙ(Y))` is exact
(`TopComb.RelGCWComplex.simpleObstructionOnRange_exact`). The obstruction class is natural in the
complex and in `Y` (`simpleObstructionClass_precomp`, `simpleObstructionClass_postcomp`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti unitInterval
open scoped Topology.Homotopy

namespace TopComb.RelGCWComplex

open SimpleTarget SkeletonGMap.BelowHomotopy

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [PathConnectedSpace Y] [ContinuousConstSMul G Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

/-- The class of the obstruction cochain in the equivariant cohomology with coefficients in the
`G`-module `πₙ(Y)`. -/
def simpleObstructionClass (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.cellularCohomology ℤ (homotopyRep G hY y₀) (d + 3) :=
  let L := K.cellularCochains ℤ (homotopyRep G hY y₀)
  L.homologyπ (d + 3) (L.moduleCatCyclesMk (n := d + 3) (K.simpleObstructionCochain hY y₀ a)
    (d + 4) (by simp) (K.simpleObstructionCochain_mem_cycles hY y₀ a))

theorem simpleObstructionClass_eq_iff (a b : SkeletonGMap K (Y := Y) (d + 2)) :
    K.simpleObstructionClass hY y₀ a = K.simpleObstructionClass hY y₀ b ↔
      ∃ c : (K.cellularChains ℤ).X (d + 2) ⟶ homotopyRep G hY y₀,
        (K.cellularChains ℤ).d (d + 3) (d + 2) ≫ c =
          K.simpleObstructionCochain hY y₀ a - K.simpleObstructionCochain hY y₀ b := by
  unfold simpleObstructionClass
  dsimp only
  erw [HomologicalComplex.moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ (d + 2)),
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

theorem simpleObstructionClass_eq_zero_iff (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.simpleObstructionClass hY y₀ a = 0 ↔
      ∃ c : (K.cellularChains ℤ).X (d + 2) ⟶ homotopyRep G hY y₀,
        (K.cellularChains ℤ).d (d + 3) (d + 2) ≫ c = K.simpleObstructionCochain hY y₀ a := by
  let L := K.cellularCochains ℤ (homotopyRep G hY y₀)
  unfold simpleObstructionClass
  dsimp only
  erw [← map_zero (L.homologyπ (d + 3)).hom, L.moduleCat_homologyπ_eq_iff
    (CochainComplex.prev_nat_succ (d + 2)), L.iCycles_moduleCatCyclesMk, map_zero, sub_zero]
  rfl

/-- The obstruction class depends only on the homotopy class of the restriction to `Xₙ₋₁`. -/
theorem simpleObstructionClass_eq_of_belowHomotopy {a b : SkeletonGMap K (Y := Y) (d + 2)}
    (k : a.BelowHomotopy b) :
    K.simpleObstructionClass hY y₀ a = K.simpleObstructionClass hY y₀ b :=
  (K.simpleObstructionClass_eq_iff hY y₀ a b).2
    ⟨k.simpleDifference hY y₀, k.coboundary_simpleDifference hY y₀⟩

/-- Naturality in the complex. -/
theorem simpleObstructionClass_precomp {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) (d + 2)) (f : CellularGMap K' K) :
    cellularCohomologyMap ℤ f (homotopyRep G hY y₀) (d + 3) (K.simpleObstructionClass hY y₀ a) =
      K'.simpleObstructionClass hY y₀ (a.precomp f) := by
  unfold cellularCohomologyMap simpleObstructionClass
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (K.simpleObstructionCochain_precomp hY y₀ a f).symm

section Coefficients

variable (R : Type) [CommRing R] {M N : Rep.{0} R G} (φ : M ⟶ N) (m : ℕ)

/-- The map in equivariant cohomology induced by a homomorphism of coefficient modules. -/
def cohomologyCoefficientMap : K.cellularCohomology R M m ⟶ K.cellularCohomology R N m :=
  HomologicalComplex.homologyMap ((K.cellularChains R).linearYonedaObjMap R φ) m

/-- The effect of a coefficient homomorphism on the class of a cocycle. -/
theorem cohomologyCoefficientMap_mk
    (z : (K.cellularChains R).X m ⟶ M) (w : (K.cellularChains R).X m ⟶ N)
    (hz : (K.cellularCochains R M).d m (m + 1) z = 0)
    (hw : (K.cellularCochains R N).d m (m + 1) w = 0) (h : z ≫ φ = w) :
    K.cohomologyCoefficientMap R φ m ((K.cellularCochains R M).homologyπ m
      ((K.cellularCochains R M).moduleCatCyclesMk (n := m) z (m + 1) (by simp) hz)) =
    (K.cellularCochains R N).homologyπ m
      ((K.cellularCochains R N).moduleCatCyclesMk (n := m) w (m + 1) (by simp) hw) := by
  unfold cohomologyCoefficientMap
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  erw [ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact h

end Coefficients

section Postcomp

variable {Y' : Type} [TopologicalSpace Y'] [MulAction G Y'] [PathConnectedSpace Y']
  [ContinuousConstSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y')
  (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y)

omit [TopologicalSpace G] [DiscreteTopology G] [PathConnectedSpace Y] [PathConnectedSpace Y'] in
include hk in
theorem mapRight_translation (g : G)
    (z : ContinuousMap.FreeHomotopySet
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1) Y) :
    ContinuousMap.FreeHomotopySet.mapRight k (.mapRight (translation g) z) =
      .mapRight (translation g) (.mapRight k z) := by
  induction z using Quotient.inductionOn with
  | _ z => exact congrArg ContinuousMap.FreeHomotopySet.mk (ContinuousMap.ext fun t ↦ hk g (z t))

omit [TopologicalSpace G] [DiscreteTopology G] in
include hk in
theorem valueMap_translation (g : G) (x : Additive (HomotopyGroup.Pi (d + 2) Y y₀)) :
    valueMap y₀ hY' y₁ k (valueMap y₀ hY y₀ (translation g) x) =
      valueMap y₁ hY' y₁ (translation g) (valueMap y₀ hY' y₁ k x) := by
  obtain ⟨z, rfl⟩ : ∃ z, .ofMul (sphereValue hY y₀ z) = x :=
    ⟨_, (sphereValue hY y₀).apply_symm_apply x.toMul⟩
  rw [valueMap_sphereValue, valueMap_sphereValue, valueMap_sphereValue, valueMap_sphereValue,
    mapRight_translation k hk]

/-- The homomorphism `πₙ(Y) → πₙ(Y')` of `G`-modules induced by a `G`-map. -/
def homotopyRepMap : homotopyRep G hY y₀ ⟶ homotopyRep G hY' y₁ :=
  Rep.ofHom {
    toLinearMap := (valueMap y₀ hY' y₁ k).toIntLinearMap
    isIntertwining' := fun g ↦ by
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      exact valueMap_translation hY y₀ hY' y₁ k hk g x }

/-- Naturality in the target. -/
theorem simpleObstructionClass_postcomp (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.cohomologyCoefficientMap ℤ (homotopyRepMap hY y₀ hY' y₁ k hk) (d + 3)
        (K.simpleObstructionClass hY y₀ a) =
      K.simpleObstructionClass hY' y₁ (SkeletonGMap.postcomp K a k hk) := by
  refine K.cohomologyCoefficientMap_mk ℤ _ _ _ _ _ _ ?_
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun x ↦ ?_))
  exact (K.simpleObstructionCochain_comp hY y₀ hY' y₁ a k hk x).symm

end Postcomp

/-! ### The obstruction on the image of restriction -/

/-- The obstruction on the set of `G`-maps on `Xₙ`, up to homotopy of the restriction to
`Xₙ₋₁`. -/
def simpleObstructionOnImage :
    K.RestrictionImage Y (d + 2) → K.cellularCohomology ℤ (homotopyRep G hY y₀) (d + 3) :=
  Quotient.lift (K.simpleObstructionClass hY y₀)
    (fun _ _ ⟨k⟩ ↦ K.simpleObstructionClass_eq_of_belowHomotopy hY y₀ k)

section Exactness

variable [ContinuousSMul G Y]

/-- **tom Dieck II(3.10)**, the obstruction on the image of `[Xₙ, Y]_G → [Xₙ₋₁, Y]_G`. -/
def simpleObstructionOnRange :
    range (K.skeletalRestriction Y (d + 1)) →
      K.cellularCohomology ℤ (homotopyRep G hY y₀) (d + 3) :=
  fun q ↦ K.simpleObstructionOnImage hY y₀ ((K.restrictionRangeEquiv Y (d + 1)).symm q)

omit [ContinuousSMul G Y] in
/-- The value on the class of the restriction of `a` is the obstruction class of `a`. -/
theorem simpleObstructionOnRange_restriction (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.simpleObstructionOnRange hY y₀
      ⟨Quotient.mk _ (SkeletonGMap.restrictSucc (n := d + 1) a), Quotient.mk _ a, rfl⟩ =
        K.simpleObstructionClass hY y₀ a := by
  change K.simpleObstructionOnImage hY y₀ ((K.restrictionRangeEquiv Y (d + 1)).symm
    ((K.restrictionRangeEquiv Y (d + 1)) (Quotient.mk (K.belowSetoid Y (d + 2)) a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The obstruction class of `a` vanishes if and only if the restriction of `a` to `Xₙ₋₁` extends to
`Xₙ₊₁`. -/
theorem simpleObstructionClass_eq_zero_iff_exists_extension
    (hn : ∀ j, K.isotropy (d + 2) j = ⊥) (hs : ∀ j, K.isotropy (d + 3) j = ⊥)
    (a : SkeletonGMap K (Y := Y) (d + 2)) : K.simpleObstructionClass hY y₀ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (d + 3), a.EqOnBelow b.restrictSucc :=
  (K.simpleObstructionClass_eq_zero_iff hY y₀ a).trans
    (exists_primitive_iff_exists_extension hY y₀ hn hs a)

/-- **tom Dieck II(3.10), exactness.** An element of the image of `[Xₙ, Y]_G → [Xₙ₋₁, Y]_G` has
obstruction zero if and only if it is the restriction of an element of `[Xₙ₊₁, Y]_G`. Only the
cells of dimension `n` and `n + 1` have to be free. -/
theorem simpleObstructionOnRange_exact
    (hn : ∀ j, K.isotropy (d + 2) j = ⊥) (hs : ∀ j, K.isotropy (d + 3) j = ⊥)
    (q : range (K.skeletalRestriction Y (d + 1))) :
    K.simpleObstructionOnRange hY y₀ q = 0 ↔ q ∈ range (K.restrictionToRange Y (d + 1)) := by
  obtain ⟨p, rfl⟩ := (K.restrictionRangeEquiv Y (d + 1)).surjective q
  induction p using Quotient.inductionOn with
  | _ a =>
    refine (Eq.congr_left (K.simpleObstructionOnRange_restriction hY y₀ a)).trans
      ((K.simpleObstructionClass_eq_zero_iff_exists_extension hY y₀ hn hs a).trans ?_)
    constructor
    · rintro ⟨b, e⟩
      refine ⟨Quotient.mk _ b, (K.restrictionRangeEquiv Y (d + 1)).symm.injective ?_⟩
      refine Eq.trans ((K.restrictionRangeEquiv Y (d + 1)).symm_apply_apply
        (Quotient.mk (K.belowSetoid Y (d + 2)) b.restrictSucc)) ?_
      rw [Equiv.symm_apply_apply]
      exact Eq.symm (Quotient.sound (show Nonempty (a.BelowHomotopy b.restrictSucc)
        from ⟨.constant e⟩))
    · rintro ⟨y, hy⟩
      induction y using Quotient.inductionOn with
      | _ b =>
        have h₁ : Quotient.mk (K.belowSetoid Y (d + 2)) b.restrictSucc =
            Quotient.mk (K.belowSetoid Y (d + 2)) a :=
          (K.restrictionRangeEquiv Y (d + 1)).injective hy
        obtain ⟨k⟩ : Nonempty (b.restrictSucc.BelowHomotopy a) := Quotient.exact h₁
        refine (K.simpleObstructionClass_eq_zero_iff_exists_extension hY y₀ hn hs a).1 ?_
        rw [← K.simpleObstructionClass_eq_of_belowHomotopy hY y₀ k]
        exact (K.simpleObstructionClass_eq_zero_iff_exists_extension hY y₀ hn hs _).2
          ⟨b, fun _ _ ↦ rfl⟩

end Exactness

end TopComb.RelGCWComplex
