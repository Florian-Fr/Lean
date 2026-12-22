module

public import TopComb.GCW.FundamentalClass

/-!
# The primary obstruction is the coboundary of the pulled-back fundamental class

T. tom Dieck, *Transformation Groups*, II(3.18). Evaluation identifies the
obstruction cochain with the singular coboundary on the consecutive skeletal
pair. Naturality then gives the coboundary on the pair relative to the base.
For the trivial group the comparison is injective. The formula also computes
the underlying ordinary class after forgetting any discrete group action.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb

namespace Fundamental

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [Topology.RelCWComplex C D]
  {R M : ModuleCat.{0} k} [Module.Projective k R] {T : TopCat.{0}}

/-- The cellular cochain obtained by evaluating on attaching boundaries becomes
the singular coboundary of the class restricted to the base. -/
theorem onSkeleton_connecting {n : ℕ} (e : homology R T n ⟶ M)
    (f : (skeletonPair C (n + 1)).snd ⟶ T) :
    onSkeleton C R M n ((skeletonPair C (n + 1)).singularHomologyδ R (n + 1) n rfl ≫
        SSet.homologyMap (TopCat.toSSet.map f) R n ≫ e) =
      (skeletonBasePair C (n + 1)).singularCohomologyδ R k M n (n + 1) rfl
        (pull e (TopPair.Hom.snd (skeletonBasePairToSkeletonPair C (n + 1)) ≫ f)) := by
  let P := skeletonPair C (n + 1)
  have h : (evaluation C R M n).symm (P.singularHomologyδ R (n + 1) n rfl ≫
      SSet.homologyMap (TopCat.toSSet.map f) R n ≫ e) =
      P.singularCohomologyδ R k M n (n + 1) rfl (pull e f) := by
    apply (evaluation C R M n).injective
    erw [LinearEquiv.apply_symm_apply, evaluation_apply, pair_δ, eval_pull]
    rfl
  unfold onSkeleton
  rw [h, pull_comp]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyδ_naturality
    (R := R) (k := k) (M := M) (skeletonBasePairToSkeletonPair C (n + 1)) n (n + 1)) _

end Fundamental

namespace RelGCWComplex

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- A map on the base read as a morphism on the classical (−1)-skeleton. -/
def baseTop (f : C(D, Y)) :
    letI := K.toRelCWComplex
    skeletonObj C 0 ⟶ TopCat.of Y :=
  letI := K.toRelCWComplex
  TopCat.ofHom (f.comp ⟨Set.inclusion (by
    rw [K.coe_skeletonLT_toRelCWComplex 0, K.skeletonLT_zero]), continuous_inclusion _⟩)

omit [ContinuousSMul G Y] in
theorem baseTop_restriction {n : ℕ} (a : SkeletonGMap K (Y := Y) n) :
    letI := K.toRelCWComplex
    TopPair.Hom.snd (skeletonBasePairToSkeletonPair C (n + 1)) ≫ a.top =
      K.baseTop a.baseMap := by
  let := K.toRelCWComplex
  rw [skeletonBasePairToSkeletonPair_snd]
  rfl

/-- The singular class on `(Xₙ₊₁,A)` corresponding to the obstruction of a map
on `Xₙ`, after any change of the ordinary homology coefficients. -/
theorem obstructionClass_comparison {m : ℕ} {M : ModuleCat.{0} ℤ}
    (e : homology Z (TopCat.of Y) (m + 2) ⟶ M)
    (a : SkeletonGMap K (Y := Y) (m + 2)) :
    letI := K.toRelCWComplex
    K.cellularComparison (M := homologyRep G ℤ Y (m + 2)) e (m + 1)
        (K.obstructionClass ℤ a) =
      (skeletonBasePair C (m + 3)).singularCohomologyδ Z ℤ M (m + 2) (m + 3) rfl
        (pull (R := Z) (n := m + 2) e (K.baseTop a.baseMap)) := by
  let := K.toRelCWComplex
  unfold obstructionClass
  dsimp only
  erw [K.cellularComparison_apply]
  unfold singularOfCycle
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk, ← K.baseTop_restriction a]
  have he : K.forgetCochain (K.obstructionCochain ℤ a) =
      (skeletonPair C (m + 3)).singularHomologyδ Z (m + 3) (m + 2) rfl ≫
        SSet.homologyMap (TopCat.toSSet.map a.top) Z (m + 2) := rfl
  erw [he, Category.assoc]
  exact onSkeleton_connecting C (R := Z) (n := m + 2) e a.top

variable [Nonempty Y] {m : ℕ}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

/-- **II(3.18).** The primary obstruction with homotopy group coefficients
is the coboundary of the pullback of the inverse Hurewicz class. -/
theorem primaryObstruction_fundamental
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (y : Y) (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    letI := K.toRelCWComplex
    let h := fun i hi ↦ hY i hi y
    K.cellularComparison (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz h).hom (m + 1)
        (K.primaryObstruction hfree hY ℤ f hf) =
      (skeletonBasePair C (m + 3)).singularCohomologyδ Z ℤ (piModule m y) (m + 2) (m + 3) rfl
        (TopCat.singularCohomologyMap (K.baseTop f) (m + 2) (fundamentalClass h)) := by
  let := K.toRelCWComplex
  obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY f hf
  rw [K.primaryObstruction_eq hfree hY ℤ _ hf a rfl]
  exact K.obstructionClass_comparison (m := m)
    (inverseHurewicz (fun i hi ↦ hY i hi y)).hom a

end RelGCWComplex

end TopComb
