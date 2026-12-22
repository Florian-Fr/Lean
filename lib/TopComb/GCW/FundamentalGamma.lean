module

public import TopComb.GCW.FundamentalDifference

/-!
# The difference formula in absolute cohomology

With the sign convention used in II(3.14), the absolute image of the class
of a homotopy difference is the first pullback minus the second. This follows
by extending the lower homotopy, applying the formula for relative chain
differences, and using homotopy invariance of singular cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.RelGCWComplex

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

section Comparison

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {M : Rep.{0} k G} {N : ModuleCat.{0} k} (e : ModuleCat.of k M ⟶ N)

/-- The ordinary cohomology class on the skeleton obtained by forgetting
equivariance and then mapping from relative to absolute cohomology. -/
def absoluteComparison (n : ℕ) :
    letI := K.toRelCWComplex
    K.cellularCohomology k M (n + 2) →
      (skeletonObj C (n + 3)).singularCohomology (ModuleCat.of k k) k N (n + 2) :=
  letI := K.toRelCWComplex
  fun v ↦ (skeletonBasePair C (n + 2)).singularCohomologyπ (ModuleCat.of k k) k N (n + 2)
    (K.cellularComparison e n v)

theorem absoluteComparison_zero (n : ℕ) : K.absoluteComparison e n 0 = 0 := by
  let := K.toRelCWComplex
  unfold absoluteComparison
  rw [K.cellularComparison_zero]
  exact map_zero _

theorem absoluteComparison_injective [Subsingleton G] [IsEmpty D] [IsIso e] (n : ℕ) :
    Function.Injective (K.absoluteComparison e n) := by
  let := K.toRelCWComplex
  let P := skeletonBasePair C (n + 2)
  have : IsEmpty P.snd := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x.1 ∈ D := (range_skeletonBasePair_snd C (n + 2)).subset ⟨x, rfl⟩
    exact isEmptyElim (⟨x.1, hx⟩ : D)
  have := P.isIso_singularCohomologyπ_of_isEmpty (ModuleCat.of k k) k N (n + 2)
  exact (ConcreteCategory.bijective_of_isIso
    (P.singularCohomologyπ (ModuleCat.of k k) k N (n + 2))).1.comp
      (K.cellularComparison_injective e n)

end Comparison

namespace SkeletonGMap

variable {K} {m : ℕ} {a b : SkeletonGMap K (Y := Y) (m + 2)}

/-- Evaluation on the chain difference of two maps agreeing below dimension n. -/
theorem difference_pull {M : ModuleCat.{0} ℤ} (e : homology Z (TopCat.of Y) (m + 2) ⟶ M)
    (h : a.EqOnBelow b) :
    letI := K.toRelCWComplex
    (skeletonBasePair C (m + 2)).singularCohomologyπ Z ℤ M (m + 2)
        (onSkeleton C Z M (m + 1)
          (K.forgetCochain (K.differenceCochain ℤ a b h) ≫ e)) =
      pull (R := Z) (n := m + 2) e a.top - pull (R := Z) (n := m + 2) e b.top := by
  let := K.toRelCWComplex
  exact onSkeleton_difference C (n := m + 1) e (map_comp_top_eq h)

/-- **II(3.19), coefficient form.** The underlying ordinary class of a
homotopy difference is the difference of pullbacks, in the order of II(3.14). -/
theorem BelowHomotopy.gammaExtended_pull {M : ModuleCat.{0} ℤ}
    (e : homology Z (TopCat.of Y) (m + 2) ⟶ M)
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    letI := K.toRelCWComplex
    K.absoluteComparison (M := homologyRep G ℤ Y (m + 2)) e m (k.gammaExtended ha hb) =
      pull (R := Z) (n := m + 2) e a.top - pull (R := Z) (n := m + 2) e b.top := by
  let := K.toRelCWComplex
  obtain ⟨a', he, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  have htop : TopCat.Homotopy a.top a'.top :=
    F.compContinuousMap ⟨Set.inclusion (by rw [K.coe_skeletonLT_toRelCWComplex (m + 3)]),
      continuous_inclusion _⟩
  unfold absoluteComparison BelowHomotopy.gammaExtended
  dsimp only
  erw [K.cellularComparison_apply]
  unfold singularOfCycle
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk, k.difference_eq ℤ he F hF,
    pull_eq_of_homotopy (R := Z) (n := m + 2) e htop]
  exact difference_pull e he

/-- **II(3.19).** Pull back the fundamental class associated to the inverse Hurewicz
isomorphism. The convention `δd = c(a) − c(b)` gives `a*ι − b*ι`. -/
theorem BelowHomotopy.gammaExtended_fundamental {y : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    letI := K.toRelCWComplex
    K.absoluteComparison (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz hY).hom m
        (k.gammaExtended ha hb) =
      TopCat.singularCohomologyMap a.top (m + 2) (fundamentalClass hY) -
        TopCat.singularCohomologyMap b.top (m + 2) (fundamentalClass hY) :=
  k.gammaExtended_pull (inverseHurewicz hY).hom ha hb

end SkeletonGMap

end TopComb.RelGCWComplex
