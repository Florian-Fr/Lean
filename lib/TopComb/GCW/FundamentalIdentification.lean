module

public import TopComb.GCW.FundamentalWhole
public import TopComb.GCW.FundamentalGamma

/-!
# Identifying the obstruction with a singular cohomology class

The comparison on the whole relative complex is characterized by restriction
to the skeleton in the degree of the class. For the trivial group it is
injective. The primary obstruction corresponds to the singular connecting
map applied to the pullback of the fundamental class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.RelGCWComplex

open Fundamental

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

section Comparison

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {M : Rep.{0} k G} {N : ModuleCat.{0} k} (e : ModuleCat.of k M ⟶ N)

/-- The comparison on the skeleton always extends to the entire complex. -/
theorem exists_comparison (n : ℕ) (v : K.cellularCohomology k M (n + 2)) :
    letI := K.toRelCWComplex
    ∃ u : (complexBasePair C).singularCohomology (ModuleCat.of k k) k N (n + 2),
      TopPair.singularCohomologyMap (skeletonBasePairToComplex C (n + 2)) (n + 2) u =
        K.cellularComparison e n v := by
  let := K.toRelCWComplex
  let L := K.cellularCochains k M
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 2) v
  rw [K.cellularComparison_apply]
  unfold singularOfCycle
  refine K.exists_on_whole (ModuleCat.of k k) N (n + 1) _ ?_
  have he : (K.cellularChains k).d (n + 3) (n + 2) ≫
      (L.iCycles (n + 2) z : (K.cellularChains k).X (n + 2) ⟶ M) = 0 :=
    L.moduleCat_d_iCycles_apply _ (n + 3) z
  erw [← Category.assoc, ← K.forgetCochain_d, he]
  exact zero_comp

/-- The singular cohomology class of a cellular class, including a change
of coefficients after forgetting the action. -/
def singularComparison (n : ℕ) :
    letI := K.toRelCWComplex
    K.cellularCohomology k M (n + 2) →
      (complexBasePair C).singularCohomology (ModuleCat.of k k) k N (n + 2) :=
  letI := K.toRelCWComplex
  fun v ↦ (K.exists_comparison e n v).choose

theorem singularComparison_restrict (n : ℕ) (v : K.cellularCohomology k M (n + 2)) :
    letI := K.toRelCWComplex
    TopPair.singularCohomologyMap (skeletonBasePairToComplex C (n + 2)) (n + 2)
      (K.singularComparison e n v) = K.cellularComparison e n v :=
  letI := K.toRelCWComplex
  (K.exists_comparison e n v).choose_spec

theorem singularComparison_injective [Subsingleton G] [IsIso e] (n : ℕ) :
    Function.Injective (K.singularComparison e n) := by
  let := K.toRelCWComplex
  intro x y h
  apply K.cellularComparison_injective e n
  rw [← K.singularComparison_restrict, ← K.singularComparison_restrict, h]

theorem singularComparison_zero (n : ℕ) : K.singularComparison e n 0 = 0 := by
  let := K.toRelCWComplex
  apply K.singularRestriction_injective (ModuleCat.of k k) N (n + 1)
  erw [K.singularComparison_restrict, K.cellularComparison_zero, map_zero]

end Comparison

attribute [local instance 2000] ModuleCat.instLinear

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [Nonempty Y] {m : ℕ} (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))

/-- **II(3.18)** in singular cohomology of the whole pair. For an ordinary CW
pair the comparison is injective. For any discrete group the formula holds
after forgetting equivariance. -/
theorem primaryObstruction_eq_δ
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (y : Y) (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    letI := K.toRelCWComplex
    let h := fun i hi ↦ hY i hi y
    K.singularComparison (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz h).hom (m + 1)
        (K.primaryObstruction hfree hY ℤ f hf) =
      (complexBasePair C).singularCohomologyδ Z ℤ (piModule m y) (m + 2) (m + 3) rfl
        (TopCat.singularCohomologyMap (K.baseTop f) (m + 2) (fundamentalClass h)) := by
  let := K.toRelCWComplex
  apply K.singularRestriction_injective Z (piModule m y) (m + 2)
  have hn := TopPair.singularCohomologyδ_naturality (R := Z) (k := ℤ) (M := piModule m y)
    (skeletonBasePairToComplex C (m + 3)) (m + 2) (m + 3)
  erw [skeletonBasePairToComplex_snd, TopCat.singularCohomologyMap_id, Category.id_comp] at hn
  erw [K.singularComparison_restrict, ← ModuleCat.comp_apply, hn]
  exact K.primaryObstruction_fundamental hY hfree y f hf

end TopComb.RelGCWComplex
