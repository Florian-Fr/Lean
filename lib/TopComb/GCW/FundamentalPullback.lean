module

public import TopComb.GCW.FundamentalBijection
public import TopComb.GCW.RealizationExact

/-!
# Pullback formulas on the whole complex

Restriction to the n-skeleton detects absolute classes in degree n even
for a nonempty base. Thus the formula for the homotopy difference holds for
maps defined on the entire complex. In the ordinary case the primary
obstruction formula gives an exact extension criterion in singular cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Set

namespace TopComb.RelGCWComplex

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {m : ℕ}

/-- Restriction from the entire complex detects absolute cohomology classes. -/
theorem absoluteRestriction_injective (N : ModuleCat.{0} ℤ) (n : ℕ) :
    letI := K.toRelCWComplex
    Function.Injective (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := N)
      (TopPair.Hom.fst (skeletonBasePairToComplex C (n + 1))) (n + 1)) := by
  let := K.toRelCWComplex
  let P := TopPair.ofInclusion (X := TopCat.of X)
    (RelCWComplex.skeletonLT C ((n + 2 : ℕ) : ℕ∞)).subset_complex
  have hZ : IsZero (P.singularCohomology Z ℤ N (n + 1)) := by
    have he : P = TopPair.ofInclusion (X := TopCat.of X) (K.skeletonLT_subset (n + 2)) := by
      unfold P
      congr 1
      exact K.coe_skeletonLT_toRelCWComplex (n + 2)
    rw [he]
    exact K.isZero_above_skeleton Z N n
  rw [skeletonBasePairToComplex_fst]
  exact (ModuleCat.mono_iff_injective _).1
    ((P.singularCohomology_exact_space Z ℤ N (n + 1)).mono_g (hZ.eq_of_src _ _))

/-- Restrict an equivariant map on the whole complex to any skeleton. -/
def wholeRestriction (F : C(C, Y))
    (hF : ∀ (γ : G) (x : C), F ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • F x) (n : ℕ) :
    SkeletonGMap K (Y := Y) n :=
  ⟨F.comp (ContinuousMap.inclusion (K.skeletonLT_subset (n + 1))),
    fun γ x ↦ hF γ ⟨x.1, K.skeletonLT_subset (n + 1) x.2⟩⟩

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] [ContinuousSMul G Y] in
theorem wholeRestriction_extendable (F : C(C, Y))
    (hF : ∀ (γ : G) (x : C), F ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • F x) (n : ℕ) :
    (K.wholeRestriction F hF n).Extendable :=
  ⟨K.wholeRestriction F hF (n + 1), fun _ ↦ rfl⟩

/-- Passage to absolute cohomology commutes with restriction to a skeleton. -/
theorem comparison_restrict_absolute {M : Rep.{0} ℤ G} {N : ModuleCat.{0} ℤ}
    (e : ModuleCat.of ℤ M ⟶ N) (v : K.cellularCohomology ℤ M (m + 2)) :
    letI := K.toRelCWComplex
    TopCat.singularCohomologyMap (TopPair.Hom.fst (skeletonBasePairToComplex C (m + 2))) (m + 2)
      ((complexBasePair C).singularCohomologyπ Z ℤ N (m + 2) (K.singularComparison e m v)) =
        K.absoluteComparison e m v := by
  let := K.toRelCWComplex
  erw [← ModuleCat.comp_apply, TopPair.singularCohomologyπ_naturality, ModuleCat.comp_apply,
    K.singularComparison_restrict e m v]
  rfl

/-- **II(3.19)** for two maps on the whole space, after passing to absolute
ordinary cohomology. Our cellular difference uses the sign of II(3.14). -/
theorem gammaWhole_fundamental {y : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))
    (F H : C(C, Y))
    (hF : ∀ (γ : G) (x : C), F ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • F x)
    (hH : ∀ (γ : G) (x : C), H ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • H x)
    (k : (K.wholeRestriction F hF (m + 2)).BelowHomotopy (K.wholeRestriction H hH _)) :
    letI := K.toRelCWComplex
    (complexBasePair C).singularCohomologyπ Z ℤ (piModule m y) (m + 2)
      (K.singularComparison (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz hY).hom m
        (k.gammaExtended (K.wholeRestriction_extendable F hF _)
          (K.wholeRestriction_extendable H hH _))) =
      TopCat.singularCohomologyMap (TopCat.ofHom F) (m + 2) (fundamentalClass hY) -
        TopCat.singularCohomologyMap (TopCat.ofHom H) (m + 2) (fundamentalClass hY) := by
  let := K.toRelCWComplex
  apply K.absoluteRestriction_injective (piModule m y) (m + 1)
  erw [K.comparison_restrict_absolute, k.gammaExtended_fundamental hY, map_sub]
  rw [skeletonBasePairToComplex_fst]
  congr 1
  · exact pull_comp (R := Z) (n := m + 2) (inverseHurewicz hY).hom (TopCat.ofHom F)
      (TopCat.ofHom (ContinuousMap.inclusion (RelCWComplex.skeletonLT C
        ((m + 3 : ℕ) : ℕ∞)).subset_complex))
  · exact pull_comp (R := Z) (n := m + 2) (inverseHurewicz hY).hom (TopCat.ofHom H)
      (TopCat.ofHom (ContinuousMap.inclusion (RelCWComplex.skeletonLT C
        ((m + 3 : ℕ) : ℕ∞)).subset_complex))

/-- A map on the base extends over the next skeleton precisely when the
connecting class of its pullback vanishes. -/
theorem extension_iff_δ_eq_zero [Subsingleton G]
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (y : Y) (f : C(D, Y)) :
    letI := K.toRelCWComplex
    let h := fun i hi ↦ hY i hi y
    (∃ b : SkeletonGMap K (Y := Y) (m + 3), b.baseMap = f) ↔
      (complexBasePair C).singularCohomologyδ Z ℤ (piModule m y) (m + 2) (m + 3) rfl
        (TopCat.singularCohomologyMap (K.baseTop f) (m + 2) (fundamentalClass h)) = 0 := by
  let := K.toRelCWComplex
  have : Nonempty Y := ⟨y⟩
  have hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥ := by
    intro x _ _
    ext g
    rw [Subsingleton.elim g 1]
    exact iff_of_true (Subgroup.one_mem _) (Subgroup.one_mem _)
  have hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x := by
    intro γ x
    rw [Subsingleton.elim γ 1, one_smul G (f x)]
    congr 1
    exact Subtype.ext (one_smul _ _)
  let e : ModuleCat.of ℤ (homologyRep G ℤ Y (m + 2)) ≅ piModule m y :=
    inverseHurewicz (fun i hi ↦ hY i hi y)
  dsimp only
  erw [← K.primaryObstruction_exact hY hfree f hf, ← K.primaryObstruction_eq_δ hY hfree y f hf,
    ← K.singularComparison_zero (M := homologyRep G ℤ Y (m + 2)) e.hom (m + 1)]
  exact (K.singularComparison_injective (M := homologyRep G ℤ Y (m + 2)) e.hom
    (m + 1)).eq_iff.symm

end TopComb.RelGCWComplex
