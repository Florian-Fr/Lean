module

public import TopComb.GCW.FundamentalPullback

/-!
# The sign in the fundamental class formula

The cellular difference used for II(3.14) is minus the pullback along
unsigned suspension. The class obtained directly from the cylinder by
the signed suspension of II(3.9) therefore has the opposite sign in even
degree. In this normalization the right hand side of II(3.19) is
`(-1)^n (b*ι − a*ι)`.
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

theorem singularComparison_sub (n : ℕ) (u v : K.cellularCohomology k M (n + 2)) :
    K.singularComparison e n (u - v) = K.singularComparison e n u - K.singularComparison e n v := by
  let := K.toRelCWComplex
  apply K.singularRestriction_injective (ModuleCat.of k k) N (n + 1)
  erw [map_sub, K.singularComparison_restrict, K.singularComparison_restrict,
    K.singularComparison_restrict]
  let L := K.cellularCochains k M
  obtain ⟨a, rfl⟩ := L.moduleCat_homologyπ_surjective _ u
  obtain ⟨b, rfl⟩ := L.moduleCat_homologyπ_surjective _ v
  erw [← map_sub, K.cellularComparison_apply, K.cellularComparison_apply,
    K.cellularComparison_apply]
  unfold singularOfCycle
  erw [map_sub, K.forgetCochain_sub, Preadditive.sub_comp, onSkeleton_sub]

/-- The comparison map from cellular to ordinary singular cohomology is additive. -/
def comparisonHom (n : ℕ) :
    letI := K.toRelCWComplex
    K.cellularCohomology k M (n + 2) →+
      (complexBasePair C).singularCohomology (ModuleCat.of k k) k N (n + 2) :=
  letI := K.toRelCWComplex
  AddMonoidHom.ofMapSub (K.singularComparison e n) (K.singularComparison_sub e n)

/-- Ordinary cellular and singular cohomology agree as abelian groups. -/
def comparisonEquiv [Subsingleton G] [IsIso e] (n : ℕ) :
    letI := K.toRelCWComplex
    K.cellularCohomology k M (n + 2) ≃+
      (complexBasePair C).singularCohomology (ModuleCat.of k k) k N (n + 2) :=
  letI := K.toRelCWComplex
  AddEquiv.ofBijective (K.comparisonHom e n) (K.singularComparison_bijective e n)

end Comparison

attribute [local instance 2000] ModuleCat.instLinear

namespace SkeletonGMap.BelowHomotopy

variable {K} {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {n : ℕ} {a b : SkeletonGMap K (Y := Y) n}

/-- Difference class normalized using signed cellular suspension. -/
def gammaSigned (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y n) n :=
  if n % 2 = 0 then -k.gammaExtended ha hb else k.gammaExtended ha hb

/-- The signed suspension of a cylinder obstruction is the cochain underlying
the signed difference class. -/
theorem difference_signed (k : a.BelowHomotopy b)
    (h : SkeletonGMap K.cylinder (Y := Y) n)
    (he : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap n) ≫ h.top)) :
    (K.signedCellularSuspensionIso ℤ n).hom ≫ K.cylinder.obstructionCochain ℤ h =
      if n % 2 = 0 then -k.difference ℤ else k.difference ℤ := by
  rw [k.difference_cylinder ℤ h he]
  unfold signedCellularSuspensionIso
  split
  · rw [neg_neg]
  · rw [Preadditive.neg_iso_hom, Preadditive.neg_comp]

/-- A cycle representing the signed difference is obtained by pulling the
cylinder obstruction back along the signed chain isomorphism. -/
theorem gammaSigned_cylinder (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (h : SkeletonGMap K.cylinder (Y := Y) n)
    (he : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap n) ≫ h.top)) :
    let L := K.cellularCochains ℤ (homologyRep G ℤ Y n)
    ∃ z : L.cycles n, L.homologyπ n z = k.gammaSigned ha hb ∧
      L.iCycles n z = (K.signedCellularSuspensionIso ℤ n).hom ≫ K.cylinder.obstructionCochain ℤ h := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y n)
  let z := L.moduleCatCyclesMk (n := n) (k.difference ℤ) (n + 1) (by simp)
    (k.difference_closed ha hb)
  have hz : L.iCycles n z = k.difference ℤ := L.iCycles_moduleCatCyclesMk _ _ _ _ _
  rw [k.difference_signed h he]
  unfold gammaSigned
  by_cases hi : n % 2 = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact ⟨-z, map_neg _ _, (map_neg _ _).trans (congrArg Neg.neg hz)⟩
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact ⟨z, rfl, hz⟩

end SkeletonGMap.BelowHomotopy

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {m : ℕ}

/-- **II(3.19)** in the sign convention of the signed suspension isomorphism. -/
theorem gammaSigned_fundamental {y : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))
    (F H : C(C, Y))
    (hF : ∀ (γ : G) (x : C), F ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • F x)
    (hH : ∀ (γ : G) (x : C), H ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • H x)
    (k : (K.wholeRestriction F hF (m + 2)).BelowHomotopy (K.wholeRestriction H hH _)) :
    letI := K.toRelCWComplex
    (complexBasePair C).singularCohomologyπ Z ℤ (piModule m y) (m + 2)
      (K.comparisonHom (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz hY).hom m
        (k.gammaSigned (K.wholeRestriction_extendable F hF _)
          (K.wholeRestriction_extendable H hH _))) =
      (-1 : ℤ) ^ (m + 2) •
        (TopCat.singularCohomologyMap (TopCat.ofHom H) (m + 2) (fundamentalClass hY) -
          TopCat.singularCohomologyMap (TopCat.ofHom F) (m + 2) (fundamentalClass hY)) := by
  let := K.toRelCWComplex
  have he := K.gammaWhole_fundamental hY F H hF hH k
  unfold SkeletonGMap.BelowHomotopy.gammaSigned
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split
  · erw [map_neg, map_neg, one_smul]
    exact (congrArg Neg.neg he).trans (neg_sub _ _)
  · erw [neg_one_zsmul, neg_sub]
    exact he

end TopComb.RelGCWComplex
