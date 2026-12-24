module

public import TopComb.SerreGeneralGroups.Gluing
public import TopComb.SerrePages.PageRepresentatives
public import TauCeti.AlgebraicTopology.SimplicialSet.Restrict

/-!
# The spectral sequence of a map of simplicial sets

Let `P = (E, Z)` be a pair of simplicial sets and `π : E → B` a map. The restrictions of the
relative cochains of `P` to the preimages of the skeleta of `B` form a tower
`TopComb.skeletalTower π`. The kernels of the restrictions are the subgroups `F^p` of cochains that
vanish on all simplices over the `(p - 1)`-skeleton. Since every simplex of dimension at most `p` of
`E` lies over the `p`-skeleton, the filtration is finite in every degree
(`TopComb.eq_zero_of_vanishesOn_stageSub`).

* `TopComb.skeletalTower_res_eq_zero_iff`: the description of `F^p`;
* `TopComb.relValues_mem_filteredCochains_iff`: the cochains `x ∈ F^p` with `d x ∈ F^{p + r}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {B : SSet.{0}} (π : P.right ⟶ B)

/-- The part of the pair over the `j`-skeleton of the base. -/
abbrev skeletalPair (j : ℤ) : SSetPair.{0} :=
  P.restrict ((B.skeleton (j + 1).toNat).preimage π)

theorem skeletalStage_mono {i j : ℤ} (h : i ≤ j) :
    (B.skeleton (i + 1).toNat).preimage π ≤ (B.skeleton (j + 1).toNat).preimage π :=
  fun m _ hσ ↦ B.skeleton.monotone (Int.toNat_le_toNat (by omega)) m hσ

/-- The inclusion of the part over the `i`-skeleton into the part over the `j`-skeleton. -/
abbrev skeletalPairMap {i j : ℤ} (h : i ≤ j) : skeletalPair π i ⟶ skeletalPair π j :=
  SSetPair.restrictMap (𝟙 P) (skeletalStage_mono π h)

theorem surjective_restrict {S : P.right.Subcomplex} (n : ℕ) :
    Function.Surjective ((SSetPair.cochainComplexMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (P.restrictι S)).f n) := by
  classical
  intro y
  let φ : P.right _⦋n⦌ → k := fun ρ ↦
    if h : ρ ∈ S.obj (op ⦋n⦌) then relValues (P.restrict S) n y ⟨ρ, h⟩ else 0
  have hφ : VanishesOn (pairSub P) φ := fun ρ hρ ↦ by
    by_cases h : ρ ∈ S.obj (op ⦋n⦌)
    · refine (dite_eq_left h).trans (vanishesOn_relValues y _ (mem_pairSub.2 ?_))
      exact (SSetPair.mem_range_restrict_hom_app_iff _ _ _).2 (mem_pairSub.1 hρ)
    · exact dite_eq_right h
  obtain ⟨x, hx⟩ := exists_relValues_eq hφ
  refine ⟨x, relValues_injective ?_⟩
  rw [relValues_map, hx, SSetPair.restrictι_right]
  exact funext fun ρ ↦ dite_eq_left ρ.2

variable (k) in
/-- **The tower of the restrictions of relative cochains** to the preimages of the skeleta of the
base. -/
def skeletalTower : RestrictionTower (relCochains k P) where
  obj j := relCochains k (skeletalPair π j)
  res j := SSetPair.cochainComplexMap (P.restrictι _)
  trans h := SSetPair.cochainComplexMap (skeletalPairMap π h)
  res_trans h := by
    rw [← SSetPair.cochainComplexMap_comp]
    exact congrArg _ ((SSetPair.restrictMap_comp_restrictι _ _).trans (Category.comp_id _))
  surjective j n := surjective_restrict n

variable {π}

/-- A relative cochain restricts to zero over the `j`-skeleton if and only if it vanishes on all
simplices over the `j`-skeleton. -/
theorem skeletalTower_res_eq_zero_iff (j : ℤ) {n : ℕ} (x : (relCochains k P).X n) :
    ((skeletalTower k π).res j).f n x = 0 ↔
      VanishesOn (stageSub π (j + 1).toNat) (relValues P n x) := by
  refine ((relValues_injective (k := k)).eq_iff (b := 0)).symm.trans ?_
  rw [map_zero]
  refine (Eq.congr_left (relValues_map (P.restrictι _) x)).trans ?_
  rw [SSetPair.restrictι_right]
  constructor
  · intro h ρ hρ
    rcases mem_stageSub.1 hρ with h' | h'
    · exact congrFun h ⟨ρ, h'⟩
    · exact vanishesOn_relValues x ρ h'
  · intro h
    exact funext fun ρ ↦ h ρ.1 (mem_stageSub.2 (Or.inl ρ.2))

theorem relValues_mem_filteredCochains_iff {r p n : ℕ} (x : (relCochains k P).X n) :
    relValues P n x ∈ filteredCochains k π r p n ↔
      x ∈ (skeletalTower k π).pageCochains r p n := by
  rw [mem_filteredCochains, RestrictionTower.mem_pageCochains_iff, skeletalTower_res_eq_zero_iff,
    skeletalTower_res_eq_zero_iff, relValues_d]
  have h₁ : ((p : ℤ) - 1 + 1).toNat = p := by omega
  have h₂ : ((p : ℤ) + r - 1 + 1).toNat = p + r := by omega
  rw [h₁, h₂]

/-- The filtration is finite: a cochain of degree `n` that vanishes over the `n`-skeleton is
zero. -/
theorem eq_zero_of_vanishesOn_stageSub {p n : ℕ} (h : n < p) {x : P.right _⦋n⦌ → k}
    (hx : VanishesOn (stageSub π p) x) : x = 0 :=
  funext fun ρ ↦ hx ρ (mem_stageSub.2 (Or.inl (B.mem_skeleton _ h)))

variable (k π) in
theorem isZero_skeletalTower_obj {j : ℤ} (hj : j < 0) :
    IsZero ((skeletalTower k π).obj j) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  refine relValues_injective ((funext fun ρ ↦ ?_).trans (map_zero _).symm)
  have h₀ : (j + 1).toNat = 0 := by omega
  have h₁ : ∀ m, m = 0 → ∀ τ : B _⦋n⦌, τ ∉ (B.skeleton m).obj (op ⦋n⦌) := by
    rintro _ rfl τ hτ
    rw [skeleton_zero] at hτ
    exact hτ.elim
  exact (h₁ _ h₀ _ ρ.2).elim

end TopComb
