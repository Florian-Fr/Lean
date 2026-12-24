module

public import TopComb.EquivariantHomotopy.LocalizationLie.BorelFamilies
public import TopComb.LocalizationFamilies.CoefficientFamily

/-!
# The family of a module theory in Borel cohomology of topological groups

Let `G` be a topological group, `S` a set of homogeneous classes of `H*(BG; k)` and `M` a
`k`-module. If `k` is a direct summand of `M`, then the family of the subgroups `H` such that some
`s ∈ S` annihilates `H*_G(G/H; M)` is the family `𝔉(S)` of the subgroups `H` such that some `s ∈ S`
vanishes in `H*_G(G/H; k)` (`TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_retract`). This
holds for every nonzero vector space `M` over a field
(`TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_field`). See T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, III.(3.2) and III.(3.15), Exercise 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace TopComb.JoinBorel

open ClassLocalization (BaseClass)

variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [CommRing k]

/-- **The two families agree if `k` is a direct summand of `M`.** -/
theorem annihilatorFamily_eq_zeroFamily_of_retract {M : ModuleCat.{0} k}
    (g : ModuleCat.of k k ⟶ M) (r : M ⟶ ModuleCat.of k k) (hgr : g ≫ r = 𝟙 _)
    (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) :
    annihilatorFamily M S = zeroFamily S := by
  refine Set.Subset.antisymm ?_ (zeroFamily_subset_annihilatorFamily M S)
  rintro K ⟨s, hs, h⟩
  refine ⟨s, hs, ?_⟩
  let E : TopCat.{0} := TopCat.of (Space G (G ⧸ K))
  let c := PairLocalization.pull (ModuleCat.of k k) (TopCat.ofHom (proj G (G ⧸ K))) s.1 s.2
  have h₁ : coefficientMap E g s.1 c = 0 := by
    have h₂ := coefficientMap_singularCup E g (add_zero s.1) c E.singularCohomologyZeroOne
    rw [show E.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom s.1 0 s.1
      (add_zero s.1) c E.singularCohomologyZeroOne = c from
      E.singularCup_singularCohomologyZeroOne_right (add_zero s.1) c] at h₂
    exact h₂.trans (h 0 s.1 (add_zero s.1) (coefficientMap E g 0 E.singularCohomologyZeroOne))
  have h₃ : coefficientMap E (g ≫ r) s.1 c = coefficientMap E r s.1 (coefficientMap E g s.1 c) :=
    ConcreteCategory.congr_hom (coefficientMap_comp E g r s.1) c
  rw [h₁, map_zero, hgr, coefficientMap_id] at h₃
  exact h₃

/-- **Over a field the families of all nonzero coefficient modules agree.** -/
theorem annihilatorFamily_eq_zeroFamily_of_field {F : Type} [Field F] (M : ModuleCat.{0} F)
    [Nontrivial M] (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) F)) :
    annihilatorFamily M S = zeroFamily S := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨r, hr⟩ := (LinearMap.toSpanSingleton F M m).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun a b hab ↦ smul_left_injective F hm hab)
  exact annihilatorFamily_eq_zeroFamily_of_retract
    (ModuleCat.ofHom (LinearMap.toSpanSingleton F M m)) (ModuleCat.ofHom r)
    (ModuleCat.hom_ext hr) S

end TopComb.JoinBorel
