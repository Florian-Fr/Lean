module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Cup
public import TopComb.Cohomology.ModTwo.CupProducts

@[expose] public section

/-!
# Mayer–Vietoris and right cup multiplication

For singular cohomology with mod-two coefficients, the boundary of an open cover
commutes with right multiplication by a global cohomology class. This is the
case of empty subspaces of TauCeti's relative version of this statement, using
the degree-zero unit to identify the two boundary maps.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory Set
open TopComb.Height
open TopComb.Postnikov (pull pull_comp pull_id)
namespace TopComb.Geometry.Bundle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pull_cup (f : C(X,Y)) {p q n : ℕ} (h : p + q = n) (a : H Y p) (b : H Y q) :
    pull f R n (cup h a b) = cup h (pull f R p a) (pull f R q b) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) F (λ_ R).inv (λ_ R).hom p q n h a b).symm

variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

/-- The connecting map of the open cover. -/
abbrev delta (n : ℕ) : H ↥(U ∩ V) n ⟶ H X (n + 1) :=
  TopCat.singularCohomologyMayerVietorisδ R F R (X := TopCat.of X) hU hV hc n (n+1) rfl

private abbrev IntP (U V : Set X) :=
  TopPair.ofInclusion (X := TopCat.of X) (inter_subset_inter (empty_subset U) (empty_subset V))

private abbrev UnP (U V : Set X) :=
  TopPair.ofInclusion (X := TopCat.of X) (union_subset_union (empty_subset U) (empty_subset V))

private abbrev pairDelta (n : ℕ) :
    (IntP U V).singularCohomology R F R n ⟶ (UnP U V).singularCohomology R F R (n+1) :=
  TopCat.singularCohomologyPairMayerVietorisδ R F R (X := TopCat.of X)
    (empty_subset U) (empty_subset V) (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (by simp) (by simp) n (n+1) rfl

private theorem pairDelta_cup {p q n : ℕ} (h : p + q = n) (h' : p+1+q = n+1)
    (a : H ↥(U ∩ V) p) (b : H X q) :
    ∃ c : (IntP U V).singularCohomology R F R n,
      (IntP U V).singularCohomologyπ R F R n c =
        cup h a (pull (ContinuousMap.subtypeVal (U ∩ V)) R q b) ∧
      (UnP U V).singularCohomologyπ R F R (n+1) (pairDelta hU hV n c) =
        pull (ContinuousMap.subtypeVal (U ∪ V)) R (n+1) (cup h' (delta hU hV hc p a) b) := by
  have : IsEmpty (UnP U V).snd := ⟨fun x => x.property.elim id id⟩
  have := TopPair.isIso_singularCohomologyπ_of_isEmpty (UnP U V) R F R q
  obtain ⟨b', hb'⟩ := (ModuleCat.epi_iff_surjective
    ((UnP U V).singularCohomologyπ R F R q)).mp inferInstance
      (pull (ContinuousMap.subtypeVal (U ∪ V)) R q b)
  let i := TopCat.interToUnionMap (X := TopCat.of X) (empty_subset U) (empty_subset V)
  refine ⟨(IntP U V).singularCup F (λ_ R).inv (λ_ R).hom p q n h a
    (TopPair.singularCohomologyMap i q b'), ?_, ?_⟩
  · erw [TopPair.singularCohomologyπ_singularCup]
    have hi := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R:=R) (k:=F) (M:=R) i q) b'
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hb'] at hi
    erw [← hi, TopPair.ofInclusionMap_fst]
    exact congrArg (cup h a)
      (pull_comp (ContinuousMap.inclusion (inter_subset_left.trans subset_union_left :
        U ∩ V ⊆ U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V)) R q b).symm
  · have hh := TopCat.singularCohomologyPairMayerVietorisδ_singularCup F
      (X := TopCat.of X) hU hV hc (empty_subset U) (empty_subset V) (by simp) (by simp)
      (λ_ R).inv (λ_ R).hom h rfl rfl h' a b'
    erw [hh, TopPair.singularCohomologyπ_singularCup, hb']
    exact (pull_cup _ h' (delta hU hV hc p a) b).symm

theorem delta_cup {p q n : ℕ} (h : p + q = n) (h' : p+1+q = n+1)
    (a : H ↥(U ∩ V) p) (b : H X q) :
    delta hU hV hc n (cup h a (pull (ContinuousMap.subtypeVal (U ∩ V)) R q b)) =
      cup h' (delta hU hV hc p a) b := by
  obtain ⟨c, hc₁, hc₂⟩ := pairDelta_cup hU hV hc h h' a b
  obtain ⟨y, hy₁, hy₂⟩ := pairDelta_cup hU hV hc (p:=n) (q:=0) (n:=n) rfl rfl
    (cup h a (pull (ContinuousMap.subtypeVal (U ∩ V)) R q b)) (one X)
  rw [pull_one, cup_one_right] at hy₁
  rw [cup_one_right] at hy₂
  have : IsEmpty (IntP U V).snd := ⟨fun x => x.property.1⟩
  have := TopPair.isIso_singularCohomologyπ_of_isEmpty (IntP U V) R F R n
  have hy : y = c := (ModuleCat.mono_iff_injective
    ((IntP U V).singularCohomologyπ R F R n)).mp inferInstance (hy₁.trans hc₁.symm)
  have hi : Function.Injective (pull (ContinuousMap.subtypeVal (U ∪ V)) R (n+1)) := by
    let s : C(X, ↥(U ∪ V)) := ⟨fun x => ⟨x, by rw [hc]; trivial⟩, by fun_prop⟩
    refine Function.LeftInverse.injective (g := pull s R (n+1)) ?_
    intro x
    rw [← pull_comp]
    exact pull_id x
  apply hi
  rw [← hy₂, ← hc₂, hy]

end TopComb.Geometry.Bundle
