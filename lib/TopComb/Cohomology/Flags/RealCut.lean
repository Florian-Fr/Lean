module

public import TopComb.Cohomology.ModTwo.CupProducts

@[expose] public section

/-!
# Cup products vanishing on a cover by two open sets

The two-set form of the relative cup product, for mod-2 classes of any degrees:

* `Height.lifts_of_pull_eq_zero`: a class that restricts to zero on a subset `U` comes from the
  cohomology of the pair `(X, U)` (exactness).
* `Height.cup_eq_zero_of_cover`: if `X = A ∪ B` with `A`, `B` open, `a` restricts to zero on `A`
  and `c` restricts to zero on `B`, then `a ⌣ c = 0`.

`Height.prod_zero_of_cover` is the form for products of degree-one classes; the cut lemma for real
projective spaces in `TopComb.ProjectiveConf` (`ProjectiveConf/Flag.lean`) applies the two-set form
with a class of degree `2n − 2`.
-/

noncomputable section
open Set Topology
namespace TopComb.Height
open CategoryTheory Limits MonoidalCategory TauCeti
open TopComb.Postnikov (pull)

variable {X : Type} [TopologicalSpace X]

/-- A class that restricts to zero on `U` lifts to the cohomology of the pair `(X, U)`. -/
theorem lifts_of_pull_eq_zero (U : Set X) {n : ℕ} (c : H X n)
    (h : pull (ContinuousMap.subtypeVal U) R n c = 0) : lifts U c :=
  (ShortComplex.moduleCat_exact_iff _).mp ((pair U).singularCohomology_exact_space R F R n) c h

/-- **Two-set cut lemma.** If `X = A ∪ B` with `A` and `B` open, `a` restricts to zero on `A` and
`c` restricts to zero on `B`, then `a ⌣ c = 0`: the two classes lift to the cohomology relative to
`A` and to `B`, and their relative cup product lies in the cohomology relative to `A ∪ B = X`. -/
theorem cup_eq_zero_of_cover {p q m : ℕ} (h : p + q = m) {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = univ) (a : H X p) (c : H X q)
    (ha : pull (ContinuousMap.subtypeVal A) R p a = 0)
    (hc : pull (ContinuousMap.subtypeVal B) R q c = 0) : cup h a c = 0 := by
  obtain ⟨x, hx⟩ := lifts_of_pull_eq_zero A a ha
  obtain ⟨y, hy⟩ := lifts_of_pull_eq_zero B c hc
  have hA' : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B)) := hA.preimage continuous_subtype_val
  have hB' : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)) := hB.preimage continuous_subtype_val
  have H := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of X) F (λ_ R).inv
    (λ_ R).hom A B hA' hB' p q m h x y
  have hh : lifts (A ∪ B) (cup h a c) :=
    ⟨_, H.trans (congrArg₂ (fun a b => (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom
      p q m h a b) hx hy)⟩
  rw [hAB] at hh
  obtain ⟨z, hz⟩ := hh
  rw [← hz]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

end TopComb.Height
