module

public import TopComb.TowerBases.Resolving
public import TopComb.PosetTowers.Tower
public import Mathlib.Algebra.CharP.Two

/-!
# Presenting the chains of a simplicial tower

At each grade the basis consists of the simplices. An arbitrary simplicial
map either identifies vertices, in which case the image is zero, or maps
the simplex bijectively onto a simplex. In characteristic two the sorting
permutation acts trivially.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

open TauCeti OrderedSimplicialChain AbstractSimplicialComplex

variable {V : P → Type u} [∀ s, LinearOrder (V s)] (T : Tower V)
variable (k) [CharP k 2]

theorem simplex_image {s t : P} (h : s ≤ t) {n : ℕ} (i : RealizationCell (T.K s) n) :
    OrderedSimplicialChain.map k (T.transition h) n (Finsupp.single i 1) = 0 ∨
    ∃ j : RealizationCell (T.K t) n,
      OrderedSimplicialChain.map k (T.transition h) n (Finsupp.single i 1) =
        Finsupp.single j 1 := by
  let g := T.transition h ∘ i.vertexEmbedding
  have hm : Finset.univ.image i.vertexEmbedding ∈ T.K s := i.image_vertexEmbedding ▸ i.1.2
  have hg : Finset.univ.image g ∈ T.K t := (T.transition h).image_comp_mem hm
  simp only [map_single, one_smul]
  change tupleChain (K := T.K t) k g = 0 ∨ ∃ j, tupleChain (K := T.K t) k g = _
  by_cases hi : Function.Injective g
  · obtain ⟨j,σ,he⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hi hg
    refine .inr ⟨j,?_⟩
    rw [he, tupleChain_vertexEmbedding_comp]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
    · rw [e, one_smul]
    · rw [e, Units.smul_def]
      simp [← Finsupp.single_neg, CharTwo.neg_one_eq_one]
  exact .inl (tupleChain_eq_zero_of_not_injective hi)

/-- The simplex bases with their partial transition maps. -/
def simplices (n : ℕ) : Coordinate (T.chains k n) where
  index s := RealizationCell (T.K s) n
  basis _ := Finsupp.basisSingleOne
  transition h i := simplex_image k T h i

variable [Finite P] [∀ s, Finite (V s)]

/-- Theorems 24, 45 and 51 of arXiv:2505.08755, with the reduction of the
second syzygies. The relation matrix is a graded incidence matrix with
one row removed. -/
theorem chain_resolution (n : ℕ) :
    ∃ R : Resolution (T.chains k n), Graphic (simplices k T n) R :=
  graphic (T.chains_finite _ _) _

end TopComb.TowerBases
