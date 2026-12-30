module

public import TopComb.TowerEvents.Size
public import Mathlib.Algebra.CharP.Two

/-!
# Reading the induced chain maps

Equation (3) of Dey and Russold, arXiv:2505.08755, in characteristic
two. The vertex order used to store each chain basis is arbitrary.
The recovered image determines both the target simplex and the case
in which the column vanishes.
-/

@[expose] public section

noncomputable section

open TopComb.PosetTowers Finset
open scoped Classical

universe u v

namespace TopComb.TowerEvents

variable {P : Type u} [PartialOrder P] {α : Type v}
    {V : P → Type u} [∀ x, LinearOrder (V x)]
    (T : Tower V) (lab : ∀ x, V x ↪ α)

open TauCeti OrderedSimplicialChain AbstractSimplicialComplex TopComb.PersistenceModules

variable (k : Type) [Field k] [CharP k 2] {x y : P} {d : ℕ}

/-- Image of one oriented basis column. The two alternatives are distinguished
by the cardinality of the vertex image. -/
theorem column_cases (h : x ≤ y) (i : RealizationCell (T.K x) d) :
    let u := OrderedSimplicialChain.map k (T.transition h) d (Finsupp.single i 1)
    ((i.1.1.image (T.transition h)).card < d+1 ∧ u = 0) ∨
      ∃ j : RealizationCell (T.K y) d,
        i.1.1.image (T.transition h) = j.1.1 ∧ u = Finsupp.single j 1 := by
  let f := T.transition h ∘ i.vertexEmbedding
  have hi : univ.image f = i.1.1.image (T.transition h) := by
    rw [show f = T.transition h ∘ i.vertexEmbedding from rfl,image_comp,i.image_vertexEmbedding]
  have hf : univ.image f ∈ T.K y := hi.symm ▸ (T.transition h).map_face i.1.2
  simp only [OrderedSimplicialChain.map_single,one_smul]
  change (_ ∧ tupleChain (K := T.K y) k f = 0) ∨
    ∃ j, _ ∧ tupleChain (K := T.K y) k f = Finsupp.single j 1
  by_cases hj : Function.Injective f
  · obtain ⟨j,σ,he⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hj hf
    refine .inr ⟨j,?_,?_⟩
    · rw [← hi, he, image_comp,image_univ_of_surjective σ.surjective,j.image_vertexEmbedding]
    · rw [he,tupleChain_vertexEmbedding_comp]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp | hp
      · rw [hp,one_smul]
      · rw [hp,Units.smul_def]
        simp [← Finsupp.single_neg,CharTwo.neg_one_eq_one]
  refine .inl ⟨?_,tupleChain_eq_zero_of_not_injective hj⟩
  rw [← hi]
  have he : (univ.image f).card < (univ : Finset (Fin (d+1))).card := by
    apply lt_of_le_of_ne card_image_le
    exact fun he => hj (fun _ _ h' => (card_image_iff.mp he) (mem_univ _) (mem_univ _) h')
  simpa using he

theorem column_iff (h : x ≤ y) (i : RealizationCell (T.K x) d)
    (j : RealizationCell (T.K y) d) :
    OrderedSimplicialChain.map k (T.transition h) d (Finsupp.single i 1) = Finsupp.single j 1 ↔
      i.1.1.image (T.transition h) = j.1.1 := by
  rcases column_cases T k h i with ⟨hc,h₀⟩ | ⟨l,hl,he⟩
  · have hn : i.1.1.image (T.transition h) ≠ j.1.1 := fun h' => by
      rw [h',j.2] at hc
      exact (lt_irrefl _ hc)
    exact iff_of_false (fun h' => one_ne_zero
      (Finsupp.single_eq_zero.mp (h'.symm.trans h₀))) hn
  · rw [he,hl,Finsupp.single_left_inj one_ne_zero]
    exact ⟨fun h' => by rw [h'], RealizationCell.ext⟩

variable [Finite P] [∀ x, Finite (V x)]

/-- The event list determines the matrix column when its image is nonzero. -/
theorem read_column (h : x ≤ y) (i : RealizationCell (T.K x) d)
    (j : RealizationCell (T.K y) d) :
    structureMap (T.chains k d) h (Finsupp.single i 1) = Finsupp.single j 1 ↔
      (encode T lab).arrive y (x,i.1.1.image (lab x)) = j.1.1.image (lab y) := by
  rw [arrive_eq T lab h, image_inj (lab y).injective]
  exact column_iff T k h i j

/-- The event list detects collapsed simplices at every comparable pair of grades. -/
theorem read_zero (h : x ≤ y) (i : RealizationCell (T.K x) d) :
    structureMap (T.chains k d) h (Finsupp.single i 1) = 0 ↔
      ((encode T lab).arrive y (x,i.1.1.image (lab x))).card < d+1 := by
  rw [arrive_eq T lab h,card_image_of_injective _ (lab y).injective]
  change OrderedSimplicialChain.map k (T.transition h) d (Finsupp.single i 1) = 0 ↔ _
  rcases column_cases T k h i with ⟨hc,h₀⟩ | ⟨l,hl,he⟩
  · exact iff_of_true h₀ hc
  · simp [he,hl,l.2]

end TopComb.TowerEvents
