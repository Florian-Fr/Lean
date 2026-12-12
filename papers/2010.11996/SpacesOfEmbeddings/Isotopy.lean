import SpacesOfEmbeddings.Basic

/-!
# Jointly continuous isotopies

The isotopy formulation of Lemma 2.1 of arXiv:2010.11996. For the "only if" direction, local
compactness of the domain ensures that evaluation of a compact-open path is jointly continuous.
-/

noncomputable section

open Topology TopComb TopComb.Embedding

namespace SpacesOfEmbeddings

/-- The "only if" direction of Lemma 2.1 of arXiv:2010.11996, with an isotopy represented by
a jointly continuous map whose slices are topological embeddings. Local compactness of `X` makes
evaluation of a compact-open path jointly continuous. -/
theorem lemma_2_1_isotopy_mp (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    (d ℓ : ℕ) (h : CoindexGE (embFlip X d ℓ) 1) :
    ∃ F : C(unitInterval × X, EuclideanSpace ℝ (Fin d)),
      (∀ t, IsEmbedding (fun x => F (t, x))) ∧
      ∀ x, F (1, x) = flipFirst d ℓ (F (0, x)) := by
  obtain ⟨f, ⟨γ⟩⟩ := (lemma_2_1 X d ℓ).mp h
  let F : C(unitInterval × X, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun z => (γ z.1).val z.2, continuous_eval.comp
      (((continuous_subtype_val.comp γ.continuous).comp continuous_fst).prodMk
        continuous_snd)⟩
  refine ⟨F, fun t => (γ t).property, ?_⟩
  intro x
  change (γ 1).val x = flipFirst d ℓ ((γ 0).val x)
  rw [γ.target, γ.source]
  rfl

/-- The "if" direction of Lemma 2.1 of arXiv:2010.11996, for an isotopy represented by a
jointly continuous map whose slices are topological embeddings. -/
theorem lemma_2_1_isotopy_mpr (X : Type*) [TopologicalSpace X] (d ℓ : ℕ)
    (h : ∃ F : C(unitInterval × X, EuclideanSpace ℝ (Fin d)),
      (∀ t, IsEmbedding (fun x => F (t, x))) ∧
      ∀ x, F (1, x) = flipFirst d ℓ (F (0, x))) :
    CoindexGE (embFlip X d ℓ) 1 := by
  obtain ⟨F, he, ho⟩ := h
  apply (lemma_2_1 X d ℓ).mpr
  let g : C(unitInterval, Emb X d) :=
    ⟨fun t => ⟨F.curry t, he t⟩, F.curry.continuous.subtype_mk _⟩
  refine ⟨g 0, ⟨{ toContinuousMap := g, source' := rfl, target' := ?_ }⟩⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact ho x

end SpacesOfEmbeddings
