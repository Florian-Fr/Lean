module

public import CoupledEmbeddability.Basic
public import TopComb.Embedding.Configuration

@[expose] public section

/-!
# Biskew maps from coupled embeddings of manifolds

Corollary 2.11 of arXiv:2107.09816 follows from the sphere in a local chart and the
configuration-space construction of Proposition 2.13.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding TopComb.Coupled

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The sphere in a chart gives antipodal pairs in the ordered configuration space. -/
private theorem coindexGE_conf₂_of_chartedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] {p : ℕ} [ChartedSpace (E (p+1)) X] :
    CoindexGE (Conf₂.swap (X := X)) p := by
  obtain ⟨e, he⟩ := exists_sphere_map_of_chartedSpace (p := p) (Classical.arbitrary X)
  refine ⟨⟨fun v => ⟨(e v, e (-v)), he v⟩, ?_⟩, fun v => ?_⟩
  · exact (e.continuous.prodMk (e.continuous.comp continuous_neg)).subtype_mk _
  · apply Subtype.ext
    change (e (-v), e (- -v)) = (e (-v), e v)
    simp only [neg_neg]

/-- Corollary 2.11 of arXiv:2107.09816: a coupled embedding of nonempty manifolds of
positive dimensions `p+1` and `q+1` gives a nonvanishing biskew map on `S^p × S^q`. -/
theorem corollary_2_11 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] {p q d : ℕ}
    [ChartedSpace (E (p+1)) X] [ChartedSpace (E (q+1)) Y]
    (h : CoupledEmbeddable X Y d) :
    ∃ G : C(Sphere p × Sphere q, E d), IsBiskew G ∧ ∀ z, G z ≠ 0 := by
  obtain ⟨f, hf⟩ := h
  exact proposition_2_13 f hf (coindexGE_conf₂_of_chartedSpace (X := X) (p := p))
    (coindexGE_conf₂_of_chartedSpace (X := Y) (p := q))

end CoupledEmbeddability
