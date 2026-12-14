module

public import SecretPreferences.Parity
public import TopComb.FairDivision.KKM

@[expose] public section

-- The statements use Mathlib's set-valued standard simplex, as `SecretPreferences` does.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

/-!
# Fair division and generalizations of Sperner- and KKM-type results, Section 3: Sperner and KKM

Lemma 3.1 (Sperner's lemma, with the parity statement) and Theorem 3.2 (the KKM theorem) of
M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner, *Fair division
and generalizations of Sperner- and KKM-type results*, arXiv:1701.04955.

A triangulation of `Δ_d` is a finite Mathlib geometric simplicial complex whose space is the
standard simplex. A Sperner coloring in the paper's sense (`IsSpernerColoring`: a vertex lying in
a face of `Δ_d` gets a color of that face) is the library's `IsSpernerLabeling` (the color lies in
the positive support of the vertex), by `isSpernerColoring_iff`.

* `lemma_3_1`: a Sperner colored triangulation has a facet exhibiting all `d + 1` colors, and an
  odd number of such facets;
* `theorem_3_2`: the KKM theorem, from Gale's colorful KKM theorem (Theorem 3.3).
-/

noncomputable section

open TopComb.FairDivision

namespace FairDivisionKKM

variable {d : ℕ}

/-- A Sperner coloring in the sense of Section 3 of arXiv:1701.04955: if a vertex `v` of the
triangulation lies in the face of `Δ_d` with vertex set `I`, then its color lies in `I`. -/
def IsSpernerColoring (T : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (c : (Fin (d + 1) → ℝ) → Fin (d + 1)) : Prop :=
  ∀ v ∈ T.vertices, ∀ I : Finset (Fin (d + 1)), v ∈ simplexFace I → c v ∈ I

/-- For a triangulation of the simplex, a Sperner coloring is a Sperner labeling: the smallest
face containing a vertex is spanned by its positive coordinates. -/
theorem isSpernerColoring_iff {T : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hspace : T.space = stdSimplex ℝ (Fin (d + 1))) (c : (Fin (d + 1) → ℝ) → Fin (d + 1)) :
    IsSpernerColoring T c ↔ IsSpernerLabeling T c := by
  classical
  constructor
  · intro h v hv
    have hvs : v ∈ stdSimplex ℝ (Fin (d + 1)) := hspace ▸ T.vertices_subset_space hv
    have hmem := h v hv (Finset.univ.filter fun i => 0 < v i) ⟨hvs, fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hvs.1 i)⟩
    simpa using hmem
  · intro h v hv I hI
    by_contra hcI
    have := hI.2 _ hcI
    have := h v hv
    linarith

/-- **Lemma 3.1 of arXiv:1701.04955** (Sperner's lemma). A Sperner colored triangulation of
`Δ_d` has a facet exhibiting all `d + 1` colors; in fact, the number of such facets is odd. -/
theorem lemma_3_1 {T : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (d + 1)))
    (c : (Fin (d + 1) → ℝ) → Fin (d + 1)) (hc : IsSpernerColoring T c) :
    (∃ σ ∈ T.facets, σ.image c = Finset.univ) ∧
      Odd {σ ∈ T.facets | σ.image c = Finset.univ}.ncard := by
  classical
  have hℓ := (isSpernerColoring_iff hspace c).mp hc
  obtain ⟨σ, hσ, -, himg⟩ := sperner hfin hspace c hℓ
  refine ⟨⟨σ, hσ, himg⟩, ?_⟩
  convert SecretPreferences.sperner_parity hfin hspace c hℓ using 2
  ext τ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hτ, himg⟩
    refine ⟨hτ.1, le_antisymm (card_face_le hspace hτ.1) ?_, himg⟩
    simpa [himg] using Finset.card_image_le (s := τ) (f := c)
  · rintro ⟨hτ, hcard, himg⟩
    exact ⟨mem_facets_of_card_eq hspace hτ hcard, himg⟩

/-- **Theorem 3.2 of arXiv:1701.04955** (Knaster, Kuratowski, Mazurkiewicz). The sets of a closed
KKM cover of `Δ_d` have a common point. -/
theorem theorem_3_2 (C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hC : IsKKMCover C) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ i, x ∈ C i := by
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm (fun _ => C) fun _ => hC
  exact ⟨x, hx, fun i => by simpa using hτ (τ.symm i)⟩

end FairDivisionKKM
