module

public import SecretPreferences.Sperner
public import TopComb.FairDivision.Pseudomanifold

@[expose] public section

/-!
# Sperner's lemma, parity form

§2 of arXiv:1702.07325 states Sperner's lemma in its parity form: a Sperner labeling of a
triangulation of the simplex has an odd number of fully labeled facets. The proof is the
door-counting argument; it applies because every finite geometric triangulation of the simplex is
a pseudomanifold whose boundary is triangulated by the coordinate facets
(`TopComb.FairDivision.toSimplexTriangulation`).
-/

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

namespace SecretPreferences

/-- **Sperner's lemma** (§2 of arXiv:1702.07325), parity form: a Sperner labeling of a finite
triangulation of the standard simplex has an odd number of fully labeled facets. -/
theorem sperner_parity {n : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) (hℓ : IsSpernerLabeling T ℓ) :
    Odd {σ ∈ T.faces | σ.card = n + 1 ∧ σ.image ℓ = Finset.univ}.ncard :=
  TopComb.FairDivision.odd_ncard_fullyLabeled hfin hspace ℓ hℓ

end SecretPreferences
