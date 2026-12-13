module

public import TopComb.Polytope.ColorfulKomiya

/-!
# Definitions

* `E k`: the Euclidean space `ℝ^k`.
* `cone σ`: the cone of a set `σ`, read as its positive hull `{t • x | t ≥ 0, x ∈ σ}`.
* `Face P`: the nonempty faces of `P` (including `P` itself), the index type of the families of
  points and sets of Theorems 1.1, 2.1 and 2.2. Faces are exposed faces (`Convex.IsFace`);
  a polytope has finitely many (`TopComb.Polytope.NonemptyFace.finite`).
-/

@[expose] public section

namespace ColorfulKomiya

/-- The Euclidean space `ℝ^k`. -/
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The cone of a set `σ`, read as its positive hull `{t • x | t ≥ 0, x ∈ σ}`. -/
def cone {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : Set V) : Set V :=
  {z | ∃ t ≥ (0 : ℝ), ∃ x ∈ σ, z = t • x}

/-- The nonempty faces of `P`, `P` itself included. -/
abbrev Face {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : Set V) : Type _ :=
  TopComb.Polytope.NonemptyFace P

end ColorfulKomiya
