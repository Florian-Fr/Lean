module

public import SecretPreferences.Sperner
public import TopComb.FairDivision.Bapat

@[expose] public section

/-!
# Bapat's colorful Sperner lemma and Bapat's count

Theorem 3.5 of arXiv:1701.04955 (Bapat): for `d + 1` Sperner labelings `c₀, …, c_d` of a
triangulation of `Δ_d`, some facet has an ordering `v₀, …, v_d` of its vertices such that
`{c₀(v₀), …, c_d(v_d)}` consists of all `d + 1` colors. After the theorem the paper adds that
Bapat shows at least `(d+1)!` such pairs of facets and orderings. Both are proved in the library
(`TopComb.FairDivision.factorial_le_ncard_colorful`) through the oriented form of the count: the
colorful orderings, each weighted by the orientation of the facet ordering and the sign of its
color permutation, sum to exactly `(d+1)!`.
-/

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

namespace SecretPreferences

/-- **Bapat's colorful Sperner lemma** (Theorem 3.5 of arXiv:1701.04955): for `n + 1` Sperner
labelings `c₀, …, c_n` of a finite triangulation of the standard simplex, there are a facet `σ`
and an ordering `v₀, …, v_n` of its vertices such that `{c₀(v₀), …, c_n(v_n)}` consists of all
`n + 1` colors. -/
theorem bapat {n : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)) (hc : ∀ j, IsSpernerLabeling T (c j)) :
    ∃ σ ∈ T.faces, σ.card = n + 1 ∧ ∃ v : Fin (n + 1) → Fin (n + 1) → ℝ,
      Finset.univ.image v = σ ∧ Finset.univ.image (fun j => c j (v j)) = Finset.univ :=
  TopComb.FairDivision.exists_colorful_facet hfin hspace c hc

/-- **Bapat's count** (§3 of arXiv:1701.04955, after Theorem 3.5): for `n + 1` Sperner labelings
`c₀, …, c_n` of a finite triangulation of the standard simplex, there are at least `(n + 1)!`
pairs `(σ, v)` of a facet `σ` and an ordering `v₀, …, v_n` of its vertices such that
`{c₀(v₀), …, c_n(v_n)}` consists of all `n + 1` colors. -/
theorem bapat_count {n : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)) (hc : ∀ j, IsSpernerLabeling T (c j)) :
    (n + 1).factorial ≤ {p : Finset (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ) |
      p.1 ∈ T.faces ∧ p.1.card = n + 1 ∧ Finset.univ.image p.2 = p.1 ∧
        Finset.univ.image (fun j => c j (p.2 j)) = Finset.univ}.ncard :=
  TopComb.FairDivision.factorial_le_ncard_colorful hfin hspace c hc

end SecretPreferences
