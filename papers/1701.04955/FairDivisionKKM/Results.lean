module

public import SecretPreferences.FairDivision
public import TopComb.FairDivision.Bapat

@[expose] public section

-- The statements use Mathlib's set-valued standard simplex, as `SecretPreferences` does.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

/-!
# Fair division and generalizations of Sperner- and KKM-type results, Section 3

The results of Section 3 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang,
Z. Wellner, *Fair division and generalizations of Sperner- and KKM-type results*,
arXiv:1701.04955, that the formalization of arXiv:1702.07325 (`SecretPreferences`) and the shared
library (`TopComb.FairDivision`) prove, numbered as in the paper. Each is proved by the
corresponding declaration there.

* **Corollary 3.4** (`corollary_3_4`): envy-free cake division for hungry players with closed
  preferences.
* **Theorem 3.5** (`theorem_3_5`): Bapat's colorful Sperner lemma, and (`theorem_3_5_count`) the
  remark after it that Bapat shows at least `(d+1)!` pairs of facets and orderings of their
  vertices that exhibit all colors.
* **Theorem 3.6** (`theorem_3_6`): the strong colorful KKM theorem, for `d` closed KKM covers of
  the `d`-simplex.
* **Corollary 3.7** (`corollary_3_7`): secretive cake cutting.
* **Theorem 3.8** (`theorem_3_8`): the strong colorful KKM theorem for closed dual KKM covers.
* **Corollary 3.9** (`corollary_3_9`): secretive rental harmony (Theorem 1 of arXiv:1702.07325).

Points of the simplex are `x ∈ stdSimplex ℝ (Fin (d + 1))`; covers are the library's
`TopComb.FairDivision.IsKKMCover` and `IsDualKKMCover`, whose sets live in the ambient space
`Fin (d + 1) → ℝ` and are closed there. Triangulations of `Δ_d` are finite Mathlib geometric
simplicial complexes whose space is `stdSimplex ℝ (Fin (d + 1))`, with the library's Sperner
labelings `TopComb.FairDivision.IsSpernerLabeling`.
-/

noncomputable section

open TopComb.FairDivision

namespace FairDivisionKKM

/-- **Corollary 3.4.** Envy-free cake division: for `d + 1` hungry players whose preferences are
nonempty and closed, some division into consecutive pieces of lengths `x` admits a permutation
`τ` assigning each player `i` a piece `τ i` that player accepts. -/
theorem corollary_3_4 {d : ℕ}
    (D : Fin (d + 1) → (Fin (d + 1) → ℝ) → Set (Fin (d + 1)))
    (hne : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) → (D i x).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D i x})
    (hhungry : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) →
      ∀ j ∈ D i x, 0 < x j) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, τ i ∈ D i x :=
  SecretPreferences.cake_cutting D hne hclosed hhungry

/-- **Theorem 3.5** (Bapat). For `d + 1` Sperner colorings `c₀, …, c_d` of a triangulation `K` of
`Δ_d` there are a facet `σ` of `K` and an ordering `v₀, …, v_d` of its vertices such that
`{c₀(v₀), …, c_d(v_d)}` consists of all `d + 1` colors. -/
theorem theorem_3_5 {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex ℝ (Fin (d + 1)))
    (c : Fin (d + 1) → (Fin (d + 1) → ℝ) → Fin (d + 1)) (hc : ∀ j, IsSpernerLabeling K (c j)) :
    ∃ σ ∈ K.faces, σ.card = d + 1 ∧ ∃ v : Fin (d + 1) → Fin (d + 1) → ℝ,
      Finset.univ.image v = σ ∧ Finset.univ.image (fun j => c j (v j)) = Finset.univ :=
  exists_colorful_facet hfin hspace c hc

/-- **Bapat's count** (the remark after Theorem 3.5): there are at least `(d+1)!` pairs of a facet
`σ` and an ordering `v₀, …, v_d` of its vertices such that `{c₀(v₀), …, c_d(v_d)}` consists of
all `d + 1` colors. -/
theorem theorem_3_5_count {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex ℝ (Fin (d + 1)))
    (c : Fin (d + 1) → (Fin (d + 1) → ℝ) → Fin (d + 1)) (hc : ∀ j, IsSpernerLabeling K (c j)) :
    (d + 1).factorial ≤ {p : Finset (Fin (d + 1) → ℝ) × (Fin (d + 1) → Fin (d + 1) → ℝ) |
      p.1 ∈ K.faces ∧ p.1.card = d + 1 ∧ Finset.univ.image p.2 = p.1 ∧
        Finset.univ.image (fun j => c j (p.2 j)) = Finset.univ}.ncard :=
  factorial_le_ncard_colorful hfin hspace c hc

/-- **Theorem 3.6** (strong colorful KKM). For `d` closed KKM covers `C i` of the `d`-simplex there
is a point `x` such that, whichever label `j₀` is deleted, the covers can be matched bijectively
with the remaining labels so that `x` lies in each matched set. -/
theorem theorem_3_6 {d : ℕ}
    (C : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) :=
  strong_colorful_kkm C hC

/-- **Corollary 3.7** (secretive cake cutting). For `d` hungry players with nonempty closed
preferences there is a division `x` such that, whichever piece `j₀` a further, secretive player
takes, the `d` players can be given the other pieces bijectively, each a piece they accept. -/
theorem corollary_3_7 {d : ℕ}
    (D : Fin d → (Fin (d + 1) → ℝ) → Set (Fin (d + 1)))
    (hne : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) → (D i x).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D i x})
    (hhungry : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) →
      ∀ j ∈ D i x, 0 < x j) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, (σ i : Fin (d + 1)) ∈ D i x :=
  SecretPreferences.secretive_cake_cutting D hne hclosed hhungry

/-- **Theorem 3.8** (strong colorful KKM for dual KKM covers): the conclusion of Theorem 3.6 for
`d` closed dual KKM covers. -/
theorem theorem_3_8 {d : ℕ}
    (C : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsDualKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) :=
  strong_dual_colorful_kkm C hC

/-- **Corollary 3.9** (secretive rental harmony). For `m` roommates with nonempty, closed,
miserly demand on `m + 1` rooms there are prices `p` such that, whichever room `j₀` a further,
secretive roommate takes, the `m` roommates can be given the other rooms bijectively, each a room
they accept. -/
theorem corollary_3_9 {m : ℕ}
    (D : Fin m → (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → (D i p).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D i p})
    (hmiserly : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∀ j, p j = 0 → ∀ k ∈ D i p, p k = 0) :
    ∃ p ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, (σ i : Fin (m + 1)) ∈ D i p :=
  SecretPreferences.secretive_roommate D hne hclosed hmiserly

end FairDivisionKKM
