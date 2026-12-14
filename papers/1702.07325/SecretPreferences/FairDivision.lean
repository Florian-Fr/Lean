module

public import SecretPreferences.Rental
public import TopComb.FairDivision.KKM

@[expose] public section

-- The paper uses the set of barycentric coordinates for the simplex and its faces.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

/-!
# Strong KKM covers and fair division

The KKM and dual KKM covers, the strong colorful KKM theorems and the colorful
KKM theorems are in the shared library (`TopComb.FairDivision`,
`lib/TopComb/FairDivision/KKM.lean`); this module restates them under the
names of this package and derives the cake-cutting corollaries.
-/

noncomputable section

open Set
open scoped BigOperators

namespace SecretPreferences

export TopComb.FairDivision (simplexFace IsKKMCover IsDualKKMCover)

/-- The face formulation of KKM is equivalent to the positive-coordinate
cover condition used by the matching theorem. -/
theorem isKKMCover_iff {d : ℕ}
    (C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)) :
    IsKKMCover C ↔ (∀ j, IsClosed (C j)) ∧
      ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∃ j, x ∈ C j ∧ 0 < x j :=
  TopComb.FairDivision.isKKMCover_iff C

/-- The strong colorful KKM theorem (Theorem 3.6 of arXiv:1701.04955,
closed-cover version): one point supports all choices of an omitted label. -/
theorem strong_colorful_kkm {d : ℕ}
    (C : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) :=
  TopComb.FairDivision.strong_colorful_kkm C hC

/-- The strong dual colorful KKM theorem (Theorem 3.8 of arXiv:1701.04955,
closed-cover version). -/
theorem strong_dual_colorful_kkm {d : ℕ}
    (C : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsDualKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) :=
  TopComb.FairDivision.strong_dual_colorful_kkm C hC

/-- The colorful KKM theorem with one cover per label (Gale; arXiv:1701.04955, Theorem 3.3). -/
theorem colorful_kkm {d : ℕ}
    (C : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, x ∈ C i (τ i) :=
  TopComb.FairDivision.colorful_kkm C hC

/-- The ordinary dual colorful KKM conclusion. -/
theorem dual_colorful_kkm {d : ℕ}
    (C : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsDualKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, x ∈ C i (τ i) :=
  TopComb.FairDivision.dual_colorful_kkm C hC

/-- Hungry preferences produce a KKM cover of the simplex of piece lengths. -/
theorem demand_isKKMCover {d : ℕ}
    (D : (Fin (d + 1) → ℝ) → Set (Fin (d + 1)))
    (hne : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), (D x).Nonempty)
    (hclosed : ∀ j, IsClosed {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D x})
    (hhungry : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j ∈ D x, 0 < x j) :
    IsKKMCover (fun j => {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D x}) := by
  refine ⟨hclosed, ?_⟩
  intro I x hx
  obtain ⟨j, hj⟩ := hne x hx.1
  have hjI : j ∈ I := by
    by_contra h
    have := hhungry x hx.1 j hj
    rw [hx.2 j h] at this
    exact lt_irrefl 0 this
  exact ⟨j, hjI, hx.1, hj⟩

/-- Secretive cake cutting (Corollary 3.7 of arXiv:1701.04955). The coordinates
are lengths of consecutive pieces, and hungry players never demand a zero-length
piece. After any piece is chosen by the secretive player, the remaining players
can receive distinct demanded pieces. -/
theorem secretive_cake_cutting {d : ℕ}
    (D : Fin d → (Fin (d + 1) → ℝ) → Set (Fin (d + 1)))
    (hne : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) → (D i x).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D i x})
    (hhungry : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) →
      ∀ j ∈ D i x, 0 < x j) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, (σ i : Fin (d + 1)) ∈ D i x := by
  obtain ⟨x, hx, hsecret⟩ := strong_colorful_kkm
    (fun i j => {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D i x})
    (fun i => demand_isKKMCover (D i) (hne i) (hclosed i) (hhungry i))
  refine ⟨x, hx, fun j₀ => ?_⟩
  obtain ⟨σ, hσ⟩ := hsecret j₀
  exact ⟨σ, fun i => (hσ i).2⟩

/-- Ordinary envy-free cake cutting, with one hungry player per piece. -/
theorem cake_cutting {d : ℕ}
    (D : Fin (d + 1) → (Fin (d + 1) → ℝ) → Set (Fin (d + 1)))
    (hne : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) → (D i x).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ j ∈ D i x})
    (hhungry : ∀ i x, x ∈ stdSimplex ℝ (Fin (d + 1)) →
      ∀ j ∈ D i x, 0 < x j) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, τ i ∈ D i x := by
  obtain ⟨x, hx, hsecret⟩ := secretive_cake_cutting (fun i => D i.castSucc)
    (fun i => hne i.castSucc) (fun i => hclosed i.castSucc)
    (fun i => hhungry i.castSucc)
  exact ⟨x, hx, exists_perm_of_secretive (fun i => D i x) (hne _ x hx) hsecret⟩

end SecretPreferences
