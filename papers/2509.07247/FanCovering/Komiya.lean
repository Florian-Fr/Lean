module

public import TopComb.Polytope.ColorfulKomiya

@[expose] public section

/-!
# Komiya's theorem: Theorem 3.8

Theorem 3.8 of arXiv:2509.07247 (Komiya, cited) is the case of one covering of the colorful
polytopal KKMS theorem `TopComb.Polytope.colorful_komiya` (arXiv:1710.07722), with all colors
given the same points `y_σ` and sets `A_σ`, at the point `y_P`.
-/

noncomputable section

open Set TopComb TopComb.Polytope

namespace FanCovering

/-- **Theorem 3.8 (Komiya).** Let `P ⊆ ℝᵈ` be a `d`-dimensional polytope. For every nonempty face
`σ` of `P` (including `P`) let `y_σ ∈ σ` be a point and let `A_σ ⊆ P` be a closed set, such that
`σ ⊆ ⋃_{τ ⊆ σ} A_τ` for every face `σ`. Then there are faces `σ₁, …, σ_k` of `P` with
`y_P ∈ conv{y_{σ₁}, …, y_{σ_k}}` and `⋂ᵢ A_{σᵢ} ≠ ∅`. Theorem 3.8 of arXiv:2509.07247, from
the colorful polytopal KKMS theorem of arXiv:1710.07722. -/
theorem theorem_3_8 {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P)
    (hne : P.Nonempty) (hdim : Convex.affineDim P = d)
    (y : NonemptyFace P → EuclideanSpace ℝ (Fin d)) (hy : ∀ σ, y σ ∈ σ.1)
    (A : NonemptyFace P → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ σ, IsClosed (A σ))
    (_hAP : ∀ σ, A σ ⊆ P)
    (hcov : ∀ σ : NonemptyFace P, σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), A τ) :
    ∃ (k : ℕ) (σ : Fin k → NonemptyFace P),
      y (NonemptyFace.top hne) ∈ convexHull ℝ (range fun i => y (σ i)) ∧
        (⋂ i, A (σ i)).Nonempty := by
  obtain ⟨σ, hσ, hA'⟩ := colorful_komiya hP hdim.le (fun _ => y) (fun _ => hy) (fun _ => A)
    (fun _ => hA) (fun _ => hcov) (hy (NonemptyFace.top hne))
  exact ⟨d + 1, σ, hσ, hA'⟩

end FanCovering
