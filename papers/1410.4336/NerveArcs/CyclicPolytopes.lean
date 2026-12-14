module

public import TopComb.Polytope.Cyclic

/-!
# Cyclic polytopes and Gale's evenness condition

Definition 5.1 and Theorem 5.2 (Gale, cited) of arXiv:1410.4336, from `TopComb.Polytope.Cyclic`.
The cyclic polytope `C_d(n)` with `n = N + 1` vertices is `cyclicPolytope N d`, the convex hull of
the points `γ(0), …, γ(N)` of the moment curve `γ(t) = (t, t², …, t^d)`
(`TopComb.Polytope.momentPt`). Its boundary complex `TopComb.Polytope.boundaryCx` has as faces the
nonempty vertex sets lying in a supporting hyperplane; the maximal simplices of `∂C_d(n)` are its
faces with `d` vertices.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Polytope

namespace NerveArcs

/-- Definition 5.1 of arXiv:1410.4336: the vertices `γ(0), …, γ(N)` of the cyclic polytope
`C_d(N + 1)` on the moment curve. -/
def cyclicPolytope (N d : ℕ) : Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  cyclicPts d fun v => ((v : ℕ) : ℝ)

theorem strictMono_natCast_val {N : ℕ} : StrictMono fun v : Fin (N + 1) => ((v : ℕ) : ℝ) :=
  fun _ _ h => by simp only; exact_mod_cast h

/-- Theorem 5.2 of arXiv:1410.4336 (Gale's evenness condition): for `n = N + 1 > d ≥ 2` the
cyclic polytope `C_d(n)` is simplicial, and a set `σ` of `d` vertices is a maximal simplex of
`∂C_d(n)` if and only if every interval `[x, y]` with `x, y ∉ σ` contains an even number of
vertices of `σ`. -/
theorem theorem_5_2 {N d : ℕ} (hd : 2 ≤ d) (hdN : d < N + 1) :
    IsSimplicialConfig (cyclicPolytope N d) ∧
      ∀ σ : Finset (Fin (N + 1)), σ.card = d →
        (σ ∈ (boundaryCx (cyclicPolytope N d)).faces ↔
          ∀ x y, x ∉ σ → y ∉ σ → x < y → Even (σ.filter fun k => x ≤ k ∧ k ≤ y).card) := by
  refine ⟨isSimplicialConfig_cyclicPts strictMono_natCast_val.injective, fun σ hσ => ?_⟩
  rw [cyclicPolytope, gale_evenness strictMono_natCast_val (by omega) (by omega) hσ]
  refine forall₄_congr fun x y hx hy => imp_congr_right fun _ => ?_
  have : (σ.filter fun k => x ≤ k ∧ k ≤ y) = σ.filter fun k => x < k ∧ k < y := by
    refine filter_congr fun k hk => ?_
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨lt_of_le_of_ne h₁ (by rintro rfl; exact hx hk),
        lt_of_le_of_ne h₂ (by rintro rfl; exact hy hk)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.le, h₂.le⟩
  rw [this]

end NerveArcs
