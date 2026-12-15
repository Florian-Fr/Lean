module

public import TopComb.Polytope.EvenBlocks
public import TopComb.Polytope.TrigCyclic

/-!
# Cyclic polytopes and Gale's evenness condition

Definition 5.1 and Theorem 5.2 (Gale, cited) of arXiv:1410.4336, from `TopComb.Polytope.Cyclic`.
The cyclic polytope `C_d(n)` with `n = N + 1` vertices is `cyclicPolytope N d`, the convex hull of
the points `γ(0), …, γ(N)` of the moment curve `γ(t) = (t, t², …, t^d)`
(`TopComb.Polytope.momentPt`). Its boundary complex `TopComb.Polytope.boundaryCx` has as faces the
nonempty vertex sets lying in a supporting hyperplane; the maximal simplices of `∂C_d(n)` are its
faces with `d` vertices.

In even dimension `2d` the maximal simplices are the disjoint unions of `d` sets `[i, i + 1]_n`
(`theorem_5_2_even`). Proposition 5.4 (Gale, cited; `proposition_5_4`): the points
`γ̃_{2d}(v/n)` of the trigonometric moment curve (`TopComb.Polytope.trigCyclicPts`) span a
simplicial polytope with the same boundary complex as `C_{2d}(n)`.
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

/-- The remark after Theorem 5.2 of arXiv:1410.4336: in even dimension `2d`, a set of `2d`
vertices is a maximal simplex of `∂C_{2d}(n)` if and only if it is a disjoint union of `d` sets
`[i, i + 1]_n` of cyclically consecutive vertices. -/
theorem theorem_5_2_even {N d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ N + 1)
    {σ : Finset (Fin (N + 1))} (hσ : σ.card = 2 * d) :
    σ ∈ (boundaryCx (cyclicPolytope N (2 * d))).faces ↔ IsEvenBlockSet d σ := by
  rw [cyclicPolytope, mem_boundaryCx_cyclicPts_iff_evenBlock strictMono_natCast_val hd hn]
  constructor
  · rintro ⟨-, τ, hτ, hστ⟩
    rwa [eq_of_subset_of_card_le hστ (by rw [hτ.card, hσ])]
  · intro h
    exact ⟨card_pos.1 (by omega), σ, h, subset_rfl⟩

/-- Proposition 5.4 of arXiv:1410.4336 (Gale, cited): for `n = N + 1 ≥ 2d + 1` the convex hull
of `γ̃_{2d}(0), γ̃_{2d}(1/n), …, γ̃_{2d}((n-1)/n)` is a simplicial polytope with the same boundary
complex as the cyclic polytope `C_{2d}(n)`, for the same order of the vertices. -/
theorem proposition_5_4 {N d : ℕ} (hn : 2 * d + 1 ≤ N + 1) :
    IsSimplicialConfig (trigCyclicPts N d) ∧
      (boundaryCx (trigCyclicPts N d)).faces = (boundaryCx (cyclicPolytope N (2 * d))).faces := by
  refine ⟨isSimplicialConfig_trigCyclicPts hn, Set.ext fun σ => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- In `ℝ^0` every continuous linear functional vanishes, so both complexes have no faces.
    have h : ∀ p : Fin (N + 1) → EuclideanSpace ℝ (Fin (2 * 0)), σ ∉ (boundaryCx p).faces := by
      rintro p ⟨-, ℓ, hℓ, -⟩
      refine hℓ (ContinuousLinearMap.ext fun x => ?_)
      rw [show x = 0 from PiLp.ext fun i => i.elim0]
      simp
    exact iff_of_false (h _) (h _)
  rw [mem_boundaryCx_trigCyclicPts_iff hn,
    mem_boundaryCx_cyclicPts_iff_evenBlock (strictMono_cotParam N) hd hn, cyclicPolytope,
    mem_boundaryCx_cyclicPts_iff_evenBlock strictMono_natCast_val hd hn]

/-- The maximal simplices of the boundary of the trigonometric cyclic polytope with vertices
`γ̃_{2d}(v/n)` are the disjoint unions of `d` sets `[i, i + 1]_n`. -/
theorem trigCyclic_facet_iff {N d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ N + 1)
    {σ : Finset (Fin (N + 1))} (hσ : σ.card = 2 * d) :
    σ ∈ (boundaryCx (trigCyclicPts N d)).faces ↔ IsEvenBlockSet d σ := by
  rw [(proposition_5_4 hn).2, theorem_5_2_even hd hn hσ]

end NerveArcs
