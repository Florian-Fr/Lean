module

public import TopComb.Polytopes.Graph

/-!
# Lecture 3: the theorem of Balinski

G. M. Ziegler, *Lectures on Polytopes*, Section 3.5, p. 95.
-/

public section

open Set Convex SimpleGraph TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 3.14** (p. 95), the theorem of Balinski. The graph of a polytope of dimension `d` is
`d`-connected: it remains connected if at most `d - 1` vertices are removed. It has at least `d + 1`
vertices. -/
theorem theorem_3_14 {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    affineDim P + 1 ≤ (P.extremePoints ℝ).ncard ∧
      ∀ S : Set (P.extremePoints ℝ), S.ncard < affineDim P → ((graph P).induce Sᶜ).Connected := by
  have h := isVertexConnected_graph hP hne
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hcard : affineDim P + 1 ≤ (P.extremePoints ℝ).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact h.add_one_le_natCard
  refine ⟨hcard, fun S hS => ?_⟩
  have hlt : S.encard < (affineDim P : ℕ∞) := by
    rw [← S.toFinite.cast_ncard_eq]
    exact_mod_cast hS
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v =>
    isVertexReachable_def.1 (h.isVertexReachable u.1 v.1) hlt u.2 v.2, ?_⟩
  by_contra hempty
  have hS' : S = univ := by
    rw [← compl_empty_iff]
    exact not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ => hempty ⟨⟨x, hx⟩⟩
  rw [hS', ncard_univ, Nat.card_coe_set_eq] at hS
  omega

end LecturesOnPolytopes
