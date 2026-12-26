module

public import PaperLib.Analysis.PolyhedralBanach.Polytope

/-!
# Polytopes as bounded intersections of half-spaces

`TopComb.Polytope.isPolytope_iff_isBounded_and_exists_halfspaces`: **the theorem of Minkowski and
Weyl.** A subset of a finite-dimensional real normed space is the convex hull of a finite set if and
only if it is bounded and the set of solutions of finitely many linear inequalities. The empty set
is included. `TopComb.Polytope.isPolytope_iff_isBounded_and_exists_equations` allows linear
equations and linear inequalities.

For nonempty sets the theorem is `Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope`.

## References

* H. Minkowski, *Geometrie der Zahlen*, Teubner, 1896.
* H. Weyl, *Elementare Theorie der konvexen Polyeder*, Comment. Math. Helv. 7 (1935), 290–306.
* B. Grünbaum, *Convex Polytopes*, Wiley, 1967, Section 3.1.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 12.1.
-/

public section

open Set Convex

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The theorem of Minkowski and Weyl** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Theorem 12.1). A subset of a finite-dimensional real normed space is the convex
hull of a finite set if and only if it is a bounded intersection of finitely many closed
half-spaces, that is, the bounded set of solutions of finitely many linear inequalities. -/
theorem isPolytope_iff_isBounded_and_exists_halfspaces {P : Set E} :
    IsPolytope P ↔ Bornology.IsBounded P ∧
      ∃ (r : ℕ) (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ), P = {x | ∀ i, l i x ≤ c i} := by
  have hset : ∀ (r : ℕ) (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ),
      ⋂ i, (l i).supportingHalfspace (c i) = {x | ∀ i, l i x ≤ c i} := fun r l c => by
    ext x
    simp
  rcases P.eq_empty_or_nonempty with rfl | hP
  · refine ⟨fun _ => ⟨Bornology.isBounded_empty, 1, 0, fun _ => -1, ?_⟩, fun _ => ⟨∅, by simp⟩⟩
    refine (eq_empty_of_forall_notMem fun x hx => ?_).symm
    have h : (0 : ℝ) ≤ -1 := hx 0
    linarith
  · have h := isCompactPolyhedron_iff_exists_halfspace (P := P)
    simp only [isCompactPolyhedron_iff_nonempty_and_isPolytope, hset] at h
    refine ⟨fun hp => ?_, fun ⟨hb, r, l, c, hr⟩ => ?_⟩
    · obtain ⟨-, hc, h'⟩ := h.1 ⟨hP, hp⟩
      exact ⟨hc.isBounded, h'⟩
    · refine (h.2 ⟨hP, Metric.isCompact_of_isClosed_isBounded ?_ hb, r, l, c, hr⟩).2
      rw [hr, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (l i).continuous continuous_const

/-- **The theorem of Minkowski and Weyl, with equations.** A subset of a finite-dimensional real
normed space is the convex hull of a finite set if and only if it is the bounded set of solutions of
finitely many linear equations and linear inequalities. -/
theorem isPolytope_iff_isBounded_and_exists_equations {P : Set E} :
    IsPolytope P ↔ Bornology.IsBounded P ∧
      ∃ (q r : ℕ) (g : Fin q → StrongDual ℝ E) (b : Fin q → ℝ) (l : Fin r → StrongDual ℝ E)
        (c : Fin r → ℝ), P = {x | (∀ i, g i x = b i) ∧ ∀ i, l i x ≤ c i} := by
  rw [isPolytope_iff_isBounded_and_exists_halfspaces]
  refine and_congr_right fun _ => ⟨fun ⟨r, l, c, h⟩ => ⟨0, r, 0, 0, l, c, by simpa using h⟩, ?_⟩
  rintro ⟨q, r, g, b, l, c, rfl⟩
  refine ⟨(q + q) + r, Fin.append (Fin.append g fun i => -g i) l,
    Fin.append (Fin.append b fun i => -b i) c, ?_⟩
  ext x
  simp only [mem_ofPred_eq, Fin.forall_fin_add, Fin.append_left, Fin.append_right, neg_le_neg_iff,
    neg_apply, le_antisymm_iff, forall_and]

end TopComb.Polytope
