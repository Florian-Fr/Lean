module

public import TopComb.SphereGraphs.OrientableMatroids

/-!
# Section 7: orientable matroids of rank three

A. Björner, *Topological methods*, Section 7, pp. 1837–1838.

A matroid is orientable (`TopComb.IsOrientableMatroid`) if it is the underlying matroid of an
oriented matroid. The chapter assumes that matroids are simple (p. 1835); this is the hypothesis
that every circuit has at least three elements. The points are the elements, and the lines are the
flats of rank two.
-/

public section

open TopComb Set

namespace TopologicalMethods

variable {α : Type*} {M : Matroid α}

/-- **Section 7, orientable matroids** (p. 1835). A matroid is orientable if and only if it is
isomorphic to the underlying matroid of an oriented matroid `(E, *, 𝒞)`, whose elements are the
pairs `{x, x*}`. -/
theorem section_7_orientable.{u} {α : Type u} {M : Matroid α} : IsOrientableMatroid M ↔
    ∃ (E : Type u) (_ : Finite E) (O : InvolutionOrientedMatroid E) (φ : M.E ≃ O.Pair),
      M.restrictSubtype M.E = O.underlying.comap φ :=
  isOrientableMatroid_iff

/-- **Theorem 7.2 (i)** (p. 1837). A simple orientable matroid of rank three has a line with exactly
two points. -/
theorem theorem_7_2_i (hM : IsOrientableMatroid M) (hr : M.eRank = 3)
    (hs : ∀ C, M.IsCircuit C → 3 ≤ C.ncard) : ∃ L, M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2 :=
  nonempty_of_ncard_ne_zero (s := {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2})
    (Nat.ne_of_gt (three_pos.trans_le (hM.three_le_ncard_lines_two hr hs)))

/-- **Theorem 7.2 (i), the number of the lines.** There are at least three lines with exactly two
points. -/
theorem theorem_7_2_i_three (hM : IsOrientableMatroid M) (hr : M.eRank = 3)
    (hs : ∀ C, M.IsCircuit C → 3 ≤ C.ncard) :
    3 ≤ {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2}.ncard :=
  hM.three_le_ncard_lines_two hr hs

/-- **Theorem 7.2 (ii)** (p. 1837). If the points of a simple orientable matroid of rank three have
two colours, then there is a line whose points have the same colour. -/
theorem theorem_7_2_ii (hM : IsOrientableMatroid M) (hr : M.eRank = 3)
    (hs : ∀ C, M.IsCircuit C → 3 ≤ C.ncard) (c : α → Bool) :
    ∃ L, M.IsFlat L ∧ M.eRk L = 2 ∧ ∀ x ∈ L, ∀ y ∈ L, c x = c y :=
  hM.exists_isFlat_monochromatic hr hs c

/-- **Section 7, the Sylvester–Gallai theorem** (p. 1837). For a finite set `S` of points in the
real plane that are not all on a line there is a line that contains exactly two points of `S`. -/
theorem section_7_sylvester_gallai {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite)
    (h : ¬Collinear ℝ S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ (line[ℝ, p, q] ∩ S : Set (EuclideanSpace ℝ (Fin 2))) = {p, q} := by
  obtain ⟨p, hp, q, hq, hpq, h1⟩ := sylvester_gallai hS h
  refine ⟨p, hp, q, hq, hpq, Subset.antisymm (fun x hx => h1 x hx.2 hx.1) ?_⟩
  rintro x (rfl | rfl)
  exacts [⟨left_mem_affineSpan_pair ℝ _ _, hp⟩, ⟨right_mem_affineSpan_pair ℝ _ _, hq⟩]

/-- **Section 7, the linear case of 7.2 (ii)** (p. 1837; G. D. Chakerian). Let `S` be a finite set
of points in the real plane that are not all on a line, and let the points have two colours. Then
there is a line through two points of `S` that contains only points of `S` of the same colour. -/
theorem section_7_monochromatic_line {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite)
    (h : ¬Collinear ℝ S) (c : EuclideanSpace ℝ (Fin 2) → Bool) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ x ∈ S, x ∈ line[ℝ, p, q] → c x = c p :=
  exists_monochromatic_line hS h c

end TopologicalMethods
