module

public import TopComb.FaceNumbers.Shellable
public import TopComb.FaceNumbers.UpperBound
public import TopComb.Polytope.Pebbles
public import TopComb.SimplicialPolytopes.UpperBoundTheorem

/-!
# Lecture 8: the upper bound theorem

G. M. Ziegler, *Lectures on Polytopes*, Section 8.4, pp. 254–255: the inequalities. The cases of
equality are in `LecturesOnPolytopes.Lecture8.UpperBoundEquality`.
-/

public section

open Module Set Convex PreAbstractSimplicialComplex TopComb.Polytope
open TopComb.FaceNumbers TopComb.SimplicialPolytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 8.23, the inequality** (p. 254), the upper bound theorem of McMullen. A polytope of
dimension `d ≥ 2` with `n = N + 1` vertices has for every `k ≤ d - 1` at most as many faces of
dimension `k` as the cyclic polytope of dimension `d` with `n` vertices. -/
theorem theorem_8_23_inequality {P : Set E} (hP : IsPolytope P) {d N : ℕ} (hd : 2 ≤ d)
    (hdim : affineDim P = d) (hn : (P.extremePoints ℝ).ncard = N + 1) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {k : ℕ} (hk : k < d) :
    {G | IsKFace P k G}.ncard ≤
      {G | IsKFace (convexHull ℝ (range (cyclicPts d t))) k G}.ncard :=
  ncard_isKFace_le_cyclic ht hd hP hdim hn hk

/-- **Lemma 8.26, the inequality** (p. 255). The h-vector of the boundary complex of a simplicial
polytope of dimension `d ≥ 1` with `n` vertices satisfies `h_k ≤ binom (n - d - 1 + k) k`. -/
theorem lemma_8_26_inequality {P : Set E} (hP : IsPolytope P) (hsimp : IsSimplicial P) {d : ℕ}
    (hd : 1 ≤ d) (hdim : affineDim P = d) (k : ℕ) :
    (boundaryComplex P).hNumber d k ≤ ((P.extremePoints ℝ).ncard - d - 1 + k).choose k := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hdim
    rw [affineDim_def, vectorSpan_empty, finrank_bot] at hdim
    omega
  have hn := affineDim_lt_ncard_extremePoints hP hne
  have h := hNumber_boundaryComplex_le hP hsimp hdim k
  rwa [show (P.extremePoints ℝ).ncard - (e + 1) + k - 1 =
    (P.extremePoints ℝ).ncard - (e + 1) - 1 + k by omega] at h

end LecturesOnPolytopes
