module

public import TopComb.SimplicialPolytopes.NumericalGTheorem
public import TopComb.SimplicialPolytopes.PolytopeGTheorem

/-!
# Lecture 8: the g-theorem

G. M. Ziegler, *Lectures on Polytopes*, Section 8.6, p. 269.

`TopComb.GTheorem.IsMSequence g` says that `g i` is the number of the multisets of size `i` in a
nonempty lower set of multisets with elements in some `Fin r`, see Theorem 8.34.
-/

public section

open Finset TopComb.GTheorem TopComb.SimplicialPolytopes TopComb.Polytope

namespace LecturesOnPolytopes

/-- **Theorem 8.35** (p. 269), the g-theorem of Billera, Lee and Stanley. Let `d ≥ 1`. A sequence
`g_0, …, g_⌊d/2⌋` of natural numbers, continued by `0`, is the g-vector of a simplicial polytope of
dimension `d`, that is, `g_0 = h_0` and `g_k = h_k - h_(k-1)` for `1 ≤ k ≤ d / 2`, if and only if it
is an M-sequence. -/
theorem theorem_8_35 {d : ℕ} (hd : 1 ≤ d) {g : ℕ → ℕ} (hg : ∀ k, d / 2 < k → g k = 0) :
    (∃ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Convex.affineDim P = d ∧ (g 0 : ℤ) = (boundaryComplex P).hNumber d 0 ∧
        ∀ k, 1 ≤ k → k ≤ d / 2 →
          (g k : ℤ) = (boundaryComplex P).hNumber d k - (boundaryComplex P).hNumber d (k - 1)) ↔
      IsMSequence g := by
  constructor
  · rintro ⟨P, hP, hsimp, hdim, h0, h⟩
    obtain ⟨-, hz, g', hg', hgg'⟩ := mcMullenConditions_iff.1
      ((gTheorem_polytope hd _).1 ⟨P, hP, hsimp, hdim, fun i _ => rfl⟩)
    have heq : ∀ k, k ≤ d / 2 → g k = g' k := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h1 := (isMSequence_iff.1 hg').1
        rw [h1]
        exact_mod_cast h0.trans hz
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have h1 := (h (i + 1) hk0 hk).trans (hgg' i (by omega))
        exact_mod_cast h1
    refine isMSequence_iff.2 ⟨(heq 0 (Nat.zero_le _)).trans (isMSequence_iff.1 hg').1,
      fun i hi => ?_⟩
    by_cases hi' : i + 1 ≤ d / 2
    · rw [heq _ hi', heq i (by omega)]
      exact (isMSequence_iff.1 hg').2 i hi
    · rw [hg _ (not_le.1 hi')]
      exact Nat.zero_le _
  · intro hM
    let h : ℕ → ℤ := fun k => ∑ j ∈ range (min k (d - k) + 1), (g j : ℤ)
    have hstep : ∀ i, 2 * (i + 1) ≤ d → h (i + 1) - h i = g (i + 1) := by
      intro i hi
      simp only [h]
      rw [min_eq_left (by omega), min_eq_left (by omega), sum_range_succ _ (i + 1)]
      ring
    have hzero : h 0 = g 0 := by simp [h]
    have hmc : McMullenConditions d h := by
      refine mcMullenConditions_iff.2 ⟨fun i hi => ?_, ?_, g, hM, hstep⟩
      · simp only [h]
        rw [Nat.sub_sub_self hi, min_comm]
      · rw [hzero, (isMSequence_iff.1 hM).1, Nat.cast_one]
    obtain ⟨P, hP, hsimp, hdim, hh⟩ := (gTheorem_polytope hd h).2 hmc
    refine ⟨P, hP, hsimp, hdim, ?_, fun k hk hk' => ?_⟩
    · rw [hh 0 (Nat.zero_le _), hzero]
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [hh _ (by omega), hh _ (by omega), Nat.add_sub_cancel, hstep i (by omega)]

end LecturesOnPolytopes
