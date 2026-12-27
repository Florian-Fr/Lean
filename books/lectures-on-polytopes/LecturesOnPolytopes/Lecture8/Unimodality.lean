module

public import TopComb.Polytopes.UnimodalFaceVectors

/-!
# Lecture 8: unimodality of f-vectors of simplicial polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 8.6, pp. 271–272: the rows of the matrix `M_d` and
Björner's inequalities for the f-vectors of simplicial polytopes.

`fVector P k` is the entry `f_(k-1)` of the f-vector, so that the number `f_p` is
`fVector P (p + 1)`. A sequence `a 0, …, a n` is unimodal, `IsUnimodalUpTo n a`, if it increases
weakly up to some index and then decreases weakly.
-/

public section

open Convex TopComb.Polytope TopComb.Polytopes TopComb.FaceNumbers

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d : ℕ}

omit [FiniteDimensional ℝ E] in
/-- **Unimodality of an f-vector** (p. 271). The f-vector `f_(-1), f_0, …, f_(d-1), f_d` is unimodal
if there is a `p` such that the numbers increase weakly up to `f_(p-1)` and then decrease weakly.
The index is shifted by one, `fVector P k = f_(k-1)`. -/
theorem page_271_unimodal (P : Set E) (d : ℕ) :
    IsUnimodalUpTo (d + 1) (fVector P) ↔ ∃ p ≤ d + 1,
      (∀ k < p, fVector P k ≤ fVector P (k + 1)) ∧
        ∀ k, p ≤ k → k < d + 1 → fVector P (k + 1) ≤ fVector P k := by
  refine exists_congr fun p => and_congr_right fun hp => ⟨fun h => ⟨fun k hk => ?_,
    fun k hk hkd => ?_⟩, fun h => ⟨monotoneOn_Iic_of_le_succ h.1, antitoneOn_Icc_of_succ_le h.2⟩⟩
  · exact h.1 (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hk) (Nat.le_succ k)
  · exact h.2 ⟨hk, hkd.le⟩ ⟨hk.trans (Nat.le_succ k), hkd⟩ (Nat.le_succ k)

/-- **The rows of `M_d` are unimodal** (p. 271). For `d ≥ 3` the row `j` increases weakly up to a
column `p + 1` and then decreases weakly, where `d / 2 ≤ p ≤ 3 * (d - 1) / 4`. The column `p + 1`
belongs to the number `f_p`. -/
theorem page_271_rows (hd : 3 ≤ d) (j : Fin (d / 2 + 1)) :
    ∃ p, d / 2 ≤ p ∧ p ≤ 3 * (d - 1) / 4 ∧
      (∀ k l : Fin (d + 1), k ≤ l → (l : ℕ) ≤ p + 1 →
        gVectorMatrix d j k ≤ gVectorMatrix d j l) ∧
      ∀ k l : Fin (d + 1), k ≤ l → p + 1 ≤ (k : ℕ) →
        gVectorMatrix d j l ≤ gVectorMatrix d j k := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_peak_gfEntry hd (j := j) (by have := j.2; omega)
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  refine ⟨p, by omega, by omega, fun k l hkl hl => ?_, fun k l hkl hk => ?_⟩
  · exact h3 (Set.mem_Iic.2 (le_trans hkl hl)) (Set.mem_Iic.2 hl) hkl
  · exact h4 ⟨hk, Nat.lt_succ_iff.1 k.2⟩ ⟨hk.trans hkl, Nat.lt_succ_iff.1 l.2⟩ hkl

/-- **Theorem 8.39** (p. 271), Björner's inequalities. The f-vector of a simplicial polytope of
dimension `d ≥ 3` satisfies `f_(-1) < f_0 < ⋯ < f_(⌊d/2⌋-1) ≤ f_⌊d/2⌋` and
`f_⌊3(d-1)/4⌋ > ⋯ > f_(d-1)`. -/
theorem theorem_8_39 (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 3 ≤ d) :
    (∀ k < d / 2, fVector P k < fVector P (k + 1)) ∧
      fVector P (d / 2) ≤ fVector P (d / 2 + 1) ∧
      ∀ k, 3 * (d - 1) / 4 + 1 ≤ k → k < d → fVector P (k + 1) < fVector P k :=
  ⟨fun _ hk => fVector_lt_succ hP hs hdim (by omega),
    fVector_le_succ hP hs hdim (by omega) (by omega),
    fun _ hk hkd => fVector_succ_lt hP hs hdim hd hk hkd⟩

/-- **Theorem 8.39, the bounds are best possible** (p. 272). For `d ≥ 3` and every `p` with
`d / 2 ≤ p ≤ 3 * (d - 1) / 4` there is a simplicial polytope of dimension `d` with
`f_(-1) < f_0 < ⋯ < f_(p-1) < f_p > f_(p+1) > ⋯ > f_(d-1)`. -/
theorem theorem_8_39_best_possible {p : ℕ} (hd : 3 ≤ d) (hp : d / 2 ≤ p)
    (hp' : p ≤ 3 * (d - 1) / 4) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (∀ k < p + 1, fVector P k < fVector P (k + 1)) ∧
        ∀ k, p + 1 ≤ k → k < d → fVector P (k + 1) < fVector P k := by
  obtain ⟨P, hP, hs, hdim, h1, h2⟩ := exists_isSimplicial_peak (by omega : 1 ≤ d) hp hp'
  exact ⟨P, hP, hs, hdim, fun k hk => h1 k (Nat.lt_succ_iff.1 hk), h2⟩

/-- **Unimodality up to dimension 10** (p. 272). The f-vector `f_(-1), f_0, …, f_(d-1), f_d` of a
simplicial polytope of dimension `1 ≤ d ≤ 10` is unimodal. For `d ≥ 3`, `d ≠ 9`, the
inequalities of Theorem 8.39 suffice. For `d = 9` they leave the two steps between `f_4`, `f_5` and
`f_6` open; the matrix `M_9` shows that `f_4 ≥ f_5` implies `f_5 ≥ f_6`. -/
theorem page_272_unimodal (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 1 ≤ d) (hd' : d ≤ 10) : IsUnimodalUpTo (d + 1) (fVector P) := by
  subst hdim
  exact isUnimodalUpTo_fVector hP hs hd hd'

/-- **Face lattices are top heavy** (p. 272 and Exercise 8.34). For a simplicial polytope of
dimension `d` and `0 ≤ i ≤ (d - 3) / 2` one has `f_i < f_(d-2-i)` and `f_i ≤ f_(d-1-i)`. -/
theorem page_272_top_heavy {i : ℕ} (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 3 ≤ d) (hi : i ≤ (d - 3) / 2) :
    fVector P (i + 1) < fVector P (d - 2 - i + 1) ∧
      fVector P (i + 1) ≤ fVector P (d - 1 - i + 1) := by
  rw [show d - 2 - i + 1 = d - 1 - i by omega, show d - 1 - i + 1 = d - i by omega]
  exact ⟨fVector_lt_reverse hP hs hdim (by omega), fVector_le_reverse hP hs hdim (by omega)⟩

end LecturesOnPolytopes
