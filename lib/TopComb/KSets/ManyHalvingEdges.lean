module

public import TopComb.KSets.DoubledLines
public import TopComb.KSets.MonotoneMaxima
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Sets with many halving edges

For every `m ≥ 1` there are `2^m` lines in general position in the plane with at least `(m + 1) 2^(m
- 2)` vertices of the middle level. The construction starts with two lines and replaces every line
by two nearly parallel lines in each step. By duality there are `n` points in general position in
the plane with at least a constant times `n log n` halving edges, first for the powers of two and by
monotonicity for all even `n`.

## Main results

* `TopComb.KSets.exists_lines_ncard_meetInMiddle`: **the lines**, where every vertex is counted
  twice.
* `TopComb.KSets.succ_mul_two_pow_le_maxHalvingFacets`: the number of halving edges for `2^m`
  points.
* `TopComb.KSets.mul_logb_le_maxHalvingFacets`: **`n` points in the plane can have `n log₂ n / 8`
  halving edges**, for every even `n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
* P. Erdős, L. Lovász, A. Simmons, E. G. Straus, *Dissection graphs of planar point sets*, in: A
  Survey of Combinatorial Theory, North-Holland, 1973.
-/

public section

open Finset

namespace TopComb.KSets

/-- Two lines that meet have one vertex, and it is in the middle level. -/
private theorem two_lines : ∃ l : Fin 2 → ℝ × ℝ, LinesInGeneralPosition l ∧
    2 ≤ {p : Fin 2 × Fin 2 | MeetInMiddle l p.1 p.2}.ncard := by
  let l : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 0)]
  have h : MeetInMiddle l 0 1 := by
    refine ⟨by simp [l], 0, by simp [l, lineHeight], ?_⟩
    simp [lineBalance, l, lineHeight]
  refine ⟨l, ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [l]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  · have h1 : ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ⊆ {p | MeetInMiddle l p.1 p.2} := by
      rintro p (rfl | rfl)
      exacts [h, h.symm]
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rwa [Set.ncard_pair (by simp)] at h2

/-- **Lines with many vertices of the middle level**: for `m ≥ 1` there are `2^m` lines in general
position with at least `(m + 1) 2^(m - 2)` vertices of the middle level. The pairs `(i, j)` count
every vertex twice. -/
theorem exists_lines_ncard_meetInMiddle {m : ℕ} (hm : 1 ≤ m) : ∃ l : Fin (2 ^ m) → ℝ × ℝ,
    LinesInGeneralPosition l ∧
      (m + 1) * 2 ^ m ≤ 2 * {p : Fin (2 ^ m) × Fin (2 ^ m) | MeetInMiddle l p.1 p.2}.ncard := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨l, hl, h⟩ := two_lines
    exact ⟨l, hl, (Nat.mul_le_mul_left 2 h :)⟩
  | succ m hm ih =>
    obtain ⟨l, hl, h⟩ := ih
    obtain ⟨l', hl', h'⟩ := exists_doubledLines hl (by
      rw [Fintype.card_fin]
      exact (Nat.even_pow' (by omega)).2 even_two)
    let e : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m) × Bool := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, pow_succ])
    refine ⟨l' ∘ e, hl'.comp_injective e.injective, ?_⟩
    rw [ncard_meetInMiddle_comp_equiv, pow_succ]
    rw [Fintype.card_fin] at h'
    linarith

/-- **Points with many halving edges**: for `m ≥ 1` there are `2^m` points in general position in
the plane with at least `(m + 1) 2^(m - 2)` halving edges. -/
theorem succ_mul_two_pow_le_maxHalvingFacets {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) * 2 ^ m ≤ 4 * maxHalvingFacets 2 (2 ^ m) := by
  obtain ⟨l, hl, h⟩ := exists_lines_ncard_meetInMiddle hm
  rw [ncard_meetInMiddle hl.1] at h
  have h1 := ncard_halvingFacets_le_maxHalvingFacets hl.inGeneralPosition
  rw [Nat.card_fin] at h1
  omega

/-- **The lower bound `n log n`**: for every even `n` there are `n` points in general position in
the plane with at least `n log₂ n / 8` halving edges. -/
theorem mul_logb_le_maxHalvingFacets {n : ℕ} (hn : Even n) :
    n * Real.logb 2 n ≤ 8 * maxHalvingFacets 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp
  have h2 : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  set m := Nat.log 2 n with hm
  have h3 : 2 ^ m ≤ n := Nat.pow_log_le_self 2 h0.ne'
  have h4 : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h5 : 1 ≤ m := Nat.log_pos one_lt_two h2
  have h6 := (succ_mul_two_pow_le_maxHalvingFacets h5).trans
    (Nat.mul_le_mul_left 4 (maxHalvingFacets_mono h3 (hn.add even_two)))
  have h7 : ((m : ℝ) + 1) * 2 ^ m ≤ 4 * maxHalvingFacets 2 n := by exact_mod_cast h6
  have h8 : (n : ℝ) ≤ 2 * 2 ^ m := by
    have : (n : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast h4.le
    rwa [pow_succ, mul_comm] at this
  have h9 : Real.logb 2 n ≤ m + 1 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast h0)]
    have : (n : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast h4.le
    exact_mod_cast this
  have h10 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast h0)
  calc n * Real.logb 2 n ≤ 2 * 2 ^ m * (m + 1) := by gcongr
    _ ≤ 8 * maxHalvingFacets 2 n := by linarith

end TopComb.KSets
