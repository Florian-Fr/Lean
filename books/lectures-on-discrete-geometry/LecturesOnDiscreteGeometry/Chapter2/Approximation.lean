module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Chapter 2: Approximation by fractions, and sums of two squares

J. Matoušek, *Lectures on Discrete Geometry*, Proposition 2.1.3 and Sections 2.2 and 2.3, pp. 19–27.
-/

public section

namespace LecturesOnDiscreteGeometry

/-- **Proposition 2.1.3** (p. 19). For a real number `α ∈ (0, 1)` and a natural number `N ≥ 1` there
are natural numbers `m` and `n` with `1 ≤ n ≤ N` and `|α - m / n| < 1 / (n N)`. -/
theorem proposition_2_1_3 {α : ℝ} (h0 : 0 < α) (_h1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ m n : ℕ, 1 ≤ n ∧ n ≤ N ∧ |α - m / n| < 1 / (n * N) := by
  obtain ⟨n, hn, hnN, h⟩ := Real.exists_nat_abs_mul_sub_round_le α hN
  have hr : 0 ≤ round ((n : ℝ) * α) := by
    rw [round_eq]
    exact Int.floor_nonneg.2 (by positivity)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hr
  rw [hm] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨m, n, hn, hnN, ?_⟩
  have h2 : |α - m / n| = |(n : ℝ) * α - (m : ℤ)| / n := by
    rw [eq_div_iff hn'.ne', ← abs_of_pos hn', ← abs_mul, abs_of_pos hn']
    congr 1
    field_simp
    push_cast
    ring
  rw [h2, div_lt_div_iff₀ hn' (by positivity)]
  have h3 : |(n : ℝ) * α - (m : ℤ)| * N < 1 := by
    refine (mul_le_mul_of_nonneg_right h hN'.le).trans_lt ?_
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  nlinarith

/-- **Infinitely many approximations** (p. 19). For an irrational number `α` there are infinitely
many fractions `m / n` with `|α - m / n| < 1 / n²`. -/
theorem page_19_infinitely_many {α : ℝ} (h : Irrational α) :
    {q : ℚ | ∃ (m : ℤ) (n : ℕ), 1 ≤ n ∧ q = m / n ∧ |α - m / n| < 1 / (n : ℝ) ^ 2}.Infinite :=
  (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational h).mono fun q hq =>
    ⟨q.num, q.den, q.pos, (Rat.num_div_den q).symm, by
      rwa [show (q.num : ℝ) / q.den = q by exact_mod_cast Rat.num_div_den q]⟩

/-- **A group that is not discrete** (p. 22). The integer combinations of `1` and `√2` are dense in
the real line. -/
theorem page_22_dense : Dense {x : ℝ | ∃ i j : ℤ, x = i * 1 + j * √2} := by
  have h : Dense (AddSubgroup.closure {(√2 : ℝ), 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa using irrational_sqrt_two)
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubgroup.mem_closure_pair, zsmul_eq_mul]
  exact ⟨fun ⟨i, j, h⟩ => ⟨j, i, by rw [h]; ring⟩, fun ⟨j, i, h⟩ => ⟨i, j, by rw [← h]; ring⟩⟩

/-- **Theorem 2.3.1** (p. 27), the two-square theorem. Every prime `p ≡ 1 (mod 4)` is a sum of two
squares. -/
theorem theorem_2_3_1 {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact ⟨a, b, by exact_mod_cast hab.symm⟩

/-- **Lemma 2.3.2** (p. 27). For a prime `p ≡ 1 (mod 4)` the number `-1` is a quadratic residue
modulo `p`. -/
theorem lemma_2_3_2 {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) : ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (show p % 4 ≠ 3 by omega)
  refine ⟨x.val, (ZMod.intCast_eq_intCast_iff _ _ _).1 ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, sq, hx]

end LecturesOnDiscreteGeometry
