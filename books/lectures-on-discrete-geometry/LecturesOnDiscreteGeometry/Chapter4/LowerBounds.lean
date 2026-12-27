module

public import TopComb.Incidences.GridIncidences
public import TopComb.Incidences.ManyUnitDistances

/-!
# Chapter 4: Lower bounds for incidences and unit distances

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.2, pp. 41, 51–54.

The number `I(m, n)` is `maxIncidences m n`, the largest number of incidences between `m` points and
`n` lines in the plane, and `U(n)` is `maxUnitDistances n`, the largest number of pairs of points at
distance one among `n` points. Logarithms are natural.
-/

public section

open Filter Finset Polynomial Asymptotics TopComb TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-! ### Points and lines -/

/-- **Proposition 4.2.1** (p. 51). For `n = 4 k³` there are at least `4 k⁴ = 4^(-1/3) n^(4/3)`
incidences between suitable `n` points and `n` lines, and `I(n, n) ≥ n^(4/3) / 8` for every `n`. -/
theorem proposition_4_2_1 : (∀ k : ℕ, 4 * k ^ 4 ≤ maxIncidences (4 * k ^ 3) (4 * k ^ 3)) ∧
    ∀ n : ℕ, (n : ℝ) ^ (4 / 3 : ℝ) / 8 ≤ maxIncidences n n := by
  refine ⟨four_mul_pow_four_le_maxIncidences, fun n => ?_⟩
  have h := rpow_mul_rpow_le_maxIncidences n n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · rw [← Real.rpow_add (by exact_mod_cast hn)] at h
    norm_num at h
    linarith

/-- **Exercise 4.2.1** (p. 54), for all `m` and `n`: `I(m, n) ≥ m^(2/3) n^(2/3) / 8`. -/
theorem exercise_4_2_1 (m n : ℕ) :
    (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / 8 ≤ maxIncidences m n := by
  linarith [rpow_mul_rpow_le_maxIncidences m n]

/-- **Theorem 4.1.1 is asymptotically tight** (p. 41). For all `m, n ≥ 1` the number `I(m, n)` lies
between `(m^(2/3) n^(2/3) + m + n) / 10` and `4 (m^(2/3) n^(2/3) + m + n)`. -/
theorem page_41_tightness {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n) / 10 ≤ maxIncidences m n ∧
      (maxIncidences m n : ℝ) ≤ 4 * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n) :=
  ⟨by linarith [add_le_ten_mul_maxIncidences hm hn], maxIncidences_le_four_mul m n⟩

open scoped Classical in
/-- **Points and curves** (p. 54). Let `k ≥ 2`, `m ≥ 1` and `n ≥ m^((k-1)/2)`. There are `m` points
in the plane and `n` graphs of polynomials of degree less than `k` with at least
`m^(2/(k+1)) n^(1-2/(k(k+1))) / (4 k)` incidences. Two of these curves have less than `k` common
points. -/
theorem page_54_curves {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hn : (m : ℝ) ^ (((k : ℝ) - 1) / 2) ≤ n) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (F : Finset ℝ[X]), #P = m ∧ #F = n ∧
      (∀ f ∈ F, f.degree < k) ∧
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g → {x : ℝ | f.eval x = g.eval x}.Finite ∧
        {x : ℝ | f.eval x = g.eval x}.ncard < k) ∧
      (m : ℝ) ^ (2 / ((k : ℝ) + 1)) * (n : ℝ) ^ (1 - 2 / ((k : ℝ) * (k + 1))) / (4 * k) ≤
        #{q ∈ P ×ˢ F | q.1 1 = q.2.eval (q.1 0)} := by
  obtain ⟨P, F, hP, hF, hB, he⟩ := exists_card_eq_maxIncidencesOf
    (fun (p : EuclideanSpace ℝ (Fin 2)) (f : ℝ[X]) => p 1 = f.eval (p 0)) m n
    (infinite_setOf_degree_lt (one_le_two.trans hk))
  refine ⟨P, F, hP, hF, hB, fun f hf g hg hfg => ?_, ?_⟩
  · have h0 : f - g ≠ 0 := sub_ne_zero.2 hfg
    have h1 : {x : ℝ | f.eval x = g.eval x} = ((f - g).roots.toFinset : Set ℝ) := by
      ext x
      simp [h0, sub_eq_zero]
    refine ⟨h1 ▸ Finset.finite_toSet _, ?_⟩
    rw [h1, Set.ncard_coe_finset]
    have h2 : (f - g).degree < k := (degree_sub_le f g).trans_lt (max_lt (hB hf) (hB hg))
    exact_mod_cast ((Nat.cast_le.2 (Multiset.toFinset_card_le _)).trans (card_roots h0)).trans_lt h2
  · have h := rpow_mul_rpow_le_maxPolynomialIncidences hk hm hn
    rw [div_le_iff₀ (by positivity), mul_comm _ (4 * (k : ℝ)), he]
    exact h

/-! ### Unit distances -/

/-- **Theorem 4.2.2** (p. 52), for `n ≥ 4`. There is a constant `c > 0` such that for every `n ≥ 4`
some set of `n` points in the plane has at least `n^(1 + c / log log n)` unit distances. -/
theorem theorem_4_2_2 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
    (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ maxUnitDistances n :=
  exists_forall_rpow_le_maxUnitDistances

/-- **Three points** (p. 52): the bound of Theorem 4.2.2 does not hold for `n = 3`, for any
constant `c > 0`, since `U(3) = 3`. -/
theorem page_52_three_points {c : ℝ} (hc : 0 < c) :
    (maxUnitDistances 3 : ℝ) < (3 : ℝ) ^ (1 + c / Real.log (Real.log 3)) :=
  maxUnitDistances_three_lt hc

/-- **The constant in Theorem 4.2.2** (p. 53): for large `n` every constant `c < log 2` is
possible. -/
theorem page_53_constant {c : ℝ} (hc : c < Real.log 2) : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ maxUnitDistances n :=
  eventually_rpow_le_maxUnitDistances hc

/-- **Lemma 4.2.3** (p. 52). The product of `r` different primes of the form `4 k + 1` is a sum of
the squares of two integers in at least `2^r` ways. The order and the signs are taken into
account. -/
theorem lemma_4_2_3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ∃ k, p = 4 * k + 1) :
    {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (∏ p ∈ S, p : ℕ)}.Finite ∧
      2 ^ #S ≤ {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (∏ p ∈ S, p : ℕ)}.ncard :=
  ⟨finite_sq_add_sq _, two_pow_card_le_ncard_sq_add_sq S fun p hp =>
    ⟨(hS p hp).1, by obtain ⟨k, rfl⟩ := (hS p hp).2; omega⟩⟩

/-- **Theorem 4.2.4** (p. 53), the prime number theorem for arithmetic progressions. If `d ≥ 1` and
`a` are relatively prime, then the number of primes of the form `a + k d` that do not exceed `n` is
`(1 + o(1)) n / (φ(d) ln n)`. -/
theorem theorem_4_2_4 {d a : ℕ} (hd : 1 ≤ d) (h : a.Coprime d) :
    (fun n : ℕ => ({p : ℕ | p.Prime ∧ p ≤ n ∧ ∃ k, p = a + k * d}.ncard : ℝ)) ~[atTop]
      fun n : ℕ => 1 / (d.totient : ℝ) * (n / Real.log n) :=
  isEquivalent_ncard_primes_add_mul (by omega) h

end LecturesOnDiscreteGeometry
