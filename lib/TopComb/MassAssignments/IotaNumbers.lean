module

public import TopComb.MassAssignments.Iota
public import TopComb.Combinatorics.BinomialParity
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Properties of the numbers `ι_k(m₁, …, m_k)`

Propositions 2.13 and 2.14 of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025), 41–104 (arXiv:2303.01085), on the numbers `ι_k(m₁, …, m_k)` of
`MassAssignments/Iota.lean`. The integers `m₁, …, m_k` are positive.

Proposition 2.13:

1. `le_iota_snoc`: if `ι_k(m₁, …, m_k) ≥ c` and `a ≥ 2^k c + 1`, then `ι_{k+1}(m₁, …, m_k, a) ≥ c`;
2. `le_iota_of_two_pow_mul_lt`: if `mᵢ ≥ 2^{i-1} c + 1` for all `i`, then `ι_k(m₁, …, m_k) ≥ c`;
3. `iota_two_pow_mul_add_one`: `ι_k(c + 1, 2c + 1, …, 2^{k-1} c + 1) = c`;
4. `le_iota_append`: if `ι_s(m₁, …, m_s) ≥ c` and `ι_r(n₁, …, n_r) ≥ 2^s c`, then
   `ι_{s+r}(m₁, …, m_s, n₁, …, n_r) ≥ c`;
5. `le_iota_snoc_of_two_mul_le`: if `ι_k(m₁, …, m_k) ≥ 2c` and `a ≥ c + 1`, then
   `ι_{k+1}(m₁, …, m_k, a) ≥ c`;
6. `le_iota_two_iff`: `c ≤ ι₂(m₁, m₂)` if and only if some `i ≤ c` with `C(c, i)` odd satisfies
   `2c - m₂ + 1 ≤ i ≤ m₁ - c - 1`;
7. `le_iota_two_two_pow_add`: `ι₂(2^t + 2r, 2^{t+1} + r) ≥ 2^t + r - 1` for `1 ≤ r ≤ 2^t`.

Proposition 2.14, for `0 ≤ r ≤ 2^t - 1`:

1. `two_pow_add_le_iota_snoc`: if `ι_k(m₁, …, m_k) ≥ 2^t + 2r` and `a ≥ 2^{t+k} + r + 1`, then
   `ι_{k+1}(m₁, …, m_k, a) ≥ 2^t + r`;
2. `two_pow_add_le_iota_snoc'`: the same if `ι_k(m₁, …, m_k) ≥ 2^{t+1} + r`;
3. `two_pow_add_le_iota`: if `mᵢ ≥ 2^{t+k-1} + r + 1` for all `i`, then `ι_k(m₁, …, m_k) ≥ 2^t + r`;
4. `two_mul_le_iota_two_mul`: if `ι_k(m₁, …, m_k) ≥ c`, then `ι_k(2m₁, …, 2m_k) ≥ 2c`; moreover
   `ι_k(2m₁, …, 2m_k)` is `2 ι_k(m₁, …, m_k)` or one more (`iota_two_mul_div_two`).

In the parts with `ι_{k+1}` the last variable is split off, so that `k` here is `k - 1` there.
-/

noncomputable section

open MvPolynomial Finset

namespace TopComb.MassAssignments

variable {k s r : ℕ} {j : ℕ}

/-! ### Two groups of variables -/

section Append

/-- The product of the nonzero sums of two families together: the product for the first family and
the products of the translates of the nonzero sums of the second family. -/
theorem nzProd_append {A : Type*} [CommRing A] (u : Fin s → A) (v : Fin r → A) :
    Dickson.nzProd (Fin.append u v) = Dickson.nzProd u *
      ∏ T ∈ univ.filter (fun T : Finset (Fin r) => T.Nonempty),
        ∏ S : Finset (Fin s), (∑ i ∈ S, u i + ∑ i ∈ T, v i) := by
  classical
  let e : Finset (Fin (s + r)) ≃ Finset (Fin s) × Finset (Fin r) :=
    finSumFinEquiv.symm.finsetCongr.trans Finset.sumEquiv.toEquiv
  have h1 : Dickson.nzProd (Fin.append u v) = ∏ p : Finset (Fin s) × Finset (Fin r),
      if p.1.Nonempty ∨ p.2.Nonempty then ∑ i ∈ p.1, u i + ∑ i ∈ p.2, v i else 1 := by
    rw [Dickson.nzProd, prod_filter]
    refine (Fintype.prod_equiv e.symm _ _ fun p => ?_).symm
    have he : e.symm p = (p.1.disjSum p.2).map finSumFinEquiv.toEmbedding := rfl
    rw [he]
    simp [sum_map, sum_disjSum, nonempty_iff_ne_empty, imp_iff_not_or]
  rw [h1, Fintype.prod_prod_type_right,
    ← prod_filter_mul_prod_filter_not univ (fun T : Finset (Fin r) => T.Nonempty), mul_comm]
  congr 1
  · have h2 : (univ.filter fun T : Finset (Fin r) => ¬ T.Nonempty) = {∅} := by
      ext T
      simp [not_nonempty_iff_eq_empty]
    rw [h2, prod_singleton, Dickson.nzProd, prod_filter]
    simp
  · refine prod_congr rfl fun T hT => prod_congr rfl fun S _ => ?_
    rw [ite_eq_left (Or.inr (mem_filter.1 hT).2)]

/-- A nonzero sum of variables is not zero. -/
theorem sum_X_ne_zero {σ R : Type*} [CommSemiring R] [Nontrivial R] {S : Finset σ}
    (hS : S.Nonempty) : ∑ i ∈ S, (X i : MvPolynomial σ R) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hS
  intro h
  have h1 := congrArg (fun P => P.coeff (Finsupp.single i 1)) h
  simp [coeff_X, Finsupp.single_left_inj, hi] at h1

/-- An exponent in the first group of variables, at the second group. -/
theorem mapDomain_castAdd_natAdd (a : Fin s →₀ ℕ) (i : Fin r) :
    a.mapDomain (Fin.castAdd r) (Fin.natAdd s i) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨l, hl⟩
    have := congrArg Fin.val hl
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega)

/-- An exponent in the second group of variables, at the first group. -/
theorem mapDomain_natAdd_castAdd (b : Fin r →₀ ℕ) (i : Fin s) :
    b.mapDomain (Fin.natAdd s) (Fin.castAdd r i) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨l, hl⟩
    have := congrArg Fin.val hl
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega)

/-- The coefficients of a product of polynomials in two disjoint sets of variables. -/
theorem coeff_rename_mul_rename {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin s) R)
    (g : MvPolynomial (Fin r) R) (a : Fin s →₀ ℕ) (b : Fin r →₀ ℕ) :
    (rename (Fin.castAdd r) f * rename (Fin.natAdd s) g).coeff
      (a.mapDomain (Fin.castAdd r) + b.mapDomain (Fin.natAdd s)) = f.coeff a * g.coeff b := by
  classical
  have hs := Fin.castAdd_injective s r
  have hr := Fin.natAdd_injective r s
  rw [coeff_mul, sum_eq_single (a.mapDomain (Fin.castAdd r), b.mapDomain (Fin.natAdd s)),
    coeff_rename_mapDomain _ hs, coeff_rename_mapDomain _ hr]
  · rintro ⟨c, d⟩ hcd hne
    rw [mem_antidiagonal] at hcd
    by_contra h
    obtain ⟨a', rfl, -⟩ := coeff_rename_ne_zero _ _ _ (left_ne_zero_of_mul h)
    obtain ⟨b', rfl, -⟩ := coeff_rename_ne_zero _ _ _ (right_ne_zero_of_mul h)
    have ha : a' = a := by
      ext i
      have := DFunLike.congr_fun hcd (Fin.castAdd r i)
      simpa [mapDomain_natAdd_castAdd, Finsupp.mapDomain_apply_of_injective hs] using this
    have hb : b' = b := by
      ext i
      have := DFunLike.congr_fun hcd (Fin.natAdd s i)
      simpa [mapDomain_castAdd_natAdd, Finsupp.mapDomain_apply_of_injective hr] using this
    exact hne (by rw [ha, hb])
  · exact fun h => (h (mem_antidiagonal.2 rfl)).elim

/-- Multiply the variables of the second group by a new variable `T` and leave those of the first
group as they are. -/
def scaleSecond (s r : ℕ) : MvPolynomial (Fin (s + r)) (ZMod 2) →ₐ[ZMod 2]
    Polynomial (MvPolynomial (Fin (s + r)) (ZMod 2)) :=
  aeval (Fin.append (fun i => Polynomial.C (X (Fin.castAdd r i)))
    fun i => Polynomial.C (X (Fin.natAdd s i)) * Polynomial.X)

/-- The part of `e_{s+r}` of highest degree in the second group of variables is
`e_s(x₁, …, x_s) · e_r(x_{s+1}, …, x_{s+r})^{2^s}`. -/
theorem leadingCoeff_scaleSecond (s r : ℕ) :
    (scaleSecond s r (Dickson.nonzeroForms (s + r))).leadingCoeff =
      rename (Fin.castAdd r) (Dickson.nonzeroForms s) *
        rename (Fin.natAdd s) (Dickson.nonzeroForms r) ^ 2 ^ s := by
  classical
  have h1 : scaleSecond s r (Dickson.nonzeroForms (s + r)) =
      Dickson.nzProd (Fin.append
        (fun i => Polynomial.C (X (Fin.castAdd r i) : MvPolynomial (Fin (s + r)) (ZMod 2)))
        fun i => Polynomial.C (X (Fin.natAdd s i)) * Polynomial.X) := by
    simp [scaleSecond, Dickson.nonzeroForms, Dickson.nzProd, map_prod, map_sum]
  have h2 : rename (Fin.castAdd r) (Dickson.nonzeroForms s) =
      Dickson.nzProd fun i => (X (Fin.castAdd r i) : MvPolynomial (Fin (s + r)) (ZMod 2)) := by
    simp [Dickson.nonzeroForms, Dickson.nzProd, map_prod, map_sum]
  have h3 : rename (Fin.natAdd s) (Dickson.nonzeroForms r) =
      Dickson.nzProd fun i => (X (Fin.natAdd s i) : MvPolynomial (Fin (s + r)) (ZMod 2)) := by
    simp [Dickson.nonzeroForms, Dickson.nzProd, map_prod, map_sum]
  rw [h1, h2, h3, nzProd_append, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_prod]
  congr 1
  · have h4 : (Dickson.nzProd fun i => Polynomial.C (X (Fin.castAdd r i) :
        MvPolynomial (Fin (s + r)) (ZMod 2))) =
        Polynomial.C (Dickson.nzProd fun i => X (Fin.castAdd r i)) := by
      simp [Dickson.nzProd, map_prod, map_sum]
    rw [h4, Polynomial.leadingCoeff_C]
  · rw [Dickson.nzProd, ← prod_pow]
    refine prod_congr rfl fun T hT => ?_
    have hT' : ∑ i ∈ T, (X (Fin.natAdd s i) : MvPolynomial (Fin (s + r)) (ZMod 2)) ≠ 0 := by
      have := sum_X_ne_zero (R := ZMod 2) ((mem_filter.1 hT).2.map (f := Fin.natAddEmb s))
      rwa [sum_map] at this
    rw [Polynomial.leadingCoeff_prod]
    rw [prod_congr rfl (g := fun _ => ∑ i ∈ T, X (Fin.natAdd s i)) fun S _ => ?_]
    · rw [prod_const, card_univ, Fintype.card_finset, Fintype.card_fin]
    · rw [← map_sum, ← sum_mul, ← map_sum, add_comm (Polynomial.C _),
        Polynomial.leadingCoeff_linear hT']

/-- Proposition 2.13 (4) for the condition `EulerPowNotMem`. The part of `e_{s+r}^j` of highest
degree in the second group of variables is `e_s^j e_r^{2^s j}`. -/
theorem EulerPowNotMem.append {m : Fin s → ℕ} {n : Fin r → ℕ} (h : EulerPowNotMem m j)
    (h' : EulerPowNotMem n (2 ^ s * j)) : EulerPowNotMem (Fin.append m n) j := by
  set I := Ideal.span (Set.range fun i =>
    (X i : MvPolynomial (Fin (s + r)) (ZMod 2)) ^ Fin.append m n i)
  intro hI
  -- the substitution carries the ideal into polynomials with coefficients in the ideal
  have h1 : I ≤ (I.map (Polynomial.C : _ →+* Polynomial _)).comap (scaleSecond s r) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hi : Polynomial.C ((X i : MvPolynomial (Fin (s + r)) (ZMod 2)) ^ Fin.append m n i) ∈
        I.map (Polynomial.C : _ →+* Polynomial _) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    change scaleSecond s r (X i ^ Fin.append m n i) ∈ I.map (Polynomial.C : _ →+* Polynomial _)
    rw [map_pow, scaleSecond, aeval_X]
    revert hi
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i
    · rwa [Fin.append_left, Fin.append_left, ← Polynomial.C_pow, ← Fin.append_left m n i]
    · rw [Fin.append_right, Fin.append_right, mul_pow, ← Polynomial.C_pow]
      rw [Fin.append_right] at hi
      exact Ideal.mul_mem_right _ _ hi
  have h2 := Ideal.mem_map_C_iff.1 (h1 hI)
    (scaleSecond s r (Dickson.nonzeroForms (s + r) ^ j)).natDegree
  change Polynomial.leadingCoeff _ ∈ I at h2
  rw [map_pow, Polynomial.leadingCoeff_pow, leadingCoeff_scaleSecond, mul_pow, ← pow_mul,
    ← map_pow, ← map_pow] at h2
  obtain ⟨a, ha, hac⟩ := eulerPowNotMem_iff_coeff.1 h
  obtain ⟨b, hb, hbc⟩ := eulerPowNotMem_iff_coeff.1 h'
  refine (not_mem_span_X_pow_iff_lt _ _).2 ⟨a.mapDomain (Fin.castAdd r) +
    b.mapDomain (Fin.natAdd s), fun i => ?_, ?_⟩ h2
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Finsupp.add_apply, mapDomain_natAdd_castAdd, add_zero,
        Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective s r)]
      exact ha i
    · rw [Fin.append_right, Finsupp.add_apply, mapDomain_castAdd_natAdd, zero_add,
        Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective r s)]
      exact hb i
  · rw [coeff_rename_mul_rename]
    exact mul_ne_zero hac hbc

end Append

/-! ### Two variables -/

/-- Proposition 2.13 (6) for the condition `EulerPowNotMem`: `e₂^c = (x₁x₂(x₁ + x₂))^c` is not in
the ideal `(x₁^{m₁}, x₂^{m₂})` if and only if some `i ≤ c` with `C(c, i)` odd satisfies
`2c - m₂ + 1 ≤ i ≤ m₁ - c - 1`. -/
theorem eulerPowNotMem_two_iff {c m₁ m₂ : ℕ} :
    EulerPowNotMem ![m₁, m₂] c ↔
      ∃ i ≤ c, Odd (c.choose i) ∧ 2 * c + 1 ≤ i + m₂ ∧ c + i + 1 ≤ m₁ := by
  classical
  have he : Dickson.nonzeroForms 2 = X 0 * X 1 * (X 0 + X 1) := by
    have : (univ.filter fun S : Finset (Fin 2) => S.Nonempty) = {{0}, {1}, {0, 1}} := by decide
    rw [Dickson.nonzeroForms_eq_prod, this, prod_insert (by decide), prod_insert (by decide),
      prod_singleton, sum_singleton, sum_singleton, sum_pair (by decide), mul_assoc]
  let v (i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (c + i) + Finsupp.single 1 (c + (c - i))
  have hv0 (i : ℕ) : v i 0 = c + i := by simp [v]
  have hv1 (i : ℕ) : v i 1 = c + (c - i) := by simp [v]
  have hp : Dickson.nonzeroForms 2 ^ c =
      ∑ i ∈ range (c + 1), monomial (v i) ((c.choose i : ℕ) : ZMod 2) := by
    rw [he, mul_pow, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (monomial (v i) ((c.choose i : ℕ) : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) =
        X 0 ^ (c + i) * X 1 ^ (c + (c - i)) * C ((c.choose i : ℕ) : ZMod 2) := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_apply,
        monomial_mul_monomial]
      simp [v]
    rw [h1, mul_pow, pow_add, pow_add, map_natCast]
    ring
  have hc (a : Fin 2 →₀ ℕ) : (Dickson.nonzeroForms 2 ^ c).coeff a =
      ∑ i ∈ range (c + 1), if v i = a then ((c.choose i : ℕ) : ZMod 2) else 0 := by
    rw [hp, coeff_sum]
    simp only [coeff_monomial]
  rw [eulerPowNotMem_iff_coeff]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [hc] at h
    obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero h
    have hia : v i = a := by
      by_contra hn
      exact h (ite_eq_right hn)
    rw [ite_eq_left hia] at h
    have hi' := mem_range.1 hi
    have h0 := ha 0
    have h1 := ha 1
    rw [← hia, hv0] at h0
    rw [← hia, hv1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨i, by omega, ZMod.natCast_ne_zero_iff_odd.1 h, by omega, by omega⟩
  · rintro ⟨i, hi, hodd, h1, h0⟩
    refine ⟨v i, fun l => ?_, ?_⟩
    · fin_cases l
      · change v i 0 < m₁
        rw [hv0]
        omega
      · change v i 1 < m₂
        rw [hv1]
        omega
    · rw [hc, sum_eq_single i]
      · rw [ite_eq_left rfl]
        exact ZMod.natCast_ne_zero_iff_odd.2 hodd
      · intro l _ hl
        refine ite_eq_right fun h => hl ?_
        have := DFunLike.congr_fun h 0
        rw [hv0, hv0] at this
        omega
      · exact fun h => (h (mem_range.2 (by omega))).elim

/-- Proposition 2.13 (7) for the condition `EulerPowNotMem`. -/
theorem eulerPowNotMem_two_two_pow_add {t r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ 2 ^ t) :
    EulerPowNotMem ![2 ^ t + 2 * r, 2 ^ (t + 1) + r] (2 ^ t + r - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  refine eulerPowNotMem_two_iff.2 ⟨q, by omega, ?_, by rw [pow_succ]; omega, by omega⟩
  have h := odd_intChoose_natCast_add_two_pow_mul 1 (show q < 2 ^ t by omega)
  rw [mul_one] at h
  have h1 : ((q : ℤ) + 2 ^ t) = ((q + 2 ^ t : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, Ring.choose_natCast, Int.odd_natCast] at h
  rwa [show 2 ^ t + (q + 1) - 1 = q + 2 ^ t by omega]

/-! ### Proposition 2.13 -/

section Numbers

variable {m : Fin k → ℕ} {a c t r : ℕ}

/-- **Proposition 2.13 (1)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: if `ι_k(m₁, …, m_k) ≥ c` and `a ≥ 2^k c + 1`, then `ι_{k+1}(m₁, …, m_k, a) ≥ c`. -/
theorem le_iota_snoc (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : c ≤ iota m) (ha : 2 ^ k * c + 1 ≤ a) :
    c ≤ iota (Fin.snoc m a : Fin (k + 1) → ℕ) :=
  (((eulerPowNotMem_iff_le_iota hk hm).2 h).snoc ha).le_iota k.succ_pos

/-- **Proposition 2.13 (2)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: if `mᵢ ≥ 2^{i-1} c + 1` for `1 ≤ i ≤ k`, then `ι_k(m₁, …, m_k) ≥ c`. The index begins
with `0` here. -/
theorem le_iota_of_two_pow_mul_lt (hk : 0 < k) (h : ∀ i : Fin k, 2 ^ (i : ℕ) * c + 1 ≤ m i) :
    c ≤ iota m :=
  (eulerPowNotMem_of_two_pow_mul_lt h).le_iota hk

/-- **Proposition 2.13 (3)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: `ι_k(c + 1, 2c + 1, 2²c + 1, …, 2^{k-1}c + 1) = c`. It holds also for `c = 0`. -/
theorem iota_two_pow_mul_add_one (hk : 0 < k) (c : ℕ) :
    iota (fun i : Fin k => 2 ^ (i : ℕ) * c + 1) = c := by
  refine le_antisymm ?_ (le_iota_of_two_pow_mul_lt hk fun _ => le_rfl)
  have h := mul_iota_add_le_sum (m := fun i : Fin k => 2 ^ (i : ℕ) * c + 1) hk
    fun _ => Nat.succ_pos _
  rw [sum_add_distrib, ← sum_mul, Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) k,
    Nat.geomSum_eq le_rfl k, sum_const, card_univ, Fintype.card_fin] at h
  have h2 : 0 < 2 ^ k - 1 := by
    have := Nat.pow_le_pow_right two_pos hk
    omega
  refine Nat.le_of_mul_le_mul_left ?_ h2
  simpa using h

/-- **Proposition 2.13 (4)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: if `ι_s(m₁, …, m_s) ≥ c` and `ι_r(n₁, …, n_r) ≥ 2^s c`, then
`ι_{s+r}(m₁, …, m_s, n₁, …, n_r) ≥ c`. In the notation there `s = k - r`. -/
theorem le_iota_append {s r : ℕ} {m : Fin s → ℕ} {n : Fin r → ℕ} (hs : 0 < s) (hr : 0 < r)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (h : c ≤ iota m) (h' : 2 ^ s * c ≤ iota n) :
    c ≤ iota (Fin.append m n) :=
  (((eulerPowNotMem_iff_le_iota hs hm).2 h).append
    ((eulerPowNotMem_iff_le_iota hr hn).2 h')).le_iota (by omega)

/-- **Proposition 2.13 (5)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: if `ι_k(m₁, …, m_k) ≥ 2c` and `a ≥ c + 1`, then `ι_{k+1}(m₁, …, m_k, a) ≥ c`. -/
theorem le_iota_snoc_of_two_mul_le (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : 2 * c ≤ iota m)
    (ha : c + 1 ≤ a) : c ≤ iota (Fin.snoc m a : Fin (k + 1) → ℕ) :=
  (((eulerPowNotMem_iff_le_iota hk hm).2 h).snoc_of_two_mul ha).le_iota k.succ_pos

/-- **Proposition 2.13 (6)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: for positive `m₁, m₂`, `c ≤ ι₂(m₁, m₂)` if and only if there is an integer `i` with
`0 ≤ i ≤ c`, `C(c, i)` odd and `2c - m₂ + 1 ≤ i ≤ m₁ - c - 1` (in the integers). -/
theorem le_iota_two_iff {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    c ≤ iota ![m₁, m₂] ↔ ∃ i : ℕ, i ≤ c ∧ Odd (c.choose i) ∧
      (2 * c - m₂ + 1 : ℤ) ≤ i ∧ (i : ℤ) ≤ m₁ - c - 1 := by
  have hm : ∀ i, 0 < ![m₁, m₂] i := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  rw [← eulerPowNotMem_iff_le_iota two_pos hm, eulerPowNotMem_two_iff]
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, h1, h2, by omega, by omega⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, h1, h2, by omega, by omega⟩

/-- **Proposition 2.13 (7)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: `ι₂(2^t + 2r, 2^{t+1} + r) ≥ 2^t + r - 1` for `1 ≤ r ≤ 2^t`. -/
theorem le_iota_two_two_pow_add (hr : 1 ≤ r) (hrt : r ≤ 2 ^ t) :
    2 ^ t + r - 1 ≤ iota ![2 ^ t + 2 * r, 2 ^ (t + 1) + r] :=
  (eulerPowNotMem_two_two_pow_add hr hrt).le_iota two_pos

/-! ### Proposition 2.14 -/

/-- **Proposition 2.14 (1)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: for `0 ≤ r ≤ 2^t - 1`, if `ι_k(m₁, …, m_k) ≥ 2^t + 2r` and `a ≥ 2^{t+k} + r + 1`, then
`ι_{k+1}(m₁, …, m_k, a) ≥ 2^t + r`. -/
theorem two_pow_add_le_iota_snoc (hk : 0 < k) (hm : ∀ i, 0 < m i) (hr : r < 2 ^ t)
    (h : 2 ^ t + 2 * r ≤ iota m) (ha : 2 ^ (t + k) + r + 1 ≤ a) :
    2 ^ t + r ≤ iota (Fin.snoc m a : Fin (k + 1) → ℕ) :=
  (((eulerPowNotMem_iff_le_iota hk hm).2 h).snoc_two_pow_add hr ha).le_iota k.succ_pos

/-- **Proposition 2.14 (2)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: for `0 ≤ r ≤ 2^t - 1`, if `ι_k(m₁, …, m_k) ≥ 2^{t+1} + r` and `a ≥ 2^{t+k} + r + 1`,
then `ι_{k+1}(m₁, …, m_k, a) ≥ 2^t + r`. -/
theorem two_pow_add_le_iota_snoc' (hk : 0 < k) (hm : ∀ i, 0 < m i) (hr : r < 2 ^ t)
    (h : 2 ^ (t + 1) + r ≤ iota m) (ha : 2 ^ (t + k) + r + 1 ≤ a) :
    2 ^ t + r ≤ iota (Fin.snoc m a : Fin (k + 1) → ℕ) :=
  two_pow_add_le_iota_snoc hk hm hr (by rw [pow_succ] at h; omega) ha

/-- **Proposition 2.14 (3)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: for `0 ≤ r ≤ 2^t - 1`, if `mᵢ ≥ 2^{t+k-1} + r + 1` for `1 ≤ i ≤ k`, then
`ι_k(m₁, …, m_k) ≥ 2^t + r`. -/
theorem two_pow_add_le_iota (hk : 0 < k) (hr : r < 2 ^ t)
    (h : ∀ i, 2 ^ (t + k - 1) + r + 1 ≤ m i) : 2 ^ t + r ≤ iota m :=
  (eulerPowNotMem_two_pow_add hr h).le_iota hk

/-- **Proposition 2.14 (4)** of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*: if `ι_k(m₁, …, m_k) ≥ c`, then `ι_k(2m₁, …, 2m_k) ≥ 2c`. -/
theorem two_mul_le_iota_two_mul (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : c ≤ iota m) :
    2 * c ≤ iota fun i => 2 * m i :=
  (eulerPowNotMem_two_mul_iff.2 ((eulerPowNotMem_iff_le_iota hk hm).2 h)).le_iota hk

/-- The number `ι_k(2m₁, …, 2m_k)` is `2 ι_k(m₁, …, m_k)` or `2 ι_k(m₁, …, m_k) + 1`. -/
theorem iota_two_mul_div_two (hk : 0 < k) (hm : ∀ i, 0 < m i) :
    (iota fun i => 2 * m i) / 2 = iota m := by
  have hm' : ∀ i, 0 < 2 * m i := fun i => by have := hm i; omega
  have h (c : ℕ) : 2 * c ≤ (iota fun i => 2 * m i) ↔ c ≤ iota m := by
    rw [← eulerPowNotMem_iff_le_iota hk hm, ← eulerPowNotMem_two_mul_iff,
      eulerPowNotMem_iff_le_iota hk hm']
  have h1 := h (iota m)
  have h2 := h ((iota fun i => 2 * m i) / 2)
  omega

/-- For one variable `ι₁(m) = m - 1`. -/
theorem iota_one {m : Fin 1 → ℕ} (hm : 0 < m 0) : iota m = m 0 - 1 := by
  have h1 := mul_iota_add_le_sum (m := m) one_pos fun i => by rwa [Subsingleton.elim i 0]
  have h2 : m 0 - 1 ≤ iota m := le_iota_of_two_pow_mul_lt one_pos fun i => by
    rw [Subsingleton.elim i 0]
    simp only [Fin.val_zero, pow_zero, one_mul]
    omega
  rw [Fin.sum_univ_one] at h1
  omega

end Numbers

end TopComb.MassAssignments
