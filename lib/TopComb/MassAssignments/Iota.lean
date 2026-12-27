module

public import TopComb.Combinatorics.MLVZ
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.FieldTheory.Finite.Polynomial

@[expose] public section

/-!
# The numbers `ι_k(m₁, …, m_k)`

Let `e_k ∈ 𝔽₂[x₁, …, x_k]` be the product of the `2^k - 1` nonzero linear forms
(`Dickson.nonzeroForms k`). For positive integers `m₁, …, m_k` the number `ι_k(m₁, …, m_k)` is the
largest `j` such that `e_k^j` is not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`. These numbers are
introduced in P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30
(2025), 41–104 (arXiv:2303.01085), where they give equipartitions of mass assignments by `k`
hyperplanes.

* `EulerPowNotMem m j`: the power `e_k^j` is not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`;
* `iota m`: the number `ι_k(m₁, …, m_k)`, with `eulerPowNotMem_iff_le_iota`: for `k ≥ 1` and
  positive `m₁, …, m_k` the first condition is `j ≤ ι_k(m₁, …, m_k)`;
* `eulerPowNotMem_comp_perm`: the order of the `mᵢ` does not matter;
* the steps from `k` to `k + 1` variables, by the coefficients of `e_{k+1}^j` as a polynomial in one
  variable: `eulerPowNotMem_cons_iff`, `EulerPowNotMem.snoc`, `EulerPowNotMem.snoc_of_two_mul`,
  `EulerPowNotMem.snoc_two_pow_add`;
* `eulerPowNotMem_two_pow_add`, `eulerPowNotMem_two_mul_iff`: parts (3) and (4) of Proposition 2.14.

The condition `EulerPowNotMem` makes sense for all `k ≥ 0` and all `mᵢ ≥ 0`. For `k = 0` or if some
`mᵢ` is zero the maximum does not exist, and the value of `iota` has no meaning. The statements of
Propositions 2.13 and 2.14 for the numbers `ι_k` are in `MassAssignments/IotaNumbers.lean`.
-/

noncomputable section

open MvPolynomial Finset

namespace TopComb.MassAssignments

/-! ### Definitions -/

/-- The power `e_k^j` of the product `e_k` of all nonzero linear forms in `k` variables over `𝔽₂` is
not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`. -/
def EulerPowNotMem {k : ℕ} (m : Fin k → ℕ) (j : ℕ) : Prop :=
  Dickson.nonzeroForms k ^ j ∉
    Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin k) (ZMod 2)) ^ m i)

/-- **The number `ι_k(m₁, …, m_k)`**: the largest `j` such that `e_k^j` is not in the ideal
`(x₁^{m₁}, …, x_k^{m_k})`, for `k ≥ 1` and positive `mᵢ`. -/
def iota {k : ℕ} (m : Fin k → ℕ) : ℕ := sSup {j | EulerPowNotMem m j}

/-- A polynomial is not in the ideal `(xᵢ^{mᵢ})` if and only if it has a nonzero coefficient at an
exponent `a` with `aᵢ < mᵢ` for all `i`. -/
theorem not_mem_span_X_pow_iff_lt {σ R : Type*} [CommSemiring R] (m : σ → ℕ)
    (P : MvPolynomial σ R) :
    P ∉ Ideal.span (Set.range fun i => (X i : MvPolynomial σ R) ^ m i) ↔
      ∃ a : σ →₀ ℕ, (∀ i, a i < m i) ∧ P.coeff a ≠ 0 := by
  have hr : (Set.range fun i => (X i : MvPolynomial σ R) ^ m i) =
      (fun s => monomial s (1 : R)) '' Set.range fun i => Finsupp.single i (m i) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [X_pow_eq_monomial]
  rw [hr, mem_ideal_span_monomial_image]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, not_forall, not_exists,
    not_le, mem_support_iff, exists_prop]
  exact exists_congr fun a => and_comm

variable {k : ℕ} {m m' : Fin k → ℕ} {i j : ℕ}

/-- The condition in terms of the coefficients of `e_k^j`. -/
theorem eulerPowNotMem_iff_coeff :
    EulerPowNotMem m j ↔
      ∃ a : Fin k →₀ ℕ, (∀ i, a i < m i) ∧ (Dickson.nonzeroForms k ^ j).coeff a ≠ 0 :=
  not_mem_span_X_pow_iff_lt m _

/-- The condition for `j` implies the condition for smaller numbers. -/
theorem EulerPowNotMem.anti (h : EulerPowNotMem m j) (hij : i ≤ j) : EulerPowNotMem m i :=
  fun hi => h (Ideal.mem_of_dvd _ (pow_dvd_pow _ hij) hi)

/-- The condition for `m` implies the condition for larger exponents. -/
theorem EulerPowNotMem.mono (h : EulerPowNotMem m j) (hm : ∀ i, m i ≤ m' i) :
    EulerPowNotMem m' j := by
  obtain ⟨a, ha, hc⟩ := eulerPowNotMem_iff_coeff.1 h
  exact eulerPowNotMem_iff_coeff.2 ⟨a, fun i => (ha i).trans_le (hm i), hc⟩

/-- For `j = 0` the condition says that all `mᵢ` are positive. -/
theorem eulerPowNotMem_zero_iff : EulerPowNotMem m 0 ↔ ∀ i, 0 < m i := by
  rw [eulerPowNotMem_iff_coeff]
  constructor
  · rintro ⟨a, ha, -⟩ i
    exact (Nat.zero_le _).trans_lt (ha i)
  · exact fun h => ⟨0, h, by simp⟩

/-- The `mᵢ` are positive if some power of `e_k` is not in the ideal. -/
theorem EulerPowNotMem.pos (h : EulerPowNotMem m j) (i : Fin k) : 0 < m i :=
  eulerPowNotMem_zero_iff.1 (h.anti (Nat.zero_le j)) i

/-- With no variables the condition always holds. -/
theorem eulerPowNotMem_fin_zero (m : Fin 0 → ℕ) (j : ℕ) : EulerPowNotMem m j :=
  eulerPowNotMem_iff_coeff.2 ⟨0, fun i => i.elim0, by simp [Dickson.nonzeroForms_zero]⟩

/-- If all `mᵢ` are equal to `d + 1`, the condition is the parity condition
`Dickson.AdmissibleOdd k j d`. -/
theorem eulerPowNotMem_const_iff {d : ℕ} :
    EulerPowNotMem (fun _ : Fin k => d + 1) j ↔ Dickson.AdmissibleOdd k j d := by
  have h2 : ∀ c : ZMod 2, c = 1 ↔ c ≠ 0 := by decide
  simp only [eulerPowNotMem_iff_coeff, Dickson.AdmissibleOdd, h2, Nat.lt_succ_iff]

/-! ### Degrees -/

/-- The product of the nonzero linear forms is homogeneous of degree `2^k - 1`. -/
theorem isHomogeneous_nonzeroForms (k : ℕ) :
    (Dickson.nonzeroForms k).IsHomogeneous (2 ^ k - 1) := by
  classical
  have h := IsHomogeneous.prod (univ.filter fun S : Finset (Fin k) => S.Nonempty)
    (fun S => ∑ i ∈ S, (X i : MvPolynomial (Fin k) (ZMod 2))) (fun _ => 1)
    fun S _ => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ i
  have hc : ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.Nonempty), 1 = 2 ^ k - 1 := by
    rw [← card_eq_sum_ones]
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin k))))
      (fun S => S.Nonempty)
    have h2 : (univ.filter fun S : Finset (Fin k) => ¬ S.Nonempty) = {∅} := by
      ext S
      simp [not_nonempty_iff_eq_empty]
    rw [h2, card_singleton, card_univ, Fintype.card_finset, Fintype.card_fin] at h1
    omega
  rwa [hc] at h

/-- **The bound by the degree.** If `e_k^j` is not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`, then
`(2^k - 1) j + k ≤ m₁ + ⋯ + m_k`. -/
theorem EulerPowNotMem.mul_add_le_sum (h : EulerPowNotMem m j) :
    (2 ^ k - 1) * j + k ≤ ∑ i, m i := by
  obtain ⟨a, ha, hc⟩ := eulerPowNotMem_iff_coeff.1 h
  have h1 := (isHomogeneous_nonzeroForms k).pow j hc
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun _ => by simp] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  have h2 : ∑ i, (a i + 1) ≤ ∑ i, m i := sum_le_sum fun i _ => ha i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, h1] at h2
  exact h2

/-- For `k ≥ 1` the numbers `j` with `EulerPowNotMem m j` are bounded. -/
theorem bddAbove_eulerPowNotMem (hk : 0 < k) (m : Fin k → ℕ) :
    BddAbove {j | EulerPowNotMem m j} := by
  refine ⟨∑ i, m i, fun j hj => ?_⟩
  have h1 := EulerPowNotMem.mul_add_le_sum hj
  have h2 : 1 ≤ 2 ^ k - 1 := by
    have := Nat.pow_le_pow_right two_pos hk
    omega
  have h3 := Nat.mul_le_mul_right j h2
  omega

/-- **The number `ι_k(m₁, …, m_k)` and the powers of `e_k`.** For `k ≥ 1` and positive `mᵢ` the
power `e_k^j` is not in the ideal `(x₁^{m₁}, …, x_k^{m_k})` if and only if `j ≤ ι_k(m₁, …, m_k)`. -/
theorem eulerPowNotMem_iff_le_iota (hk : 0 < k) (hm : ∀ i, 0 < m i) :
    EulerPowNotMem m j ↔ j ≤ iota m := by
  have hb := bddAbove_eulerPowNotMem hk m
  refine ⟨fun h => le_csSup hb h, fun h => ?_⟩
  exact EulerPowNotMem.anti (Nat.sSup_mem ⟨0, eulerPowNotMem_zero_iff.2 hm⟩ hb) h

/-- For `k ≥ 1`, a power of `e_k` that is not in the ideal has exponent at most `ι_k`. -/
theorem EulerPowNotMem.le_iota (h : EulerPowNotMem m j) (hk : 0 < k) : j ≤ iota m :=
  (eulerPowNotMem_iff_le_iota hk h.pos).1 h

/-- The number `ι_k(m₁, …, m_k)` is a maximum, for `k ≥ 1` and positive `mᵢ`. -/
theorem isGreatest_iota (hk : 0 < k) (hm : ∀ i, 0 < m i) :
    IsGreatest {j | EulerPowNotMem m j} (iota m) :=
  ⟨(eulerPowNotMem_iff_le_iota hk hm).2 le_rfl, fun _ h => h.le_iota hk⟩

/-- The degree bound `(2^k - 1) ι_k(m₁, …, m_k) + k ≤ m₁ + ⋯ + m_k` for `k ≥ 1`, `mᵢ ≥ 1`. -/
theorem mul_iota_add_le_sum (hk : 0 < k) (hm : ∀ i, 0 < m i) :
    (2 ^ k - 1) * iota m + k ≤ ∑ i, m i :=
  ((eulerPowNotMem_iff_le_iota hk hm).2 le_rfl).mul_add_le_sum

/-! ### Permutations -/

/-- The product of the nonzero sums of a family does not depend on the order. -/
theorem nzProd_comp_perm {A : Type*} [CommRing A] (v : Fin k → A) (σ : Equiv.Perm (Fin k)) :
    Dickson.nzProd (v ∘ σ) = Dickson.nzProd v := by
  classical
  simp only [Dickson.nzProd, prod_filter]
  refine Fintype.prod_equiv σ.finsetCongr _ _ fun S => ?_
  simp [Equiv.finsetCongr_apply, sum_map]

theorem EulerPowNotMem.comp_perm (h : EulerPowNotMem m j) (σ : Equiv.Perm (Fin k)) :
    EulerPowNotMem (m ∘ σ) j := by
  obtain ⟨a, ha, hc⟩ := eulerPowNotMem_iff_coeff.1 h
  refine eulerPowNotMem_iff_coeff.2 ⟨a.mapDomain σ.symm, fun i => ?_, ?_⟩
  · have h1 := Finsupp.mapDomain_apply_of_injective σ.symm.injective a (σ i)
    rw [Equiv.symm_apply_apply] at h1
    rw [h1]
    exact ha (σ i)
  · have h1 : rename σ.symm (Dickson.nonzeroForms k ^ j) = Dickson.nonzeroForms k ^ j := by
      rw [map_pow]
      congr 1
      conv_rhs => rw [Dickson.nonzeroForms, ← nzProd_comp_perm _ σ.symm]
      simp [Dickson.nonzeroForms, Dickson.nzProd, map_prod, map_sum]
    rwa [← h1, coeff_rename_mapDomain _ σ.symm.injective]

/-- The order of the exponents `mᵢ` does not matter. -/
theorem eulerPowNotMem_comp_perm (σ : Equiv.Perm (Fin k)) :
    EulerPowNotMem (m ∘ σ) j ↔ EulerPowNotMem m j := by
  refine ⟨fun h => ?_, fun h => h.comp_perm σ⟩
  have := h.comp_perm σ.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

/-- The number `ι_k(m₁, …, m_k)` does not depend on the order of the `mᵢ`. -/
theorem iota_comp_perm (m : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) : iota (m ∘ σ) = iota m := by
  simp only [iota, eulerPowNotMem_comp_perm]

theorem eulerPowNotMem_snoc_iff_cons {a : ℕ} :
    EulerPowNotMem (Fin.snoc m a : Fin (k + 1) → ℕ) j ↔
      EulerPowNotMem (Fin.cons a m : Fin (k + 1) → ℕ) j := by
  rw [Fin.snoc_eq_cons_rotate]
  exact eulerPowNotMem_comp_perm (finRotate (k + 1))

/-! ### Splitting off one variable -/

/-- The condition for `k + 1` variables: some coefficient at `x^N`, `N < a`, of `e_{k+1}^j`, as a
polynomial in one variable `x`, is not in the ideal of the other variables. These coefficients are
the products of `e_k^j` and the coefficients of the `j`-th power of the additive polynomial
`L_k(x) = ∏_S (x + ∑_{i ∈ S} xᵢ)`. -/
theorem eulerPowNotMem_cons_iff {a : ℕ} :
    EulerPowNotMem (Fin.cons a m : Fin (k + 1) → ℕ) j ↔
      ∃ N < a, Dickson.nonzeroForms k ^ j * (Dickson.linForms k ^ j).coeff N ∉
        Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin k) (ZMod 2)) ^ m i) := by
  have key (N : ℕ) (b : Fin k →₀ ℕ) : (Dickson.nonzeroForms (k + 1) ^ j).coeff (b.cons N) =
      (Dickson.nonzeroForms k ^ j * (Dickson.linForms k ^ j).coeff N).coeff b := by
    rw [← finSuccEquiv_coeff_coeff, map_pow, Dickson.finSuccEquiv_nonzeroForms, mul_pow,
      ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  simp only [not_mem_span_X_pow_iff_lt, eulerPowNotMem_iff_coeff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c 0, by simpa using hc 0, c.tail, fun i => by
      simpa [Finsupp.tail_apply] using hc i.succ, ?_⟩
    rwa [← key, Finsupp.cons_tail]
  · rintro ⟨N, hN, b, hb, h⟩
    refine ⟨b.cons N, fun i => ?_, by rwa [key]⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hN
    · simpa using hb i

/-- A coefficient that is a power of `e_k` carries the condition from `k` to `k + 1` variables. -/
theorem EulerPowNotMem.snoc_of_coeff {a N n : ℕ}
    (hc : Dickson.nonzeroForms k ^ j * (Dickson.linForms k ^ j).coeff N =
      Dickson.nonzeroForms k ^ n)
    (h : EulerPowNotMem m n) (hN : N < a) :
    EulerPowNotMem (Fin.snoc m a : Fin (k + 1) → ℕ) j :=
  eulerPowNotMem_snoc_iff_cons.2 (eulerPowNotMem_cons_iff.2 ⟨N, hN, by rwa [hc]⟩)

/-- Proposition 2.13 (1) for the condition: the coefficient of `x^{2^k j}` in `e_{k+1}^j` is
`e_k^j`. -/
theorem EulerPowNotMem.snoc {a : ℕ} (h : EulerPowNotMem m j) (ha : 2 ^ k * j < a) :
    EulerPowNotMem (Fin.snoc m a : Fin (k + 1) → ℕ) j := by
  refine h.snoc_of_coeff (N := 2 ^ k * j) ?_ ha
  have h1 : (Dickson.linForms k ^ j).coeff (2 ^ k * j) = 1 := by
    rw [mul_comm, Polynomial.coeff_pow_of_natDegree_le (p := Dickson.linForms k)
      (Dickson.natDegree_linPoly_le _), Dickson.coeff_linForms_two_pow_self, one_pow]
  rw [h1, mul_one]

/-- Proposition 2.13 (5) for the condition: the coefficient of `x^j` in `e_{k+1}^j` is
`e_k^{2j}`. -/
theorem EulerPowNotMem.snoc_of_two_mul {a : ℕ} (h : EulerPowNotMem m (2 * j)) (ha : j < a) :
    EulerPowNotMem (Fin.snoc m a : Fin (k + 1) → ℕ) j := by
  refine h.snoc_of_coeff (N := j) ?_ ha
  rw [Dickson.linForms, Dickson.coeff_linPoly_pow_self, ← Dickson.nonzeroForms, ← pow_add, two_mul]

/-- Proposition 2.14 (1) for the condition: for `r < 2^t` the coefficient of `x^{2^{t+k}+r}` in
`e_{k+1}^{2^t+r}` is `e_k^{2^t+2r}`. -/
theorem EulerPowNotMem.snoc_two_pow_add {a t r : ℕ} (hr : r < 2 ^ t)
    (h : EulerPowNotMem m (2 ^ t + 2 * r)) (ha : 2 ^ (t + k) + r < a) :
    EulerPowNotMem (Fin.snoc m a : Fin (k + 1) → ℕ) (2 ^ t + r) := by
  refine h.snoc_of_coeff (N := 2 ^ (t + k) + r) ?_ ha
  rw [Dickson.coeff_linForms_pow hr, ← pow_add]
  congr 1
  ring

/-- Proposition 2.13 (2) for the condition: if `mᵢ > 2^{i-1} j` for `i = 1, …, k`, then `e_k^j` is
not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`. The index `i` begins with `0` here. -/
theorem eulerPowNotMem_of_two_pow_mul_lt (h : ∀ i : Fin k, 2 ^ (i : ℕ) * j < m i) :
    EulerPowNotMem m j := by
  induction k with
  | zero => exact eulerPowNotMem_fin_zero _ _
  | succ k ih =>
    rw [← Fin.snoc_init_self m]
    exact (ih fun i => by simpa [Fin.init] using h i.castSucc).snoc (by simpa using h (Fin.last k))

/-- Proposition 2.14 (3) for the condition: if `r < 2^t` and `mᵢ ≥ 2^{t+k-1} + r + 1` for all `i`,
then `e_k^{2^t+r}` is not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`. For equal `mᵢ` this is the parity
lemma `Dickson.admissibleOdd_mlvz` of P. Mani-Levitska, S. Vrećica and R. Živaljević. -/
theorem eulerPowNotMem_two_pow_add {t r : ℕ} (hr : r < 2 ^ t)
    (h : ∀ i, 2 ^ (t + k - 1) + r + 1 ≤ m i) : EulerPowNotMem m (2 ^ t + r) :=
  (eulerPowNotMem_const_iff.2 (Dickson.admissibleOdd_mlvz hr)).mono h

/-! ### Proposition 2.14 (4): doubling -/

/-- **Doubling.** `e_k^{2j}` is in the ideal `(x₁^{2m₁}, …, x_k^{2m_k})` if and only if `e_k^j` is
in the ideal `(x₁^{m₁}, …, x_k^{m_k})`, because squaring is additive in characteristic two. -/
theorem eulerPowNotMem_two_mul_iff :
    EulerPowNotMem (fun i => 2 * m i) (2 * j) ↔ EulerPowNotMem m j := by
  have hsq : Dickson.nonzeroForms k ^ (2 * j) = expand 2 (Dickson.nonzeroForms k ^ j) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [mul_comm, pow_mul, expand_zmod]
  simp only [eulerPowNotMem_iff_coeff, hsq]
  constructor
  · rintro ⟨a, ha, h⟩
    have hd : ∀ i, 2 ∣ a i := fun i => by
      by_contra hi
      exact h (coeff_expand_of_not_dvd _ hi)
    refine ⟨a.mapRange (· / 2) (by simp), fun i => ?_, ?_⟩
    · have := ha i
      simp only [Finsupp.mapRange_apply]
      omega
    · have h1 : a = 2 • a.mapRange (· / 2) (by simp) := by
        ext i
        have := hd i
        simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
        omega
      rwa [h1, coeff_expand_smul 2 two_ne_zero] at h
  · rintro ⟨a, ha, h⟩
    refine ⟨2 • a, fun i => ?_, by rwa [coeff_expand_smul 2 two_ne_zero]⟩
    have := ha i
    simp only [Finsupp.smul_apply, smul_eq_mul]
    omega

end TopComb.MassAssignments
