module

public import TopComb.Index.Products.Ramos
public import TopComb.Index.Products.Stiefel
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-!
# Borsuk–Ulam theorems for Stiefel manifolds

Theorems 1.1, 3.1 and 3.3, Lemma 3.2 and Example 3.4 of arXiv:1902.00935. The parity
conditions use the coefficient invariant `TopComb.Products.ramosParity`. A two-element
character corresponds to one orthogonality equation between the vectors of a frame.
-/

noncomputable section

open Finset MvPolynomial TopComb TopComb.Products

namespace StiefelBU

/-- The pairs of distinct coordinates in increasing order. -/
abbrev PairIndex (k : ℕ) := Σ i : Fin k, ↥(Ioi i)

/-- The character of the orthogonality equation indexed by a pair of frame vectors. -/
def pairChars (k : ℕ) (p : PairIndex k) : Finset (Fin k) := {p.1, p.2.1}

theorem prod_pairChars (k : ℕ) :
    (∏ p : PairIndex k, ∑ i ∈ pairChars k p,
      (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) = pairProd k := by
  classical
  rw [pairProd, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_coe_sort (Ioi i)]
  refine prod_congr rfl fun j _ => ?_
  exact sum_pair (ne_of_lt (mem_Ioi.mp j.2))

theorem prod_sum_pairChars {k : ℕ} {ι : Type*} [Fintype ι]
    (χ : ι → Finset (Fin k)) :
    (∏ p : ι ⊕ PairIndex k, ∑ i ∈ Sum.elim χ (pairChars k) p,
      (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) =
      (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) * pairProd k := by
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_pairChars]

/-- The coefficient selected by reversing the order of the sphere factors in Lemma 3.2. -/
private theorem coeff_pairProd_rev (k : ℕ) :
    (pairProd k).coeff (Finsupp.equivFunOnFinite.symm fun i : Fin k => (i.rev : ℕ)) = 1 := by
  classical
  rw [pairProd_eq_det, Matrix.det_apply, coeff_sum, Finset.sum_eq_single Fin.revPerm]
  · have hp : ∏ i : Fin k,
        Matrix.vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2))
          (Fin.revPerm i) i = ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^
            (i.rev : ℕ) :=
      Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [Matrix.vandermonde_apply]
    rw [Units.smul_def, hp, TopComb.prod_X_pow_eq_monomial, coeff_smul, coeff_monomial]
    simp only [↓reduceIte]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k))) with h | h <;>
      simp [h, CharTwo.neg_eq]
  · intro σ _ hσ
    have hp : ∏ i,
        Matrix.vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2)) (σ i) i =
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ ((σ.symm i : Fin k) : ℕ) :=
      Fintype.prod_equiv σ _ _ fun i => by simp [Matrix.vandermonde_apply]
    rw [Units.smul_def, hp, TopComb.prod_X_pow_eq_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    swap
    · exact smul_zero _
    exfalso
    apply hσ
    have h' := Finsupp.equivFunOnFinite.symm.injective h
    refine Equiv.ext fun i => ?_
    have hi : (σ.symm (σ i) : ℕ) = (σ i).rev := congrFun h' (σ i)
    simp only [Equiv.symm_apply_apply] at hi
    have := congrArg Fin.rev (Fin.ext hi)
    simpa using this.symm
  · simp

/-- Lemma 3.2 of arXiv:1902.00935: the parity of all two-element characters on
`S^{k-1} × S^{k-2} × ⋯ × S⁰` is one. -/
theorem lemma_3_2 (k : ℕ) :
    ramosParity (fun i : Fin k => k - (i + 1)) (pairChars k) = 1 := by
  unfold ramosParity
  rw [prod_pairChars]
  exact coeff_pairProd_rev k

/-- Theorem 1.1 of arXiv:1902.00935. The generator indexed by `i` negates the `i`-th
frame vector and the summand of dimension `n - (i + 1)`. -/
theorem theorem_1_1 {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (n - (j + 1))) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel hk F hF heq

/-- Theorem 3.1 of arXiv:1902.00935, the Fadell–Husseini theorem: an equivariant map
from `V_{n,k}` to `k` coordinate characters, each repeated `n-k` times, has a zero. -/
theorem theorem_3_1 {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → Fin k × Fin (n - k) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel_fadellHusseini hk F hF heq

/-- The coefficient criterion of Theorem 3.3 of arXiv:1902.00935, without a restriction on
the target dimension. -/
theorem theorem_3_3_of_parity {k m : ℕ} {ι : Type*} [Fintype ι]
    (χ : ι → Finset (Fin k))
    (hr : ramosParity (fun _ => m) (Sum.elim χ (pairChars k)) = 1)
    (F : Z2.Stiefel k (m + 1) → ι → ℝ) (hF : Continuous F)
    (heq : ∀ f i j, F (f.negAt i) j = (if i ∈ χ j then -1 else 1) * F f j) :
    ∃ f, F f = 0 := by
  apply exists_zero_stiefel_of_not_mem_span χ ?_ F hF heq
  rw [not_mem_span_X_pow_iff]
  refine ⟨Finsupp.equivFunOnFinite.symm fun _ => m, fun _ => le_rfl, ?_⟩
  have hp := hr
  unfold ramosParity at hp
  rw [prod_sum_pairChars] at hp
  rw [hp]
  exact one_ne_zero

/-- Theorem 3.3 of arXiv:1902.00935, with the paper's target dimension and the algebraic
coefficient form of the parity condition. The ambient dimension is written as `m + 1`. -/
theorem theorem_3_3 {k m N : ℕ} (_hk : k ≤ m + 1)
    (_hdim : N + k.choose 2 = k * m) (χ : Fin N → Finset (Fin k))
    (hr : ramosParity (fun _ => m) (Sum.elim χ (pairChars k)) = 1)
    (F : Z2.Stiefel k (m + 1) → Fin N → ℝ) (hF : Continuous F)
    (heq : ∀ f i j, F (f.negAt i) j = (if i ∈ χ j then -1 else 1) * F f j) :
    ∃ f, F f = 0 :=
  theorem_3_3_of_parity χ hr F hF heq

/-- Theorem 1.1 of arXiv:1902.00935, deduced from its parity criterion by shifting
the monomial exponents of the Vandermonde product. -/
theorem theorem_1_1_via_3_3 {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (n - (j + 1))) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 := by
  classical
  cases n with
  | zero => exact theorem_1_1 hk F hF heq
  | succ m =>
    apply theorem_3_3_of_parity (fun p => {p.1}) ?_ F hF
      (fun f i p => by simpa only [mem_singleton] using heq f i p)
    unfold ramosParity
    rw [prod_sum_pairChars, Fintype.prod_sigma]
    simp only [sum_singleton, prod_const, card_univ, Fintype.card_fin]
    rw [mul_comm, TopComb.prod_X_pow_eq_monomial, coeff_mul_monomial']
    have hle : (Finsupp.equivFunOnFinite.symm fun j : Fin k => m + 1 - (j + 1)) ≤
        Finsupp.equivFunOnFinite.symm (fun _ : Fin k => m) := by
      intro i
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      omega
    rw [ite_eq_left hle, mul_one]
    have hsub : (Finsupp.equivFunOnFinite.symm fun _ : Fin k => m) -
        (Finsupp.equivFunOnFinite.symm fun j : Fin k => m + 1 - (j + 1)) =
        Finsupp.equivFunOnFinite.symm (fun i : Fin k => (i : ℕ)) := by
      ext i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm]
      have := i.isLt
      omega
    rw [hsub, coeff_pairProd]

private theorem pairProd_two : pairProd 2 =
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  have h : Ioi (1 : Fin 2) = ∅ := by
    ext j
    fin_cases j <;> simp
  norm_num [pairProd, Fin.prod_univ_two, h]

/-- Example 3.4 of arXiv:1902.00935: if `n-1` is a power of two, every map
`V_{n,2} → V_{ε₁+ε₂}^{2n-4}` equivariant for the two independent sign changes has a zero. -/
theorem example_3_4 {n t : ℕ} (hn : n - 1 = 2 ^ t)
    (F : Z2.Stiefel 2 n → Fin (2 * n - 4) → ℝ) (hF : Continuous F)
    (heq : ∀ f i j, F (f.negAt i) j = -F f j) : ∃ f, F f = 0 := by
  classical
  have hpow : 0 < 2 ^ t := Nat.two_pow_pos t
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : m = 2 ^ t := by simpa using hn
  apply exists_zero_stiefel_of_not_mem_span (fun _ : Fin (2 * (m + 1) - 4) => univ) ?_ F hF
    (fun f i j => by simpa using heq f i j)
  rw [not_mem_span_X_pow_iff]
  refine ⟨Finsupp.equivFunOnFinite.symm ![m, m - 1], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp only [Fin.sum_univ_two, prod_const, card_univ, Fintype.card_fin, pairProd_two]
    rw [← pow_succ]
    have he : 2 * (m + 1) - 4 + 1 = m + (m - 1) := by omega
    rw [he, coeff_add_pow]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, HasAntidiagonal.mem_antidiagonal, ↓reduceIte]
    rw [Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
    apply DisjointBits.odd_choose
    apply DisjointBits.symm
    apply disjointBits_of_lt_pow_dvd (k := t)
    · omega
    · rw [hm]

end StiefelBU
