module

public import TopComb.SimonProductTverberg.Basic
public import TopComb.MassAssignments.Iota
public import TopComb.Combinatorics.Binary
public import TopComb.Index.Products.Ramos

@[expose] public section

/-!
# Binary rectangular Tverberg families: admissible dimensions

Simon, arXiv:2608.02979v2. Theorems 1.3 and 1.4 for singleton blocks and p = 2,
Theorems 5.2(a) and 1.5(a).
-/

noncomputable section

open Finset MvPolynomial TopComb.MassAssignments TopComb.Products

namespace TopComb.SimonProductTverberg

/-- The dimension condition underlying the binary case. -/
abbrev BinaryCriterion {k : ℕ} (m : Fin k → ℕ) (d : ℕ) : Prop :=
  EulerPowNotMem (fun i => m i + 1) d

theorem BinaryCriterion.admissible {k d : ℕ} {m : Fin k → ℕ}
    (h : BinaryCriterion m d) :
    Admissible (fun _ => ZMod 2) d (fun i => m i + 1) :=
  admissible_binary_of_not_mem h

/-- Theorem 1.3 when p = 2 and all blocks are singletons, including arbitrary permutations
of the factor dimensions. -/
theorem criterion_geometric {k : ℕ} (d : ℕ) (σ : Equiv.Perm (Fin k)) :
    BinaryCriterion (fun i => d * 2 ^ (σ i : ℕ)) d := by
  have h : EulerPowNotMem (fun i : Fin k => d * 2 ^ (i : ℕ) + 1) d :=
    eulerPowNotMem_of_two_pow_mul_lt (fun i => by
      rw [mul_comm (2 ^ (i : ℕ)) d]
      exact Nat.lt_succ_self _)
  exact h.comp_perm σ

theorem admissible_geometric {k : ℕ} (d : ℕ) (σ : Equiv.Perm (Fin k)) :
    Admissible (fun _ => ZMod 2) d (fun i => d * 2 ^ (σ i : ℕ) + 1) :=
  (criterion_geometric d σ).admissible

/-- The recursively specified list of exponents from Theorem 1.4, in decreasing-index
order as in the paper. At each step write d = 2^s + t with t < 2^s, take
the first exponent 2^(s+k) + t, and recurse with 2^s + 2t. -/
inductive RecursiveWeights : (k : ℕ) → ℕ → (Fin k → ℕ) → Prop
  | nil (d : ℕ) : RecursiveWeights 0 d Fin.elim0
  | cons {k s t : ℕ} {u : Fin k → ℕ} (ht : t < 2 ^ s)
      (hu : RecursiveWeights k (2 ^ s + 2 * t) u) :
      RecursiveWeights (k + 1) (2 ^ s + t) (Fin.cons (2 ^ (s + k) + t) u)

/-- The recursion is defined for every positive target dimension. -/
theorem exists_recursiveWeights (k : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ u : Fin k → ℕ, RecursiveWeights k d u := by
  induction k generalizing d with
  | zero => exact ⟨Fin.elim0, .nil d⟩
  | succ k ih =>
    let s := Nat.log 2 d
    let t := d - 2 ^ s
    have hle : 2 ^ s ≤ d := Nat.pow_log_le_self 2 hd.ne'
    have hlt : d < 2 ^ (s+1) := Nat.lt_pow_succ_log_self (by decide) d
    rw [pow_succ] at hlt
    have he : d = 2 ^ s + t := by omega
    have ht : t < 2 ^ s := by omega
    have hpos : 0 < 2 ^ s + 2 * t := by positivity
    obtain ⟨u, hu⟩ := ih hpos
    rw [he]
    exact ⟨_, .cons ht hu⟩

/-- Every list produced by the recursion has the indicated odd Dickson coefficient. -/
theorem RecursiveWeights.coeff_eq_one {k d : ℕ} {u : Fin k → ℕ}
    (hu : RecursiveWeights k d u) :
    (Dickson.nonzeroForms k ^ d).coeff (Finsupp.equivFunOnFinite.symm u) = 1 := by
  induction hu with
  | nil d =>
    have h : Finsupp.equivFunOnFinite.symm (Fin.elim0 : Fin 0 → ℕ) = 0 :=
      Subsingleton.elim _ _
    simp [h, Dickson.nonzeroForms_zero]
  | @cons k s t u ht hu ih =>
    have he : Finsupp.equivFunOnFinite.symm (Fin.cons (2 ^ (s + k) + t) u) =
        Finsupp.cons (2 ^ (s + k) + t) (Finsupp.equivFunOnFinite.symm u) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [he, ← MvPolynomial.finSuccEquiv_coeff_coeff, map_pow,
      Dickson.finSuccEquiv_nonzeroForms, mul_pow, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, Dickson.coeff_linForms_pow ht, ← pow_add,
      show (2 ^ s + t + t : ℕ) = 2 ^ s + 2 * t by ring, ih]

/-- Theorem 1.4 for singleton blocks, with arbitrary permutations. -/
theorem RecursiveWeights.criterion {k d : ℕ} {u : Fin k → ℕ}
    (hu : RecursiveWeights k d u) (σ : Equiv.Perm (Fin k)) :
    BinaryCriterion (u ∘ σ) d := by
  have h : EulerPowNotMem (fun i => u i + 1) d :=
    eulerPowNotMem_iff_coeff.2 ⟨Finsupp.equivFunOnFinite.symm u,
      fun i => by simp, by rw [hu.coeff_eq_one]; exact one_ne_zero⟩
  exact h.comp_perm σ

theorem RecursiveWeights.admissible {k d : ℕ} {u : Fin k → ℕ}
    (hu : RecursiveWeights k d u) (σ : Equiv.Perm (Fin k)) :
    Admissible (fun _ => ZMod 2) d (fun i => u (σ i) + 1) :=
  (hu.criterion σ).admissible

private theorem dickson_two :
    Dickson.nonzeroForms 2 =
      (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2))) *
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  classical
  rw [Dickson.nonzeroForms_eq_prod]
  have h : (univ.filter (fun S : Finset (Fin 2) => S.Nonempty)) =
      {univ, {0}, {1}} := by decide
  rw [h, prod_insert (by decide), prod_insert (by decide), prod_singleton]
  simp [Fin.sum_univ_two, mul_assoc]

/-- The coefficient in the two-factor criterion of Theorem 5.2(a). -/
theorem coeff_two (d i : ℕ) (hi : i ≤ d) :
    (Dickson.nonzeroForms 2 ^ d).coeff (Finsupp.equivFunOnFinite.symm ![d+i, 2*d-i]) =
      (d.choose i : ZMod 2) := by
  have hp : (∏ j, ∑ l ∈ twoChars d d d j,
      (MvPolynomial.X l : MvPolynomial (Fin 2) (ZMod 2))) = Dickson.nonzeroForms 2 ^ d := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add, dickson_two, mul_pow, mul_pow]
    simp only [twoChars, Fin.append_left, Fin.append_right, prod_const, card_univ,
      Fintype.card_fin, sum_singleton]
  have h := ramosParity_eq_choiceCount ![d+i, 2*d-i] (twoChars d d d)
  rw [ramosParity, hp, choiceCount_two (by omega) (by omega) (by omega)] at h
  simpa using h

/-- Theorem 5.2(a): an odd binomial coefficient certifies the pair of dimensions
d + i + 1 and 2d - i + 1. -/
theorem criterion_two (d i : ℕ) (hi : i ≤ d) (hodd : Odd (d.choose i)) :
    BinaryCriterion ![d+i, 2*d-i] d :=
  by
    refine eulerPowNotMem_iff_coeff.2 ⟨Finsupp.equivFunOnFinite.symm ![d+i, 2*d-i],
      fun j => by simp, ?_⟩
    rw [coeff_two d i hi, ZMod.natCast_eq_one_iff_odd.2 hodd]
    exact one_ne_zero

theorem admissible_two (d i : ℕ) (hi : i ≤ d) (hodd : Odd (d.choose i)) :
    Admissible (fun _ : Fin 2 => ZMod 2) d (fun j => (![d+i, 2*d-i] : Fin 2 → ℕ) j + 1) :=
  (criterion_two d i hi hodd).admissible

/-- Theorem 1.5(a): all admissible pairs on the dimension threshold when d + 1 is a power of
two. -/
theorem criterion_two_prescribed (d s a b : ℕ) (hd : d + 1 = 2 ^ s)
    (ha : d ≤ a) (hb : d ≤ b) (hs : a + b = 3 * d) :
    BinaryCriterion ![a,b] d := by
  have hi : a - d ≤ d := by omega
  have he : (a - d) + (d - (a - d)) = 2 ^ s - 1 := by omega
  have hodd := (disjointBits_of_sum_two_pow_sub_one he).odd_choose
  rw [show a - d + (d - (a - d)) = d by omega] at hodd
  have h := criterion_two d (a-d) hi hodd
  have hm : (![d+(a-d), 2*d-(a-d)] : Fin 2 → ℕ) = ![a,b] := by
    funext j
    fin_cases j <;> simp <;> omega
  rwa [hm] at h

theorem admissible_two_prescribed (d s a b : ℕ) (hd : d + 1 = 2 ^ s)
    (ha : d ≤ a) (hb : d ≤ b) (hs : a + b = 3 * d) :
    Admissible (fun _ : Fin 2 => ZMod 2) d (fun j => (![a,b] : Fin 2 → ℕ) j + 1) :=
  (criterion_two_prescribed d s a b hd ha hb hs).admissible

end TopComb.SimonProductTverberg
