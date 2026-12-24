module

public import Mathlib.Algebra.Polynomial.BigOperators
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
public import TopComb.Hom.EulerCharacteristic
public import TopComb.HomPlus.ColoringsOfCycles
public import TopComb.HomPlus.EulerChar

/-!
# The Euler characteristic of `Hom(C_m, K_n)`

* `HomComplex.finrank_cohomologyPart`: the dimensions of the parts of the reduced cohomology of
  `Hom(C_m, K_n)` over a field.
* `HomComplex.eulerChar_coloringSpace`: `χ(Hom(C_m, K_n)) - 1 = (-1)^{nk-m} c` for `m ≥ 3`, `n ≥ 4`,
  where `k = ⌊(m + 1) / 3⌋`, and `c = 2^n - 3` if `3` divides `m` and `c = 1` otherwise. The kernel
  and the cokernel of `δ_t` have the same dimension and neighbouring degrees, so that they do not
  contribute.
* `sum_mul_pow_eq_zero_of_forall_le`: a combination of the powers `aⁿ` of finitely many integers
  that is zero for all large `n` is zero for all `n ≥ 1`.
* `HomComplex.eulerChar_coloringSpace_of_one_le`: the same formula for `m ≥ 3` and all `n ≥ 1`. Both
  sides are combinations of powers with the exponent `n`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Corollary 20.25, p. 368.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb

namespace HomComplex

open JoinComplex

variable {m n : ℕ}

/-- The dimension of the part of degree `i` of a module placed in the degree `d`. -/
theorem finrank_inDegree {F : Type} [Field F] {Γ : Type} [AddCommGroup Γ] [Module F Γ]
    (d i : ℕ) :
    Module.finrank F (InDegree Γ d i) = if i = d then Module.finrank F Γ else 0 := by
  split_ifs with h
  · exact (InDegree.equiv F h).finrank_eq
  · have := InDegree.subsingleton (Γ := Γ) h
    exact Module.finrank_zero_of_subsingleton

/-- Over a field the kernel and the cokernel of `δ_t` have the same dimension. -/
theorem finrank_coker_signDefect (F : Type) [Field F] (m n t : ℕ) :
    Module.finrank F (ModuleCat.of F F ⧸ LinearMap.range (signDefect m n F (ModuleCat.of F F) t)) =
      Module.finrank F (LinearMap.ker (signDefect m n F (ModuleCat.of F F) t)) := by
  have : Module.Finite F (ModuleCat.of F F) := inferInstanceAs (Module.Finite F F)
  have h₁ := (signDefect m n F (ModuleCat.of F F) t).finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range (signDefect m n F (ModuleCat.of F F) t)).finrank_quotient_add_finrank
  omega

/-- The dimension of the part of degree `i` of the reduced cohomology of `Hom(C_m, K_n)` over a
field. -/
theorem finrank_cohomologyPart (F : Type) [Field F] (m n i : ℕ) :
    Module.finrank F (CohomologyPart m n F i) =
      ∑ s : Fin ((m - 2) / 3), ((if i = (s + 1) * (n - 3) then
          Module.finrank F (LinearMap.ker (signDefect m n F (ModuleCat.of F F) (s + 1))) else 0) +
        if i = (s + 1) * (n - 3) + 1 then
          Module.finrank F (LinearMap.ker (signDefect m n F (ModuleCat.of F F) (s + 1))) else 0) +
      if i = lastDegree m n then lastRank m n else 0 := by
  have : Module.Finite F (ModuleCat.of F F) := inferInstanceAs (Module.Finite F F)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, ← sum_add_distrib, finrank_inDegree, Module.finrank_fin_fun]
  simp only [finrank_inDegree]
  refine congrArg (· + _) (sum_congr rfl fun s _ => ?_)
  rw [← finrank_coker_signDefect F m n (s + 1)]

/-- **The Euler characteristic of `Hom(C_m, K_n)`** for `m ≥ 3`, `n ≥ 4`. -/
theorem eulerChar_coloringSpace (hm : 3 ≤ m) (hn : 4 ≤ n) :
    TauCeti.eulerChar (ColoringSpace m n) - 1 =
      (-1) ^ (n * ((m + 1) / 3) - m) * (lastRank m n : ℤ) := by
  let a : Fin ((m - 2) / 3) → ℕ := fun s =>
    Module.finrank ℚ (LinearMap.ker (signDefect m n ℚ (ModuleCat.of ℚ ℚ) (s + 1)))
  have h₀ : ∀ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank ℚ (Postnikov.H (ColoringSpace m n)
      (ModuleCat.of ℚ ℚ) i) : ℤ) = (if i = 0 then 1 else 0) +
        ∑ s, ((if i = (s.val + 1) * (n - 3) then (-1 : ℤ) ^ i * a s else 0) +
          if i = (s.val + 1) * (n - 3) + 1 then (-1 : ℤ) ^ i * a s else 0) +
        if i = lastDegree m n then (-1 : ℤ) ^ i * lastRank m n else 0 := by
    intro i
    have h : (Module.finrank ℚ (Postnikov.H (ColoringSpace m n) (ModuleCat.of ℚ ℚ) i) : ℤ) =
        (if i = 0 then 1 else 0) + (Module.finrank ℚ (CohomologyPart m n ℚ i) : ℤ) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · obtain ⟨e⟩ := nonempty_cohomology_coloringSpace_zero_equiv ℚ hm hn
        have := subsingleton_cohomologyPart_zero ℚ hm hn
        rw [e.finrank_eq, Module.finrank_self, Module.finrank_zero_of_subsingleton]
        rfl
      · obtain ⟨e⟩ := nonempty_cohomology_coloringSpace_equiv ℚ hm hn hi
        rw [e.finrank_eq, ite_eq_right hi.ne', zero_add]
    rw [h, finrank_cohomologyPart]
    push_cast
    rw [mul_add, mul_add, mul_sum, ← add_assoc]
    congr 1
    · congr 1
      · split_ifs with h' <;> simp [h']
      · refine sum_congr rfl fun s _ => ?_
        rw [mul_add, mul_ite, mul_ite, mul_zero]
    · rw [mul_ite, mul_zero]
  have hfin : ∀ (d : ℕ) (f : ℕ → ℤ), (Function.support fun i => if i = d then f i else 0).Finite :=
    fun d f => (Set.finite_singleton d).subset fun i hi => by
      by_contra h
      exact hi (ite_eq_right h)
  have hsum : ∀ (d : ℕ) (f : ℕ → ℤ), ∑ᶠ i, (if i = d then f i else 0) = f d := fun d f =>
    (finsum_eq_single _ d fun i hi => ite_eq_right hi).trans (ite_eq_left rfl)
  have hfin₁ : ∀ s : Fin ((m - 2) / 3), (Function.support fun i : ℕ =>
      ((if i = (s.val + 1) * (n - 3) then (-1 : ℤ) ^ i * a s else 0) +
        if i = (s.val + 1) * (n - 3) + 1 then (-1 : ℤ) ^ i * a s else 0)).Finite := fun s =>
    ((hfin _ _).union (hfin _ _)).subset (Function.support_add _ _)
  have hfin₂ : (Function.support fun i : ℕ => ∑ s : Fin ((m - 2) / 3),
      ((if i = (s.val + 1) * (n - 3) then (-1 : ℤ) ^ i * a s else 0) +
        if i = (s.val + 1) * (n - 3) + 1 then (-1 : ℤ) ^ i * a s else 0)).Finite :=
    (Set.finite_iUnion hfin₁).subset fun i hi => by
      obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero hi
      exact Set.mem_iUnion.2 ⟨s, hs⟩
  rw [TauCeti.eulerChar_eq_finsum_finrank_singularCohomology _ ℚ, finsum_congr h₀,
    finsum_add_distrib (((hfin 0 fun _ => 1).union hfin₂).subset (Function.support_add _ _))
      (hfin _ _), finsum_add_distrib (hfin 0 fun _ => 1) hfin₂,
    finsum_sum_comm _ _ fun s _ => hfin₁ s, hsum _ fun i => (-1 : ℤ) ^ i * lastRank m n,
    hsum 0 fun _ => 1]
  have hz : ∀ s : Fin ((m - 2) / 3), ∑ᶠ i : ℕ,
      ((if i = (s.val + 1) * (n - 3) then (-1 : ℤ) ^ i * a s else 0) +
        if i = (s.val + 1) * (n - 3) + 1 then (-1 : ℤ) ^ i * a s else 0) = 0 := fun s => by
    rw [finsum_add_distrib (hfin _ _) (hfin _ _), hsum _ fun i => (-1 : ℤ) ^ i * a s,
      hsum _ fun i => (-1 : ℤ) ^ i * a s, pow_succ]
    ring
  rw [sum_eq_zero fun s _ => hz s, add_zero, add_sub_cancel_left]
  congr 1
  rw [lastDegree]
  split_ifs
  · rw [pow_add, neg_one_sq, mul_one]
  · rfl

end HomComplex

/-- A combination `∑ c_j a_jⁿ` of the powers of finitely many integers that is zero for all `n ≥ N`
is zero for all `n ≥ 1`. -/
theorem sum_mul_pow_eq_zero_of_forall_le {ι : Type*} [Fintype ι] (c a : ι → ℤ) {N : ℕ}
    (h : ∀ n, N ≤ n → ∑ j, c j * a j ^ n = 0) {n : ℕ} (hn : 1 ≤ n) : ∑ j, c j * a j ^ n = 0 := by
  classical
  let P : Polynomial ℤ := ∏ j with a j ≠ 0, (Polynomial.X - Polynomial.C (a j))
  have hP₀ : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine prod_ne_zero_iff.2 fun j hj => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact neg_ne_zero.2 (mem_filter.1 hj).2
  have hP : ∀ j, a j ≠ 0 → P.eval (a j) = 0 := fun j hj => by
    rw [Polynomial.eval_prod]
    refine prod_eq_zero (mem_filter.2 ⟨mem_univ j, hj⟩) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  -- the recurrence
  have hrec : ∀ n, 1 ≤ n →
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * ∑ j, c j * a j ^ (n + i) = 0 := by
    intro n hn
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have h₁ : ∑ i ∈ range (P.natDegree + 1), P.coeff i * (c j * a j ^ (n + i)) =
        c j * a j ^ n * P.eval (a j) := by
      rw [Polynomial.eval_eq_sum_range, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h₁]
    by_cases ha : a j = 0
    · rw [ha, zero_pow (by omega), mul_zero, zero_mul]
    · rw [hP j ha, mul_zero]
  -- descending induction
  have key : ∀ k n, 1 ≤ n → N ≤ n + k → ∑ j, c j * a j ^ n = 0 := by
    intro k
    induction k with
    | zero => exact fun n _ hN => h n hN
    | succ k ih =>
      intro n hn hN
      have h₁ := hrec n hn
      rw [sum_range_succ', sum_eq_zero fun i _ => by
        rw [ih (n + (i + 1)) (by omega) (by omega), mul_zero], zero_add, add_zero] at h₁
      exact (mul_eq_zero.1 h₁).resolve_left hP₀
  exact key N n hn (by omega)

namespace HomComplex

/-- **The Euler characteristic of `Hom(C_m, K_n)`** for `m ≥ 3` and all `n ≥ 1`. -/
theorem eulerChar_coloringSpace_of_one_le {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    TauCeti.eulerChar (ColoringSpace m n) - 1 =
      (-1) ^ (n * ((m + 1) / 3) + m) * (if 3 ∣ m then 2 ^ n - 3 else 1 : ℤ) := by
  classical
  set k := (m + 1) / 3 with hk
  let χ : Finset (Fin m) → ℤ := fun S =>
    (indepComplex fun a b : S => (SimpleGraph.cycleGraph m).Adj a b).reducedEulerChar
  have h₁ : ∀ n, TauCeti.eulerChar (ColoringSpace m n) - 1 =
      ∑ S : Finset (Fin m) with S.Nonempty, (-1) ^ (n + #S) * χ S ^ n := fun n => by
    have h := reducedEuler_hom_ne (W := Fin n) (SimpleGraph.cycleGraph m).Adj
    rw [Fintype.card_fin] at h
    exact (ProductComplex.reducedEuler_homCells _ _).symm.trans h
  -- the difference as a combination of powers
  let c : Option (Option (Finset (Fin m))) → ℤ
    | none => if 3 ∣ m then -(-1) ^ m else 0
    | some none => if 3 ∣ m then 3 * (-1) ^ m else -(-1) ^ m
    | some (some S) => if S.Nonempty then (-1) ^ #S else 0
  let a : Option (Option (Finset (Fin m))) → ℤ
    | none => (-1) ^ k * 2
    | some none => (-1) ^ k
    | some (some S) => -χ S
  have h₂ : ∀ n, ∑ j, c j * a j ^ n = TauCeti.eulerChar (ColoringSpace m n) - 1 -
      (-1) ^ (n * k + m) * (if 3 ∣ m then 2 ^ n - 3 else 1 : ℤ) := fun n => by
    have h₃ : ∑ S : Finset (Fin m), (if S.Nonempty then (-1 : ℤ) ^ #S else 0) * (-χ S) ^ n =
        TauCeti.eulerChar (ColoringSpace m n) - 1 := by
      rw [h₁, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [neg_pow, pow_add]
        ring
      · rw [zero_mul]
    rw [Fintype.sum_option, Fintype.sum_option, ← h₃]
    change (if 3 ∣ m then -(-1 : ℤ) ^ m else 0) * ((-1) ^ k * 2) ^ n +
      ((if 3 ∣ m then 3 * (-1 : ℤ) ^ m else -(-1) ^ m) * ((-1) ^ k) ^ n +
        ∑ S : Finset (Fin m), (if S.Nonempty then (-1 : ℤ) ^ #S else 0) * (-χ S) ^ n) = _
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_add]
    split_ifs <;> ring
  refine sub_eq_zero.1 ((h₂ n).symm.trans (sum_mul_pow_eq_zero_of_forall_le c a (N := 4)
    (fun n hn => ?_) hn))
  rw [h₂, sub_eq_zero, eulerChar_coloringSpace hm hn, JoinComplex.lastRank, ← hk]
  have h₃ : m ≤ n * k := by
    have := Nat.mul_le_mul_right k hn
    omega
  have h₄ : (-1 : ℤ) ^ (n * k - m) = (-1) ^ (n * k + m) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h₃
    rw [hd, Nat.add_sub_cancel_left, show m + d + m = d + 2 * m by ring, pow_add, pow_mul]
    norm_num
  have h₅ : 3 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
  rw [h₄]
  split_ifs
  · push_cast [h₅]
    rfl
  · rfl

end HomComplex

end TopComb
