module

public import TopComb.PolynomialMethod.CrootLevPach

/-!
# Matrices of the form `f(x + y)` over a finite field are not rigid

Let `K` be a finite field with `q` elements, let `f : K^n → K` be any function and let `M` be the
matrix `(f(x + y))` with `N = q^n` rows and columns. For fixed `q` and `ε > 0` there is an `ε' > 0`
such that, for all large `n`, a change of at most `N^{1 + ε}` entries of `M` gives a matrix of rank
at most `N^{1 - ε'}`. The numbers `ε'` and `n₀` depend only on `q` and `ε`.

## Main results

* `TopComb.PolynomialMethod.exists_forall_exists_rank_le_hammingDist_le`: the form with an explicit
  matrix of small rank;
* `TopComb.PolynomialMethod.exists_forall_matrixRigidity_le`: the form with the rigidity function,
  `R_M(N^{1 - ε'}) ≤ N^{1 + ε}`.

The function `f` agrees with a reduced polynomial `P` of degree at most `(1 - δ)(q - 1)n` outside a
set of at most `N^ε` points, and the matrix `(P(x + y))` has small rank by the lemma of Croot, Lev
and Pach.

## References

* Z. Dvir, B. Edelman, *Matrix rigidity and the Croot-Lev-Pach lemma*, arXiv:1708.01646.
-/

@[expose] public section

open Finset MvPolynomial

namespace TopComb.PolynomialMethod

/-- The matrices `(f(x + y))` and `(g(x + y))` over a finite group `G` differ in `|G|` times as many
entries as there are points at which `f` and `g` differ. -/
theorem hammingDist_add {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq α] (f g : G → α) :
    hammingDist (Function.uncurry fun x y => f (x + y)) (Function.uncurry fun x y => g (x + y)) =
      Fintype.card G * #{z | f z ≠ g z} := by
  refine (hammingDist_uncurry _ _).trans ?_
  rw [← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x _ => card_equiv (Equiv.addLeft x) fun y => by simp

universe u

/-- Theorem 1.3 of arXiv:1708.01646 with an explicit matrix: for `q` and `ε > 0` there are `ε' > 0`
and `n₀` such that for every field `K` with `q` elements, all `n ≥ n₀` and all `f : K^n → K` the
matrix `(f(x + y))` with `N = q^n` rows and columns differs in at most `N^{1 + ε}` entries from a
matrix of rank at most `N^{1 - ε'}`. -/
theorem exists_forall_exists_rank_le_hammingDist_le (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q → ∀ n ≥ n₀, ∀ f : (Fin n → K) → K,
        ∃ L : Matrix (Fin n → K) (Fin n → K) K,
          (L.rank : ℝ) ≤ ((q : ℝ) ^ n) ^ (1 - ε') ∧
          (hammingDist (Function.uncurry fun x y => f (x + y)) (Function.uncurry L) : ℝ) ≤
            ((q : ℝ) ^ n) ^ (1 + ε) := by
  by_cases hq : 2 ≤ q
  swap
  · refine ⟨1, one_pos, 0, fun K _ _ _ hK => (hq ?_).elim⟩
    exact hK ▸ Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_le_monomialCount hq hε
  obtain ⟨η, hη0, hη⟩ := exists_monomialCount_le hq (half_pos hδ0) (by linarith)
  -- The factor `2` in the rank bound is at most `q^{(η / 2)n}` for `n ≥ 2 / η`.
  refine ⟨η / 2, half_pos hη0, ⌈2 / η⌉₊, fun K _ _ _ hK n hn f => ?_⟩
  set d : ℕ := ⌊(1 - δ) * (q - 1) * n⌋₊ with hd
  obtain ⟨P, hP, hfP⟩ := exists_mem_reducedPolynomials_card_ne_le f d
  rw [hK] at hfP
  refine ⟨Matrix.of fun x y => eval (x + y) P, ?_, ?_⟩
  · have hrank := rank_eval_add_le hP
    have hd2 : d / 2 = ⌊(1 / 2 - δ / 2) * ((q : ℝ) - 1) * n⌋₊ := by
      refine Eq.trans ?_ (Nat.mul_cast_floor_div_cancel two_ne_zero _)
      rw [hd, Nat.cast_ofNat]
      congr 2
      ring
    rw [hK, hd2] at hrank
    have hn2 : 1 ≤ η / 2 * n := by
      have := (div_le_iff₀ hη0).1 (Nat.ceil_le.1 hn)
      linarith
    have h2 : (2 : ℝ) ≤ (q : ℝ) ^ (η / 2 * n) :=
      hq2.trans (Real.self_le_rpow_of_one_le (by linarith) hn2)
    calc ((Matrix.of fun x y : Fin n → K => eval (x + y) P).rank : ℝ)
        ≤ 2 * monomialCount q n ⌊(1 / 2 - δ / 2) * ((q : ℝ) - 1) * n⌋₊ := by exact_mod_cast hrank
      _ ≤ (q : ℝ) ^ (η / 2 * n) * (q : ℝ) ^ ((1 - η) * n) :=
        mul_le_mul h2 (hη n) (Nat.cast_nonneg _) (by positivity)
      _ = ((q : ℝ) ^ n) ^ (1 - η / 2) := by
        rw [← Real.rpow_add hq0, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        ring_nf
  · have hbad : (#{x | f x ≠ eval x P} : ℝ) ≤ ((q : ℝ) ^ n) ^ ε := by
      have h1 : (#{x | f x ≠ eval x P} : ℝ) ≤ (q : ℝ) ^ n - monomialCount q n d := by
        refine (Nat.cast_le.2 hfP).trans_eq ?_
        rw [Nat.cast_sub (monomialCount_le q n d), Nat.cast_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm (n : ℝ)]
      linarith [hδ n]
    have h := hammingDist_add f fun z => eval z P
    rw [Fintype.card_fun, Fintype.card_fin, hK] at h
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc (hammingDist (Function.uncurry fun x y => f (x + y))
          (Function.uncurry (Matrix.of fun x y => eval (x + y) P)) : ℝ)
        = (q : ℝ) ^ n * #{x | f x ≠ eval x P} := by exact_mod_cast h
      _ ≤ (q : ℝ) ^ n * ((q : ℝ) ^ n) ^ ε := by gcongr

/-- **Theorem of Dvir and Edelman**, Theorem 1.3 of arXiv:1708.01646: for `q` and `ε > 0` there are
`ε' > 0` and `n₀` such that for every field `K` with `q` elements, all `n ≥ n₀` and all
`f : K^n → K` the matrix `M = (f(x + y))` with `N = q^n` rows and columns satisfies
`R_M(N^{1 - ε'}) ≤ N^{1 + ε}`. -/
theorem exists_forall_matrixRigidity_le (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q → ∀ n ≥ n₀, ∀ f : (Fin n → K) → K,
        (matrixRigidity (Matrix.of fun x y => f (x + y)) ⌊((q : ℝ) ^ n) ^ (1 - ε')⌋₊ : ℝ) ≤
          ((q : ℝ) ^ n) ^ (1 + ε) := by
  obtain ⟨ε', hε', n₀, h⟩ := exists_forall_exists_rank_le_hammingDist_le.{u} q hε
  refine ⟨ε', hε', n₀, fun K _ _ _ hK n hn f => ?_⟩
  obtain ⟨L, hL, hML⟩ := h K hK n hn f
  exact (Nat.cast_le.2 (matrixRigidity_le_hammingDist _ (Nat.le_floor hL))).trans hML

end TopComb.PolynomialMethod
