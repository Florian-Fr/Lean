module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Colex
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Monic polynomials with small values at separated nodes

A point `c` of `ℝ^d` is identified with the monic polynomial
`X^d + c 0 X^(d - 1) + ⋯ + c (d - 1)`. A monic polynomial of degree `k` cannot have small values at
`k + 1` nodes that are far from each other.

* `TopComb.EckhoffKalai.prod_le_of_abs_eval_le`: if the values of a monic polynomial of degree `k`
  at the nodes `t i ≥ 2 x ≥ 0`, `i ∈ S`, `|S| = k`, where `t j ≥ 2 t i` for `i < j`, and at `x` have
  absolute value at most `M`, then `∏ i ∈ S, t i ≤ 2^k (1 + k 2^k) M`.
* `TopComb.EckhoffKalai.node`: the nodes `t m = K^((d + 2)^m)`.
* `TopComb.EckhoffKalai.mul_prod_node_le`: if `W` with at most `d` elements precedes `U` in the
  colexicographic order, then `K ∏ i ∈ W, t i ≤ ∏ i ∈ U, t i`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace TopComb.EckhoffKalai

/-- **Monic polynomials with small values.** If a monic polynomial of degree `k` has values of
absolute value at most `M` at `k` positive nodes, each at least twice as large as the preceding
ones, and at a point `x ≥ 0` that is at most half of every node, then the product of the nodes is at
most `2^k (1 + k 2^k) M`. -/
theorem prod_le_of_abs_eval_le {S : Finset ℕ} {t : ℕ → ℝ} {x M : ℝ} (h0 : 0 ≤ x)
    (hx : ∀ i ∈ S, 2 * x ≤ t i) (ht : ∀ i ∈ S, 0 < t i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * t i ≤ t j) {F : ℝ[X]} (hF : F.Monic)
    (hdeg : F.natDegree = #S) (hM : ∀ i ∈ S, |F.eval (t i)| ≤ M) (hMx : |F.eval x| ≤ M) :
    ∏ i ∈ S, t i ≤ 2 ^ #S * (1 + #S * 2 ^ #S) * M := by
  have hinj : Set.InjOn t S := fun i hi j hj hij => by
    have hi0 := ht i hi
    rcases lt_trichotomy i j with h | h | h
    · have := hsep i hi j hj h
      linarith
    · exact h
    · have := hsep j hj i hi h
      linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hMx
  -- Lagrange interpolation
  have hlt : (F - Lagrange.nodal S t).degree < #S := by
    have h1 : F.degree = #S := by rw [degree_eq_natDegree hF.ne_zero, hdeg]
    rw [← h1]
    exact degree_sub_lt_left (by rw [h1, Lagrange.degree_nodal]) hF.ne_zero
      (by rw [hF.leadingCoeff, (Lagrange.nodal_monic (s := S) (v := t)).leadingCoeff])
  have hint := Lagrange.eq_interpolate_of_eval_eq (fun i => F.eval (t i)) hinj hlt fun i hi => by
    rw [eval_sub, Lagrange.eval_nodal_at_node hi, sub_zero]
  have heval : (Lagrange.nodal S t).eval x =
      F.eval x - ∑ i ∈ S, F.eval (t i) * ∏ j ∈ S.erase i, ((t i - t j)⁻¹ * (x - t j)) := by
    have h1 := congrArg (eval x) hint
    rw [eval_sub, Lagrange.interpolate_apply, eval_finsetSum] at h1
    have h2 : ∀ i ∈ S, eval x (C (F.eval (t i)) * Lagrange.basis S t i) =
        F.eval (t i) * ∏ j ∈ S.erase i, ((t i - t j)⁻¹ * (x - t j)) := fun i _ => by
      rw [eval_mul, eval_C, Lagrange.basis, eval_prod]
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    rw [Finset.sum_congr rfl h2] at h1
    linarith
  have hbasis : ∀ i ∈ S, |∏ j ∈ S.erase i, ((t i - t j)⁻¹ * (x - t j))| ≤ 2 ^ #S := by
    intro i hi
    rw [abs_prod]
    have h1 : ∀ j ∈ S.erase i, |(t i - t j)⁻¹ * (x - t j)| ≤ 2 := by
      intro j hj
      obtain ⟨hji, hj⟩ := mem_erase.1 hj
      have hj0 := ht j hj
      have h2 : |x - t j| ≤ t j := by
        have := hx j hj
        rw [abs_le]
        constructor <;> linarith
      have h3 : t j / 2 ≤ |t i - t j| := by
        rcases lt_or_gt_of_ne hji with h | h
        · have := hsep j hj i hi h
          exact le_trans (by linarith) (le_abs_self _)
        · have := hsep i hi j hj h
          exact le_trans (by linarith) (neg_le_abs _)
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (by linarith)]
      linarith
    calc _ ≤ ∏ _j ∈ S.erase i, (2 : ℝ) := prod_le_prod₀ (fun _ _ => abs_nonneg _) h1
      _ = 2 ^ #(S.erase i) := by rw [prod_const]
      _ ≤ 2 ^ #S := pow_le_pow_right₀ (by norm_num) (card_le_card (erase_subset i S))
  have hupper : |(Lagrange.nodal S t).eval x| ≤ (1 + #S * 2 ^ #S) * M := by
    rw [heval]
    calc _ ≤ |F.eval x| + |∑ i ∈ S, F.eval (t i) * ∏ j ∈ S.erase i, ((t i - t j)⁻¹ * (x - t j))| :=
          abs_sub _ _
      _ ≤ M + ∑ _i ∈ S, M * 2 ^ #S := by
          refine add_le_add hMx ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_))
          rw [abs_mul]
          exact mul_le_mul (hM i hi) (hbasis i hi) (abs_nonneg _) hM0
      _ = (1 + #S * 2 ^ #S) * M := by
          rw [sum_const, nsmul_eq_mul]
          ring
  have hlower : ∏ i ∈ S, t i ≤ 2 ^ #S * |(Lagrange.nodal S t).eval x| := by
    rw [Lagrange.eval_nodal, abs_prod, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => (ht i hi).le) fun i hi => ?_
    have := hx i hi
    have := neg_le_abs (x - t i)
    linarith
  calc _ ≤ 2 ^ #S * |(Lagrange.nodal S t).eval x| := hlower
    _ ≤ 2 ^ #S * ((1 + #S * 2 ^ #S) * M) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by ring

/-! ### Nodes of fast growth -/

/-- The nodes `t m = K^((d + 2)^m)`. -/
def node (d : ℕ) (K : ℝ) (m : ℕ) : ℝ := K ^ (d + 2) ^ m

variable {d : ℕ} {K : ℝ}

theorem node_succ (d : ℕ) (K : ℝ) (m : ℕ) : node d K (m + 1) = node d K m ^ (d + 2) := by
  rw [node, node, pow_succ, pow_mul]

theorem le_node (hK : 2 ≤ K) (m : ℕ) : K ≤ node d K m := by
  refine le_self_pow₀ (by linarith) ?_
  positivity

theorem mul_pow_node_le (hK : 2 ≤ K) (m : ℕ) : K * node d K m ^ d ≤ node d K (m + 1) := by
  have h1 := le_node (d := d) hK m
  have h2 : node d K m ≤ node d K m ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  rw [node_succ, pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (by linarith) d)

theorem two_mul_node_le (hK : 2 ≤ K) {i j : ℕ} (hij : i < j) : 2 * node d K i ≤ node d K j := by
  have h1 : ∀ m, 2 * node d K m ≤ node d K (m + 1) := fun m => by
    have h2 := le_node (d := d) hK m
    have h3 : (1 : ℝ) ≤ node d K m ^ d := one_le_pow₀ (by linarith)
    rw [node_succ, pow_add, pow_two]
    nlinarith [mul_nonneg (show 0 ≤ node d K m by linarith) (show 0 ≤ node d K m by linarith)]
  have h4 : StrictMono (node d K) := strictMono_nat_of_lt_succ fun m => by
    have := h1 m
    have := le_node (d := d) hK m
    linarith
  exact (h1 i).trans (h4.monotone hij)

theorem node_mono (hK : 2 ≤ K) : Monotone (node d K) := fun i j hij => by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · have := two_mul_node_le (d := d) hK h
    have := le_node (d := d) hK i
    linarith

/-- **The nodes and the colexicographic order.** If `W` has at most `d` elements and precedes `U`,
then the product of the nodes of `U` is at least `K` times the product of the nodes of `W`. -/
theorem mul_prod_node_le (hK : 2 ≤ K) {W U : Finset ℕ} (hW : #W ≤ d)
    (h : toColex W < toColex U) :
    K * ∏ i ∈ W, node d K i ≤ ∏ i ∈ U, node d K i := by
  have h1 : ∀ m, 1 ≤ node d K m := fun m => by
    have := le_node (d := d) hK m
    linarith
  have h0 : ∀ m, 0 ≤ node d K m := fun m => zero_le_one.trans (h1 m)
  obtain ⟨a, haU, haW, ha⟩ := Colex.toColex_lt_toColex_iff_exists_forall_lt.1 h
  have h2 : K * ∏ i ∈ W \ U, node d K i ≤ node d K a := by
    rcases a with _ | a
    · have h3 : W \ U = ∅ := eq_empty_of_forall_notMem fun b hb => by
        have := ha b (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2
        omega
      rw [h3, prod_empty, mul_one]
      exact le_node hK 0
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) (mul_pow_node_le hK a)
      calc _ ≤ ∏ _i ∈ W \ U, node d K a := prod_le_prod₀ (fun i _ => h0 i) fun i hi =>
            node_mono hK (Nat.lt_succ_iff.1 (ha i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2))
        _ = node d K a ^ #(W \ U) := prod_const _
        _ ≤ node d K a ^ d := pow_le_pow_right₀ (h1 a) ((card_le_card sdiff_subset).trans hW)
  have h3 : ∏ i ∈ W ∩ U, node d K i ≤ ∏ i ∈ U.erase a, node d K i :=
    prod_le_prod_of_subset_of_one_le₀ (fun i hi => mem_erase.2
      ⟨fun h => haW (h ▸ (mem_inter.1 hi).1), (mem_inter.1 hi).2⟩) (fun i _ => h0 i)
      fun i _ _ => h1 i
  rw [← prod_inter_mul_prod_sdiff W U, ← mul_prod_erase U _ haU]
  calc _ = (K * ∏ i ∈ W \ U, node d K i) * ∏ i ∈ W ∩ U, node d K i := by ring
    _ ≤ _ := mul_le_mul h2 h3 (prod_nonneg fun i _ => h0 i) (h0 a)

end TopComb.EckhoffKalai
