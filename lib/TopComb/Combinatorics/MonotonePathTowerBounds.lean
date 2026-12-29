module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Central
public import TopComb.Combinatorics.HighDimensionalPartitions
public import TopComb.Incidences.ErdosSzekeres

/-!
# Bounds for the monotone path numbers

Let `N_k(q, n)` be the least `N` such that every coloring of the `k`-element subsets of
`{1, …, N}` with `q` colors has a monochromatic monotone path with `n` edges, see
`TopComb.monotonePathNumber`. This module contains the bounds of G. Moshkovitz and A. Shapira. Let
`t_k(x)` be the tower of exponents of height `k - 1` with `x` at the top.

* `TopComb.monotonePathNumber_three`: `N_3(q, n) = P_{q - 1}(n) + 1` for the number
  `P_{q - 1}(n)` of the `(q - 1)`-dimensional partitions;
* `TopComb.two_rpow_le_monotonePathNumber_three`, `TopComb.monotonePathNumber_three_le`:
  `2^{(2 / 3) n^{q - 1} / √q} ≤ N_3(q, n) ≤ 2^{2 n^{q - 1}}`;
* `TopComb.monotonePathNumber_le_expTower`: `N_k(q, n) ≤ t_{k - 2}(N_3(q, n))`;
* `TopComb.exists_expTower_le_monotonePathNumber`: `N_k(q, n) ≥ t_{k - 2}(N_3(q, n) / (3 n^q))` for
  all `n ≥ n₀` with an absolute constant `n₀`;
* `TopComb.exists_monotonePathNumber_two_eq`: `N_k(2, n) = t_{k - 1}((2 - o(1)) n)`;
* `TopComb.exists_expTower_le_monotonePathNumber_le`:
  `t_{k - 1}(n^{q - 1} / (2 √q)) ≤ N_k(q, n) ≤ t_{k - 1}(2 n^{q - 1})` for large `n`;
* `TopComb.exists_cup_or_cap_of_monotonePathNumber`: the theorem of P. Erdős and G. Szekeres on cups
  and caps, as a consequence of `N_3(2, n) = C(2 n, n) + 1`.

## Implementation notes

The lower bound for large `k` uses `N_k ≥ 2^{N_{k - 1} / N_{k - 2}}` and `N_k ≤ 2^{N_{k - 1}}`. By
induction on `k` these inequalities imply `N_k / N_{k - 1} ≥ t_{k - 2}(x) + 2 N_{k - 1} + 1` for
`x = N_3 / (3 n^q)` and all `k ≥ 4`, once this holds for `k = 4`.

## References

* G. Moshkovitz, A. Shapira, *Ramsey theory, integer partitions and a new proof of the
  Erdős–Szekeres theorem*, Adv. Math. 262 (2014), 1107–1129, arXiv:1206.4001.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb

/-! ### Towers -/

section Tower

/-- **The tower** `t_k(x)` of exponents of height `k - 1` with `x` at the top: `t_1(x) = x` and
`t_{k + 1}(x) = 2^{t_k(x)}`. -/
noncomputable def expTower (k : ℕ) (x : ℝ) : ℝ := (fun y : ℝ => (2 : ℝ) ^ y)^[k - 1] x

@[simp] theorem expTower_one (x : ℝ) : expTower 1 x = x := rfl

theorem expTower_succ {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    expTower (k + 1) x = 2 ^ expTower k x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact Function.iterate_succ_apply' _ _ _

theorem expTower_succ' {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    expTower (k + 1) x = expTower k (2 ^ x) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact Function.iterate_succ_apply _ _ _

theorem strictMono_expTower (k : ℕ) : StrictMono (expTower k) :=
  (Real.strictMono_rpow_of_base_gt_one one_lt_two).iterate _

theorem continuous_expTower (k : ℕ) : Continuous (expTower k) :=
  (continuous_const.rpow continuous_id fun _ => Or.inl two_ne_zero).iterate _

theorem one_le_expTower {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ expTower k x := by
  induction k, hk using Nat.le_induction with
  | base => exact hx
  | succ k hk ih =>
    rw [expTower_succ hk]
    exact Real.one_le_rpow one_le_two (zero_le_one.trans ih)

/-- The induction for the lower bound. -/
private theorem expTower_le_of_recursion {R : ℕ → ℝ} {x : ℝ} (hx : 1 ≤ x) (hR2 : ∀ j, 2 ≤ R j)
    (hR : ∀ j, R (j + 1) ≤ 2 ^ R j) (hR' : ∀ j, (2 : ℝ) ^ (R (j + 1) / R j) ≤ R (j + 2))
    (h0 : (2 ^ x + 2 * R 1 + 1) * R 1 ≤ R 2) (j : ℕ) :
    (expTower (j + 2) x + 2 * R (j + 1) + 1) * R (j + 1) ≤ R (j + 2) := by
  induction j with
  | zero => simpa [expTower_succ le_rfl] using h0
  | succ j ih =>
    have h1 : 0 < R (j + 1) := by linarith [hR2 (j + 1)]
    have h2 := hR2 (j + 2)
    have h3 := (Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ h1).2 ih)).trans
      (hR' (j + 1))
    have h4 := hR (j + 1)
    have h5 : (2 : ℝ) ^ (expTower (j + 2) x + 2 * R (j + 1) + 1) =
        2 * expTower (j + 3) x * (2 ^ R (j + 1)) ^ 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, mul_comm 2 (R (j + 1)),
        Real.rpow_mul two_pos.le, expTower_succ (by omega : 1 ≤ j + 2)]
      norm_cast
      ring
    rw [h5] at h3
    have h6 : 2 ≤ expTower (j + 3) x := by
      rw [expTower_succ (by omega : 1 ≤ j + 2)]
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two
        (one_le_expTower (by omega : 1 ≤ j + 2) hx)
    have h7 : R (j + 2) ^ 2 ≤ (2 ^ R (j + 1)) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    have h8 : 2 * expTower (j + 3) x * R (j + 2) ^ 2 ≤ R (j + 3) :=
      (mul_le_mul_of_nonneg_left h7 (by linarith)).trans h3
    refine le_trans ?_ h8
    have h9 : 0 ≤ (expTower (j + 3) x - 2) * (2 * R (j + 2) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h10 : expTower (j + 3) x + 2 * R (j + 2) + 1 ≤ 2 * expTower (j + 3) x * R (j + 2) := by
      nlinarith
    calc (expTower (j + 3) x + 2 * R (j + 2) + 1) * R (j + 2) ≤
          2 * expTower (j + 3) x * R (j + 2) * R (j + 2) :=
          mul_le_mul_of_nonneg_right h10 (by linarith)
      _ = _ := by ring

end Tower

/-! ### The numbers of iterated down-sets -/

section Count

variable {P : Type*} [PartialOrder P] [Finite P]

private theorem card_add_one_le_card_lowerSet : Nat.card P + 1 ≤ Nat.card (LowerSet P) := by
  have := finite_lowerSet P
  let f : Option P → LowerSet P := fun x => x.elim ⊥ LowerSet.Iic
  have hf : Function.Injective f := by
    have h1 : ∀ x : P, f (some x) ≠ f none := fun x h => by
      have h2 : x ∈ LowerSet.Iic x := LowerSet.mem_Iic_iff.2 le_rfl
      rw [show LowerSet.Iic x = (⊥ : LowerSet P) from h] at h2
      exact LowerSet.notMem_bot h2
    rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd h.symm (h1 y)
    · exact absurd h (h1 x)
    · exact congrArg some (LowerSet.Iic_injective h)
  have h2 := Nat.card_le_card_of_injective f hf
  rwa [Finite.card_option] at h2

private theorem card_lowerSet_le : Nat.card (LowerSet P) ≤ 2 ^ Nat.card P := by
  classical
  have h1 := Nat.card_le_card_of_injective (fun S : LowerSet P => (S : Set P)) SetLike.coe_injective
  rwa [show Nat.card (Set P) = 2 ^ Nat.card P by
    have := Fintype.ofFinite P
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]] at h1

/-- The down-sets of a fixed cardinality form an antichain in the set of all down-sets. -/
private theorem two_rpow_le_card_lowerSet [Nonempty P] :
    (2 : ℝ) ^ (((Nat.card (LowerSet P) : ℝ) + 1) / (Nat.card P + 1)) ≤
      Nat.card (LowerSet (LowerSet P)) + 1 := by
  classical
  have := finite_lowerSet P
  have := Fintype.ofFinite (LowerSet P)
  have hp : 1 ≤ Nat.card P := Nat.card_pos
  let L (i : ℕ) : Finset (LowerSet P) := {S | (S : Set P).ncard = i}
  have hL : ∀ i, 2 ^ #(L i) ≤ Nat.card (LowerSet (LowerSet P)) := by
    refine fun i => two_pow_card_le_card_lowerSet _ fun S hS S' hS' hne hle => hne ?_
    refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle ?_ (Set.toFinite _))
    rw [(mem_filter.1 (mem_coe.1 hS)).2, (mem_filter.1 (mem_coe.1 hS')).2]
  have hsum : Nat.card (LowerSet P) = ∑ i ∈ range (Nat.card P + 1), #(L i) := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine card_eq_sum_card_fiberwise fun S _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_iff.2 ?_))
    exact Set.ncard_le_card _
  have h0 : #(L 0) ≤ 1 := by
    refine card_le_one.2 fun S hS S' hS' => SetLike.coe_injective ?_
    rw [(Set.ncard_eq_zero (Set.toFinite _)).1 (mem_filter.1 hS).2,
      (Set.ncard_eq_zero (Set.toFinite _)).1 (mem_filter.1 hS').2]
  by_cases h1 : ∀ i, #(L i) ≤ 1
  · -- there are few down-sets
    have h2 : Nat.card (LowerSet P) ≤ Nat.card P + 1 := by
      rw [hsum]
      exact (sum_le_card_nsmul _ _ 1 fun i _ => h1 i).trans (by simp)
    have h3 := card_add_one_le_card_lowerSet (P := P)
    have h4 := card_add_one_le_card_lowerSet (P := LowerSet P)
    have h5 : (3 : ℝ) ≤ Nat.card (LowerSet (LowerSet P)) := by exact_mod_cast (by omega)
    have h6 : (Nat.card (LowerSet P) : ℝ) ≤ Nat.card P + 1 := by exact_mod_cast h2
    have h7 : (1 : ℝ) ≤ Nat.card P := by exact_mod_cast hp
    calc (2 : ℝ) ^ (((Nat.card (LowerSet P) : ℝ) + 1) / (Nat.card P + 1)) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            ((div_le_iff₀ (by linarith)).2 (by linarith))
      _ = 4 := by norm_num
      _ ≤ _ := by linarith
  · -- the largest layer has at least two elements
    obtain ⟨i, -, hi⟩ := exists_max_image (range (Nat.card P + 1)) (fun i => #(L i)) (by simp)
    have h2 : 2 ≤ #(L i) := by
      push Not at h1
      obtain ⟨j, hj⟩ := h1
      obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < #(L j))
      have h3 : j ≤ Nat.card P := (mem_filter.1 hS).2 ▸ Set.ncard_le_card _
      have := hi j (mem_range.2 (by omega))
      omega
    have h3 : Nat.card (LowerSet P) + 1 ≤ #(L i) * (Nat.card P + 1) := by
      rw [hsum, sum_range_succ']
      have h4 : ∑ j ∈ range (Nat.card P), #(L (j + 1)) ≤ Nat.card P * #(L i) := by
        refine (sum_le_card_nsmul _ _ #(L i) fun j hj => hi _ ?_).trans (by simp)
        exact mem_range.2 (by have := mem_range.1 hj; omega)
      nlinarith
    have h4 : ((Nat.card (LowerSet P) : ℝ) + 1) / (Nat.card P + 1) ≤ #(L i) :=
      (div_le_iff₀ (by positivity)).2 (by exact_mod_cast h3)
    calc (2 : ℝ) ^ (((Nat.card (LowerSet P) : ℝ) + 1) / (Nat.card P + 1)) ≤ 2 ^ (#(L i) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two h4
      _ = ((2 ^ #(L i) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ Nat.card (LowerSet (LowerSet P)) := by exact_mod_cast hL i
      _ ≤ _ := by linarith

end Count

/-! ### Three-element sets -/

section Three

variable {q n : ℕ}

theorem orderedPartitionCount_three (hq : 1 ≤ q) :
    orderedPartitionCount 3 q n = partitionCount (q - 1) n := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  exact card_lowerSet_eq_partitionCount d n

/-- **Theorem 1 of G. Moshkovitz and A. Shapira**, *Ramsey theory, integer partitions and a new
proof of the Erdős–Szekeres theorem*, arXiv:1206.4001: `N_3(q, n) = P_{q - 1}(n) + 1`. -/
theorem monotonePathNumber_three (hq : 1 ≤ q) (hn : 1 ≤ n) :
    monotonePathNumber 3 q n = partitionCount (q - 1) n + 1 := by
  rw [monotonePathNumber_eq (by norm_num) hq hn, orderedPartitionCount_three hq]

/-- For pairs `N_2(q, n) = n^q + 1`. -/
theorem monotonePathNumber_two (hq : 1 ≤ q) (hn : 1 ≤ n) :
    monotonePathNumber 2 q n = n ^ q + 1 := by
  rw [monotonePathNumber_eq le_rfl hq hn, orderedPartitionCount_two]

/-- **Corollary 1 of G. Moshkovitz and A. Shapira**, arXiv:1206.4001, the lower bound:
`N_3(q, n) ≥ 2^{(2 / 3) n^{q - 1} / √q}`. -/
theorem two_rpow_le_monotonePathNumber_three (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 / 3 * (n : ℝ) ^ (q - 1) / √q) ≤ monotonePathNumber 3 q n := by
  have h1 := two_rpow_le_partitionCount (q - 1) hn
  rw [show ((q - 1 : ℕ) : ℝ) + 1 = q by rw [Nat.cast_sub hq]; simp] at h1
  rw [monotonePathNumber_three hq hn]
  push_cast
  linarith

/-- **Corollary 1 of G. Moshkovitz and A. Shapira**, arXiv:1206.4001, the upper bound:
`N_3(q, n) ≤ 2^{2 n^{q - 1}}`. -/
theorem monotonePathNumber_three_le (hq : 2 ≤ q) (hn : 1 ≤ n) :
    monotonePathNumber 3 q n ≤ 2 ^ (2 * n ^ (q - 1)) := by
  rw [monotonePathNumber_three (by omega) hn]
  exact partitionCount_add_one_le (by omega) hn

end Three

/-! ### Larger sets -/

section Higher

variable {q n : ℕ}

/-- `N_k(q, n) ≤ 2^{N_{k - 1}(q, n)}` for `k ≥ 3`. -/
theorem monotonePathNumber_succ_le {k : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    monotonePathNumber (k + 1) q n ≤ 2 ^ monotonePathNumber k q n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [monotonePathNumber_eq (by omega) hq hn, monotonePathNumber_eq (by omega) hq hn, pow_succ]
  have h1 : orderedPartitionCount (j + 2 + 1) q n ≤ 2 ^ orderedPartitionCount (j + 2) q n :=
    card_lowerSet_le (P := IteratedLowerSet (Fin q → Fin n) j)
  have h2 : 1 ≤ 2 ^ orderedPartitionCount (j + 2) q n := Nat.one_le_two_pow
  omega

/-- **Lemma 3.5 of G. Moshkovitz and A. Shapira**, arXiv:1206.4001:
`N_k(q, n) ≥ 2^{N_{k - 1}(q, n) / N_{k - 2}(q, n)}` for `k ≥ 4`. -/
theorem two_rpow_le_monotonePathNumber {k : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((monotonePathNumber (k + 1) q n : ℝ) / monotonePathNumber k q n) ≤
      monotonePathNumber (k + 2) q n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [monotonePathNumber_eq (by omega) hq hn, monotonePathNumber_eq (by omega) hq hn,
    monotonePathNumber_eq (by omega) hq hn]
  push_cast
  have : Nonempty (IteratedLowerSet (Fin q → Fin n) j) := by
    cases j with
    | zero => exact ⟨(fun _ => ⟨0, hn⟩ : Fin q → Fin n)⟩
    | succ j => exact ⟨(⊥ : LowerSet (IteratedLowerSet (Fin q → Fin n) j))⟩
  exact two_rpow_le_card_lowerSet (P := IteratedLowerSet (Fin q → Fin n) j)

theorem two_le_monotonePathNumber {k : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    2 ≤ monotonePathNumber k q n := by
  have h1 : 1 ≤ orderedPartitionCount k q n := by
    rw [← exists_coloring_iff hk hq hn]
    refine ⟨fun _ => ⟨0, hq⟩, fun ⟨x, hx, _⟩ => ?_⟩
    have := hx (a := 0) (b := 1) (by simp only [Set.mem_Iio]; omega)
      (by simp only [Set.mem_Iio]; omega) one_pos
    rw [Subsingleton.elim (x 0) (x 1)] at this
    exact lt_irrefl _ this
  rw [monotonePathNumber_eq hk hq hn]
  omega

/-- **Theorem 3 of G. Moshkovitz and A. Shapira**, *Ramsey theory, integer partitions and a new
proof of the Erdős–Szekeres theorem*, arXiv:1206.4001: `N_k(q, n) ≤ t_{k - 2}(N_3(q, n))` for
`k ≥ 3`. -/
theorem monotonePathNumber_le_expTower {k : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (monotonePathNumber k q n : ℝ) ≤ expTower (k - 2) (monotonePathNumber 3 q n) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - 2 = k - 2 + 1 by omega, expTower_succ (by omega)]
    calc (monotonePathNumber (k + 1) q n : ℝ) ≤ ((2 ^ monotonePathNumber k q n : ℕ) : ℝ) := by
          exact_mod_cast monotonePathNumber_succ_le (by omega) hq hn
      _ = 2 ^ (monotonePathNumber k q n : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two ih

/-- `n^{q - 1} / √q ≥ n q / 4`. -/
private theorem mul_div_four_le (hq : 2 ≤ q) (hn : 4 ≤ n) :
    (n : ℝ) * q / 4 ≤ (n : ℝ) ^ (q - 1) / √q := by
  have h1 : ∀ p : ℕ, ((p : ℝ) + 2) ^ 2 / 4 ≤ (n : ℝ) ^ p := by
    intro p
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hn' p)
    induction p with
    | zero => norm_num
    | succ p ih =>
      rw [pow_succ (4 : ℝ)]
      push_cast
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have h2 := h1 p
  have hq0 : (1 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p + 2)
  have h3 : √((p + 2 : ℕ) : ℝ) ≤ ((p + 2 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [show p + 2 - 1 = p + 1 by omega, le_div_iff₀ (Real.sqrt_pos.2 (by linarith)), pow_succ]
  push_cast at *
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (p + 2) / 4 * √(p + 2) ≤ n * (p + 2) / 4 * (p + 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = n * ((p + 2) ^ 2 / 4) := by ring
    _ ≤ n * n ^ p := mul_le_mul_of_nonneg_left h2 hn0
    _ = _ := by ring

/-- Exponential functions grow faster than powers. -/
private theorem eventually_mul_pow_le (c : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ j ≤ 2 ^ (a * n) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt j (Real.one_lt_rpow one_lt_two ha)
  have h2 := h1.const_mul c
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const one_pos] with n hn
  have h3 : (0 : ℝ) < (2 ^ a) ^ n := by positivity
  rw [← mul_div_assoc, div_le_one h3] at hn
  rwa [Real.rpow_mul two_pos.le, Real.rpow_natCast]

/-- `N_3(q, n) ≥ (2^{n / 6})^q`. -/
private theorem pow_le_monotonePathNumber_three (hq : 2 ≤ q) (hn : 4 ≤ n) :
    ((2 : ℝ) ^ (1 / 6 * n : ℝ)) ^ q ≤ monotonePathNumber 3 q n := by
  refine le_trans ?_ (two_rpow_le_monotonePathNumber_three (by omega) (by omega))
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_div_assoc]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  linarith [mul_div_four_le hq hn]

/-- **Theorem 4 of G. Moshkovitz and A. Shapira**, *Ramsey theory, integer partitions and a new
proof of the Erdős–Szekeres theorem*, arXiv:1206.4001: there is an absolute constant `n₀` such that
`N_k(q, n) ≥ t_{k - 2}(N_3(q, n) / (3 n^q))` for all `k ≥ 3`, `q ≥ 2` and `n ≥ n₀`. -/
theorem exists_expTower_le_monotonePathNumber :
    ∃ n₀ : ℕ, ∀ k q n : ℕ, 3 ≤ k → 2 ≤ q → n₀ ≤ n →
      expTower (k - 2) ((monotonePathNumber 3 q n : ℝ) / (3 * n ^ q)) ≤
        monotonePathNumber k q n := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (eventually_mul_pow_le 96 2 (by norm_num : (0 : ℝ) < 1 / 6))
  refine ⟨max 4 n₁, fun k q n hk hq hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set M : ℝ := (monotonePathNumber 3 q n : ℝ) with hM
  set y : ℝ := (n : ℝ) ^ q with hy
  have hy1 : 1 ≤ y := one_le_pow₀ hnR
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  -- `N_3(q, n)` is large
  have h1 : (96 * y) ^ 2 ≤ M := by
    refine le_trans ?_ (pow_le_monotonePathNumber_three hq hn4)
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hn₁ n ((le_max_right _ _).trans hn)) q)
    rw [mul_pow, mul_pow, hy, ← pow_mul, ← pow_mul, mul_comm q 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) (by positivity)
  set s := √M with hs
  have hs2 : s ^ 2 = M := Real.sq_sqrt hM0
  have hs1 : 96 * y ≤ s := Real.le_sqrt_of_sq_le h1
  set x := M / (3 * y) with hx
  have hxs : 32 * s ≤ x := by
    rw [hx, le_div_iff₀ (by positivity), ← hs2]
    nlinarith
  rcases hk.eq_or_lt with rfl | hk4
  · rw [show 3 - 2 = 1 from rfl, expTower_one, hx]
    exact div_le_self hM0 (by linarith)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  -- the first step
  have h2 : 2 * M + 1 ≤ 2 ^ (x / 4) := by
    have h3 : s ≤ 2 ^ (2 * s) := by
      have h4 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := 2 * s) (by linarith)
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at h4
      linarith
    have h4 : 4 ≤ s ^ 2 := by nlinarith
    calc 2 * M + 1 ≤ s ^ 4 := by rw [← hs2]; nlinarith
      _ ≤ (2 ^ (2 * s)) ^ 4 := pow_le_pow_left₀ (by linarith) h3 4
      _ = 2 ^ (8 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          congr 1
          push_cast
          ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h3 : (2 : ℝ) ^ (3 / 2 * x) ≤ monotonePathNumber 4 q n := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      (two_rpow_le_monotonePathNumber le_rfl hq1 hn1)
    rw [monotonePathNumber_two hq1 hn1]
    push_cast
    rw [← hM, ← hy, hx, show 3 / 2 * (M / (3 * y)) = M / (2 * y) by field_simp]
    exact div_le_div_of_nonneg_left hM0 (by linarith) (by linarith)
  have h4 : (2 ^ x + 2 * M + 1) * M ≤ monotonePathNumber 4 q n := by
    refine le_trans ?_ h3
    set u : ℝ := 2 ^ (x / 4) with hu
    have hu1 : 1 ≤ u := by linarith
    have hx4 : (2 : ℝ) ^ x = u ^ 4 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    have hx6 : (2 : ℝ) ^ (3 / 2 * x) = u ^ 6 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    rw [hx4, hx6]
    have h5 : u ≤ u ^ 4 := le_self_pow₀ hu1 (by norm_num)
    have h6 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
    calc (u ^ 4 + 2 * M + 1) * M ≤ (u ^ 4 + u ^ 4) * (u / 2) :=
          mul_le_mul (by linarith) (by linarith) hM0 (by positivity)
      _ = u ^ 5 := by ring
      _ ≤ u ^ 6 := h6
  have h5 := expTower_le_of_recursion (R := fun j => (monotonePathNumber (j + 2) q n : ℝ))
    (x := x) (by linarith) (fun j => by exact_mod_cast two_le_monotonePathNumber (by omega) hq1 hn1)
    (fun j => by
      rw [Real.rpow_natCast]
      exact_mod_cast monotonePathNumber_succ_le (k := j + 2) (by omega) hq1 hn1)
    (fun j => two_rpow_le_monotonePathNumber (k := j + 2) (by omega) hq1 hn1) h4 j
  have h6 : (2 : ℝ) ≤ monotonePathNumber (j + 1 + 2) q n := by
    exact_mod_cast two_le_monotonePathNumber (by omega) hq1 hn1
  have h7 := one_le_expTower (k := j + 2) (by omega) (show 1 ≤ x by linarith)
  refine le_trans ?_ h5
  rw [show j + 4 - 2 = j + 2 by omega]
  nlinarith

/-- The upper bound `N_k(q, n) ≤ t_{k - 1}(2 n^{q - 1})` for `k ≥ 3`. -/
theorem monotonePathNumber_le_expTower_mul_pow {k : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (monotonePathNumber k q n : ℝ) ≤ expTower (k - 1) (2 * n ^ (q - 1)) := by
  refine (monotonePathNumber_le_expTower hk (by omega) hn).trans ?_
  rw [show k - 1 = k - 2 + 1 by omega, expTower_succ' (by omega)]
  refine (strictMono_expTower _).monotone ?_
  rw [show (2 : ℝ) * n ^ (q - 1) = ((2 * n ^ (q - 1) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  exact_mod_cast monotonePathNumber_three_le hq hn

/-- **Corollary 3 of G. Moshkovitz and A. Shapira**, arXiv:1206.4001:
`t_{k - 1}(n^{q - 1} / (2 √q)) ≤ N_k(q, n) ≤ t_{k - 1}(2 n^{q - 1})` for `k ≥ 3`, `q ≥ 2` and all
sufficiently large `n`. The bound for `n` does not depend on `k` and `q`. -/
theorem exists_expTower_le_monotonePathNumber_le :
    ∃ n₀ : ℕ, ∀ k q n : ℕ, 3 ≤ k → 2 ≤ q → n₀ ≤ n →
      expTower (k - 1) (n ^ (q - 1) / (2 * √q)) ≤ monotonePathNumber k q n ∧
        monotonePathNumber k q n ≤ expTower (k - 1) (2 * n ^ (q - 1)) := by
  obtain ⟨n₁, hn₁⟩ := exists_expTower_le_monotonePathNumber
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1
    (eventually_mul_pow_le 3 1 (by norm_num : (0 : ℝ) < 1 / 24))
  refine ⟨max 4 (max n₁ n₂), fun k q n hk hq hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine ⟨le_trans ?_ (hn₁ k q n hk hq hn1), monotonePathNumber_le_expTower_mul_pow hk hq
    (by omega)⟩
  rw [show k - 1 = k - 2 + 1 by omega, expTower_succ' (by omega)]
  refine (strictMono_expTower _).monotone ?_
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  set A : ℝ := (n : ℝ) ^ (q - 1) / √q with hA
  have h1 : (3 : ℝ) * n ^ q ≤ 2 ^ (1 / 6 * A) := by
    have h2 := pow_le_pow_left₀ (by positivity) (hn₂ n hn2) q
    rw [pow_one, mul_pow, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le] at h2
    calc (3 : ℝ) * n ^ q ≤ 3 ^ q * n ^ q :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := h2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
          linarith [mul_div_four_le hq hn4])
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (two_rpow_le_monotonePathNumber_three (by omega) (by omega))
  rw [show (n : ℝ) ^ (q - 1) / (2 * √q) = 1 / 2 * A by rw [hA]; field_simp, mul_div_assoc]
  calc (2 : ℝ) ^ (1 / 2 * A) * (3 * n ^ q) ≤ 2 ^ (1 / 2 * A) * 2 ^ (1 / 6 * A) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ (2 / 3 * A) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        ring

/-- The lower bound for two colors with a number of vertices that does not depend on `k`. -/
theorem eventually_expTower_le_monotonePathNumber_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, 3 ≤ k →
      expTower (k - 1) ((2 - ε) * n) ≤ monotonePathNumber k 2 n := by
  obtain ⟨n₁, hn₁⟩ := exists_expTower_le_monotonePathNumber
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop 4, eventually_mul_pow_le 6 3 hε]
    with n hn1 hn4 h1 k hk
  refine le_trans ?_ (hn₁ k 2 n hk le_rfl hn1)
  rw [show k - 1 = k - 2 + 1 by omega, expTower_succ' (by omega)]
  refine (strictMono_expTower _).monotone ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ (by positivity), monotonePathNumber_three (by norm_num) (by omega),
    show 2 - 1 = 1 from rfl, partitionCount_one]
  have h2 : (4 : ℝ) ^ n ≤ 2 * n * (2 * n).choose n := by
    have := Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
    rw [Nat.centralBinom] at this
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ ((2 - ε) * n) * 2 ^ (ε * n) = 4 ^ n := by
    rw [← Real.rpow_add two_pos, show (2 - ε) * n + ε * n = 2 * n by ring,
      Real.rpow_mul two_pos.le, Real.rpow_natCast]
    norm_num
  have h4 : (0 : ℝ) < 2 ^ ((2 - ε) * n) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 h4.le
  rw [h3] at h5
  have h6 := h5.trans h2
  push_cast
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * n)
  nlinarith

/-- **Corollary 2 of G. Moshkovitz and A. Shapira**, *Ramsey theory, integer partitions and a new
proof of the Erdős–Szekeres theorem*, arXiv:1206.4001: `N_k(2, n) = t_{k - 1}((2 - o(1)) n)` for
every `k ≥ 3`. -/
theorem exists_monotonePathNumber_two_eq {k : ℕ} (hk : 3 ≤ k) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, (monotonePathNumber k 2 n : ℝ) = expTower (k - 1) ((2 - ε n) * n) := by
  classical
  have h1 : ∀ᶠ n : ℕ in atTop, ∃ x, expTower (k - 1) x = monotonePathNumber k 2 n := by
    filter_upwards [eventually_expTower_le_monotonePathNumber_two one_pos, eventually_ge_atTop 1]
      with n hn hn1
    have h2 := monotonePathNumber_le_expTower_mul_pow hk le_rfl hn1
    rw [show 2 - 1 = 1 from rfl, pow_one] at h2
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith : (2 - 1 : ℝ) * n ≤ 2 * n)
      (continuous_expTower (k - 1)).continuousOn ⟨hn k hk, h2⟩
    exact ⟨x, hx⟩
  let x (n : ℕ) : ℝ := if h : ∃ x, expTower (k - 1) x = monotonePathNumber k 2 n
    then h.choose else 0
  have h2 : ∀ᶠ n : ℕ in atTop, expTower (k - 1) (x n) = monotonePathNumber k 2 n := by
    filter_upwards [h1] with n hn
    simp only [x, dite_eq_left hn]
    exact hn.choose_spec
  refine ⟨fun n => 2 - x n / n, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [h2, eventually_expTower_le_monotonePathNumber_two (half_pos hδ),
      eventually_ge_atTop 1] with n hn hn' hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h3 := hn' k hk
    have h4 := monotonePathNumber_le_expTower_mul_pow hk le_rfl hn1
    rw [show 2 - 1 = 1 from rfl, pow_one, ← hn, (strictMono_expTower _).le_iff_le,
      ← div_le_iff₀ hn0] at h4
    rw [← hn, (strictMono_expTower _).le_iff_le, ← le_div_iff₀ hn0] at h3
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  · filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← hn, sub_sub_cancel, div_mul_cancel₀ _ hn0]

end Higher

/-! ### Cups and caps -/

section CupsAndCaps

open Incidences

/-- **The theorem of P. Erdős and G. Szekeres on cups and caps**, by the proof of G. Moshkovitz and
A. Shapira, arXiv:1206.4001, Section 2.1: a set of more than `C(2 n, n)` points
`(x, h x)`, no three of them on a line, contains `n + 2` points that form a cup or `n + 2` points
that form a cap. The proof colors the triples of points and uses `N_3(2, n) = C(2 n, n) + 1`. The
condition `TripleMono (IsLeftTurn h) S` says that the slopes increase along `S`. -/
theorem exists_cup_or_cap_of_monotonePathNumber (h : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (X : Finset ℝ)
    (hne : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z →
      (h y - h x) * (z - y) ≠ (h z - h y) * (y - x))
    (hX : (2 * n).choose n < #X) :
    (∃ S ⊆ X, #S = n + 2 ∧ TripleMono (IsLeftTurn h) S) ∨
      ∃ S ⊆ X, #S = n + 2 ∧ TripleMono (IsLeftTurn fun x => -h x) S := by
  classical
  let e := X.orderEmbOfFin rfl
  have he : ∀ i, e i ∈ X := fun i => orderEmbOfFin_mem X rfl i
  -- the color of a triple is `0` if it is a cup
  let c (s : Finset (Fin #X)) : Fin 2 :=
    if ∃ x y z, x < y ∧ y < z ∧ s = {x, y, z} ∧ IsLeftTurn h (e x) (e y) (e z) then 0 else 1
  have hc : ∀ x y z, x < y → y < z →
      (c {x, y, z} = 0 → IsLeftTurn h (e x) (e y) (e z)) ∧
        (c {x, y, z} = 1 → IsLeftTurn (fun x => -h x) (e x) (e y) (e z)) := by
    intro x y z hxy hyz
    constructor
    · intro h1
      by_contra hcon
      have h2 : ¬ ∃ x' y' z', x' < y' ∧ y' < z' ∧ ({x, y, z} : Finset (Fin #X)) = {x', y', z'} ∧
          IsLeftTurn h (e x') (e y') (e z') := by
        rintro ⟨x', y', z', hxy', hyz', hs, ht⟩
        have m1 : x' ∈ ({x, y, z} : Finset (Fin #X)) := by rw [hs]; simp
        have m2 : y' ∈ ({x, y, z} : Finset (Fin #X)) := by rw [hs]; simp
        have m3 : z' ∈ ({x, y, z} : Finset (Fin #X)) := by rw [hs]; simp
        simp only [mem_insert, mem_singleton] at m1 m2 m3
        have h3 : x' = x ∧ y' = y ∧ z' = z := by omega
        rw [h3.1, h3.2.1, h3.2.2] at ht
        exact hcon ht
      simp only [c, ite_eq_right h2] at h1
      exact absurd h1 (by decide)
    · intro h1
      have h2 : ¬ IsLeftTurn h (e x) (e y) (e z) := by
        intro ht
        have h3 : ∃ x' y' z', x' < y' ∧ y' < z' ∧ ({x, y, z} : Finset (Fin #X)) = {x', y', z'} ∧
          IsLeftTurn h (e x') (e y') (e z') := ⟨x, y, z, hxy, hyz, rfl, ht⟩
        simp only [c, ite_eq_left h3] at h1
        exact absurd h1 (by decide)
      have h3 := hne _ (he x) _ (he y) _ (he z) (e.strictMono hxy) (e.strictMono hyz)
      have h4 := lt_of_le_of_ne (not_lt.1 h2) h3.symm
      unfold IsLeftTurn
      linarith
  have hN : monotonePathNumber 3 2 n ≤ #X := by
    rw [monotonePathNumber_three (by norm_num) hn, show 2 - 1 = 1 from rfl, partitionCount_one]
    exact hX
  obtain ⟨x, hx, i, hi⟩ :=
    (forall_hasMonochromaticPath_iff (by norm_num) (by norm_num) hn).2 hN c
  have hxm : ∀ a b, a < b → b < n + 2 → e (x a) < e (x b) := fun a b hab hb =>
    e.strictMono (hx (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) hab)
  -- turns in the same direction extend along the path
  have key : ∀ T : ℝ → ℝ → ℝ → Prop, TripleTransitive T →
      (∀ j < n, T (e (x j)) (e (x (j + 1))) (e (x (j + 2)))) →
      ∃ S ⊆ X, #S = n + 2 ∧ TripleMono T S := by
    intro T hT hTx
    refine ⟨(range (n + 2)).image fun j => e (x j), fun s hs => ?_, ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hs
      exact he _
    · rw [card_image_of_injOn, card_range]
      intro a ha b hb hab
      have ha' := mem_range.1 (mem_coe.1 ha)
      have hb' := mem_range.1 (mem_coe.1 hb)
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact absurd hab (hxm a b h1 hb').ne
      · exact h1
      · exact absurd hab (hxm b a h1 ha').ne'
    · have h1 : ∀ m ≤ n, TripleMono T ((range (m + 2)).image fun j => e (x j)) := by
        intro m
        induction m with
        | zero => exact fun _ => tripleMono_of_card_le_two T (card_image_le.trans (by simp))
        | succ m ih =>
          intro hm
          rw [show m + 1 + 2 = m + 2 + 1 by ring, range_add_one, image_insert]
          have hle : ∀ a ≤ m + 1, e (x a) ≤ e (x (m + 1)) := by
            intro a ha
            rcases ha.lt_or_eq with h2 | rfl
            · exact (hxm a _ h2 (by omega)).le
            · exact le_rfl
          refine (ih (by omega)).insert_max hT (p := e (x (m + 1))) (q := e (x m))
            (mem_image_of_mem _ (mem_range.2 (by omega)))
            (mem_image_of_mem _ (mem_range.2 (by omega))) ?_ (hxm _ _ (by omega) (by omega)) ?_
            (hxm _ _ (by omega) (by omega)) (hTx m (by omega))
          · intro s hs
            obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
            exact hle a (by have := mem_range.1 ha; omega)
          · intro s hs hlt
            obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
            have h2 : a ≠ m + 1 := fun h => by subst h; exact lt_irrefl _ hlt
            have := mem_range.1 ha
            rcases (show a ≤ m by omega).lt_or_eq with h3 | rfl
            · exact (hxm a m h3 (by omega)).le
            · exact le_rfl
      exact h1 n le_rfl
  have hedge : ∀ j, (range 3).image (fun l => x (j + l)) = {x j, x (j + 1), x (j + 2)} := by
    intro j
    ext v
    simp only [mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      all_goals simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩]
  have hlt : ∀ j < n, x j < x (j + 1) ∧ x (j + 1) < x (j + 2) := fun j hj =>
    ⟨e.lt_iff_lt.1 (hxm _ _ (by omega) (by omega)), e.lt_iff_lt.1 (hxm _ _ (by omega) (by omega))⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine Or.inl (key _ (tripleTransitive_isLeftTurn h) fun j hj => ?_)
    exact (hc _ _ _ (hlt j hj).1 (hlt j hj).2).1 (by rw [← hedge]; exact hi j hj)
  · refine Or.inr (key _ (tripleTransitive_isLeftTurn _) fun j hj => ?_)
    exact (hc _ _ _ (hlt j hj).1 (hlt j hj).2).2 (by rw [← hedge]; exact hi j hj)

end CupsAndCaps

end TopComb
