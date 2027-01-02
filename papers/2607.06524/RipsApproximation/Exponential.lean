module

public import RipsApproximation.GraphSpaces
public import TopComb.Simplicial.CrossPolytopeCycles
public import TopComb.Simplicial.BoundaryCycles
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The exponential lower bounds for `c < √2`

* `RipsApproximation.pow_le_structureRank_rips`, `RipsApproximation.pow_le_structureRank_cech`: the
  ranks of the structure maps `1 ≤ c²` in the homology of the two filtrations of `Z_{p,m}`, in the
  degrees `p - 1` and `2p - 2`.
* `RipsApproximation.theorem_3_3_i`, `RipsApproximation.theorem_3_3_ii`: Theorem 3.3 of
  arXiv:2607.06524.
* `RipsApproximation.corollary_3_11_i`, `RipsApproximation.corollary_3_11_ii`: Corollary 3.11, the
  bounds for the intrinsic Čech filtration.
-/

open CategoryTheory TopComb
open scoped NNReal

namespace RipsApproximation

universe u

theorem sq_lt_two_of_lt_sqrt_two {c : ℝ≥0} (h : c < NNReal.sqrt 2) : c ^ 2 < 2 :=
  calc c ^ 2 < NNReal.sqrt 2 ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
    _ = 2 := NNReal.sq_sqrt 2

/-- The vertex `c` of the `j`-th part. -/
def vertex (n m : ℕ) (j : Fin (n + 2)) (c : Fin (m + 1)) : multipartiteSpace n m :=
  ((j, c) : Fin (n + 2) × Fin (m + 1))

theorem mem_ripsComplexAt_of_coe_eq_range {n m : ℕ} {s : Fin (n + 2) → Fin (m + 1)}
    {σ : Finset (multipartiteSpace n m)}
    (hσ : (σ : Set (multipartiteSpace n m)) = Set.range fun j => vertex n m j (s j)) :
    σ ∈ ripsComplexAt (multipartiteSpace n m) 1 := by
  refine (mem_ripsComplexAt_multipartiteSpace le_rfl one_lt_two).2 ⟨?_, ?_⟩
  · rw [← Finset.coe_nonempty, hσ]
    exact Set.range_nonempty _
  · rw [hσ]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg (fun j => vertex n m j (s j)) h

variable (k : Type u) [Field k] {c : ℝ≥0}

/-- The rank of `H_{p-1}(VR(Z_{p,m+1})_1) → H_{p-1}(VR(Z_{p,m+1})_{c²})` is at least `m ^ p`, for
`p = n + 2` and `1 ≤ c < √2`. -/
theorem pow_le_structureRank_rips (hc : 1 ≤ c) (hc' : c < NNReal.sqrt 2) (n m : ℕ) :
    m ^ (n + 2) ≤
      structureRank (homology k (rips (multipartiteSpace n m)) (n + 1)) (le_sq_mul hc 1) := by
  have h₁ : 1 ≤ c ^ 2 * 1 := le_sq_mul hc 1
  have h₂ : c ^ 2 * 1 < 2 := by rw [mul_one]; exact sq_lt_two_of_lt_sqrt_two hc'
  have hfin : Finite ((rips (multipartiteSpace n m)).obj 1).carrier :=
    inferInstanceAs (Finite (Fin (n + 2) × Fin (m + 1)))
  refine SimplicialComplexCat.pow_le_finrank_range_homology_map k (n := n) (m := m)
    ((rips (multipartiteSpace n m)).map (homOfLE h₁)) (vertex n m) part
    (fun _ _ hσ => mem_ripsComplexAt_of_coe_eq_range hσ)
    (fun σ hσ => ((mem_ripsComplexAt_multipartiteSpace h₁ h₂).1 hσ).2) (fun _ _ => rfl)
    fun _ _ _ h => congrArg (Prod.snd (α := Fin (n + 2))) h

/-- The rank of `H_{2p-2}(I(Z_{p,m+1})_1) → H_{2p-2}(I(Z_{p,m+1})_{c²})` is at least `m ^ p`, for
`p = n + 2` and `1 ≤ c < √2`. -/
theorem pow_le_structureRank_cech (hc : 1 ≤ c) (hc' : c < NNReal.sqrt 2) (n m : ℕ) :
    m ^ (n + 2) ≤
      structureRank (homology k (cech (multipartiteSpace n m)) (2 * n + 2)) (le_sq_mul hc 1) := by
  have h₁ : 1 ≤ c ^ 2 * 1 := le_sq_mul hc 1
  have h₂ : c ^ 2 * 1 < 2 := by rw [mul_one]; exact sq_lt_two_of_lt_sqrt_two hc'
  have hfin : Finite ((cech (multipartiteSpace n m)).obj 1).carrier :=
    inferInstanceAs (Finite (Fin (n + 2) × Fin (m + 1)))
  exact SimplicialComplexCat.pow_le_finrank_range_homology_map_of_subsingleton k (n := 2 * n + 1)
    (m := m) (by ring) ((cech (multipartiteSpace n m)).map (homOfLE h₁))
    (vertex n m) part
    (fun σ hne hσ => (mem_cechComplexAt_multipartiteSpace le_rfl one_lt_two).2 ⟨hne, hσ⟩)
    (fun σ hσ => ((mem_cechComplexAt_multipartiteSpace h₁ h₂).1 hσ).2) (fun _ _ => rfl)
    fun _ _ _ h => congrArg (Prod.snd (α := Fin (n + 2))) h

/-! ### The two families -/

/-- The space `X_n` of Theorem 3.3 (i), for `n ≥ 2`: the vertex set of the complete `n`-partite
graph with parts of size `5`, with the shortest path metric. -/
noncomputable def spaceX (n : ℕ) : FiniteMetricSpace := multipartiteSpace (n - 2) 4

/-- The space `Y_n` of Theorem 3.3 (ii), for `i ≥ 1` and `n ≥ 1`: the vertex set of the complete
`(i + 1)`-partite graph with parts of size `n`, with the shortest path metric. -/
noncomputable def spaceY (i n : ℕ) : FiniteMetricSpace := multipartiteSpace (i - 1) (n - 1)

theorem card_spaceX {n : ℕ} (hn : 2 ≤ n) : (spaceX n).card = 5 * n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [spaceX, card_multipartiteSpace, Nat.add_sub_cancel]
  ring

theorem card_spaceY {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) : (spaceY i n).card = (i + 1) * n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [spaceY, card_multipartiteSpace, Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem rpow_card_spaceX {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) = (4 ^ n : ℕ) := by
  rw [card_spaceX hn, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num),
    Real.rpow_natCast]
  norm_num

theorem pow_card_spaceY {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) :
    (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) = ((n - 1) ^ (i + 1) : ℕ) := by
  have h : (i + 1 : ℝ) ≠ 0 := by positivity
  rw [card_spaceY hi hn]
  push_cast [hn]
  rw [mul_div_cancel_left₀ _ h]

/-- The estimate `(|Y_n| / (i + 1) - 1)^(i + 1) = Ω(|Y_n|^(i + 1))` of Theorem 3.3 (ii) and
Corollary 3.11 (2) of arXiv:2607.06524, with the constant `(2 (i + 1))^(-(i + 1))`, for `n ≥ 2`. -/
theorem mul_pow_card_spaceY_le {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n) :
    (1 / (2 * (i + 1) : ℝ)) ^ (i + 1) * ((spaceY i n).card : ℝ) ^ (i + 1) ≤
      (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) := by
  have h : (i + 1 : ℝ) ≠ 0 := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [card_spaceY hi (by omega), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  push_cast
  rw [mul_div_cancel_left₀ _ h, mul_comm 2 (i + 1 : ℝ), one_div, mul_inv, mul_assoc,
    mul_left_comm, inv_mul_cancel_left₀ h]
  linarith

/-- The rank in degree `n - 1` for the Vietoris–Rips filtration of `X_n`. -/
theorem le_structureRank_rips_spaceX {n : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) (hc' : c < NNReal.sqrt 2) :
    (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤
      structureRank (homology k (rips (spaceX n)) (n - 1)) (le_sq_mul hc 1) := by
  rw [rpow_card_spaceX hn, Nat.cast_le]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact pow_le_structureRank_rips k hc hc' n 4

/-- The rank in degree `i` for the Vietoris–Rips filtration of `Y_n`. -/
theorem le_structureRank_rips_spaceY {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hc' : c < NNReal.sqrt 2) :
    (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤
      structureRank (homology k (rips (spaceY i n)) i) (le_sq_mul hc 1) := by
  rw [pow_card_spaceY hi hn, Nat.cast_le]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact pow_le_structureRank_rips k hc hc' i (n - 1)

/-- The rank in degree `2n - 2` for the intrinsic Čech filtration of `X_n`. -/
theorem le_structureRank_cech_spaceX {n : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) (hc' : c < NNReal.sqrt 2) :
    (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤
      structureRank (homology k (cech (spaceX n)) (2 * n - 2)) (le_sq_mul hc 1) := by
  rw [rpow_card_spaceX hn, Nat.cast_le]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact pow_le_structureRank_cech k hc hc' n 4

/-- The rank in degree `2i` for the intrinsic Čech filtration of `Y_n`. -/
theorem le_structureRank_cech_spaceY {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hc' : c < NNReal.sqrt 2) :
    (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤
      structureRank (homology k (cech (spaceY i n)) (2 * i)) (le_sq_mul hc 1) := by
  rw [pow_card_spaceY hi hn, Nat.cast_le]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact pow_le_structureRank_cech k hc hc' i (n - 1)

/-- **Theorem 3.3 (i) of arXiv:2607.06524**. For `n ≥ 2` the metric space `X_n` has `5n` points, and
for every `c ∈ [1, √2)` every finitely presented `c`-approximation to the Vietoris–Rips filtration
of `X_n` has size at least `4^(|X_n|/5)`. The bound is the rank of a structure map of the homology
in degree `n - 1`. -/
theorem theorem_3_3_i {n : ℕ} (hn : 2 ≤ n) :
    (spaceX n).card = 5 * n ∧ ∀ (c : ℝ≥0) (hc : 1 ≤ c), c < NNReal.sqrt 2 →
      (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤
          structureRank (homology k (rips (spaceX n)) (n - 1)) (le_sq_mul hc 1) ∧
        ∀ F : ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F → IsApproximation k hc F (rips (spaceX n)) →
          (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤ size k F :=
  ⟨card_spaceX hn, fun _ hc hc' => ⟨le_structureRank_rips_spaceX k hn hc hc', fun _ hF h =>
    (le_structureRank_rips_spaceX k hn hc hc').trans
      (Nat.cast_le.2 (h.structureRank_le hF (n - 1) 1))⟩⟩

/-- **Theorem 3.3 (ii) of arXiv:2607.06524**. For `i ≥ 1` and `n ≥ 1` the metric space `Y_n` has
`(i + 1) n` points, and for every `c ∈ [1, √2)` every finitely presented `c`-approximation to the
Vietoris–Rips filtration of `Y_n` has size at least `(|Y_n| / (i + 1) - 1)^(i + 1)`. The bound is
the rank of a structure map of the homology in degree `i`. -/
theorem theorem_3_3_ii {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) :
    (spaceY i n).card = (i + 1) * n ∧ ∀ (c : ℝ≥0) (hc : 1 ≤ c), c < NNReal.sqrt 2 →
      (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤
          structureRank (homology k (rips (spaceY i n)) i) (le_sq_mul hc 1) ∧
        ∀ F : ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F → IsApproximation k hc F (rips (spaceY i n)) →
          (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤ size k F :=
  ⟨card_spaceY hi hn, fun _ hc hc' => ⟨le_structureRank_rips_spaceY k hi hn hc hc', fun _ hF h =>
    (le_structureRank_rips_spaceY k hi hn hc hc').trans
      (Nat.cast_le.2 (h.structureRank_le hF i 1))⟩⟩

/-- **Corollary 3.11 (1) of arXiv:2607.06524**. For `n ≥ 2` and `c ∈ [1, √2)` every finitely
presented `c`-approximation to the intrinsic Čech filtration of `X_n` has size at least
`4^(|X_n|/5)`, where `|X_n| = 5n`. The bound is the rank of a structure map of the homology in
degree `2n - 2`. -/
theorem corollary_3_11_i {n : ℕ} (hn : 2 ≤ n) :
    (spaceX n).card = 5 * n ∧ ∀ (c : ℝ≥0) (hc : 1 ≤ c), c < NNReal.sqrt 2 →
      (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤
          structureRank (homology k (cech (spaceX n)) (2 * n - 2)) (le_sq_mul hc 1) ∧
        ∀ F : ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F → IsApproximation k hc F (cech (spaceX n)) →
          (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤ size k F :=
  ⟨card_spaceX hn, fun _ hc hc' => ⟨le_structureRank_cech_spaceX k hn hc hc', fun _ hF h =>
    (le_structureRank_cech_spaceX k hn hc hc').trans
      (Nat.cast_le.2 (h.structureRank_le hF (2 * n - 2) 1))⟩⟩

/-- **Corollary 3.11 (2) of arXiv:2607.06524**. For `i ≥ 1`, `n ≥ 1` and `c ∈ [1, √2)` every
finitely presented `c`-approximation to the intrinsic Čech filtration of `Y_n` has size at least
`(|Y_n| / (i + 1) - 1)^(i + 1)`, where `|Y_n| = (i + 1) n`. The bound is the rank of a structure map
of the homology in degree `2i`. -/
theorem corollary_3_11_ii {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) :
    (spaceY i n).card = (i + 1) * n ∧ ∀ (c : ℝ≥0) (hc : 1 ≤ c), c < NNReal.sqrt 2 →
      (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤
          structureRank (homology k (cech (spaceY i n)) (2 * i)) (le_sq_mul hc 1) ∧
        ∀ F : ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F → IsApproximation k hc F (cech (spaceY i n)) →
          (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤ size k F :=
  ⟨card_spaceY hi hn, fun _ hc hc' => ⟨le_structureRank_cech_spaceY k hi hn hc hc', fun _ hF h =>
    (le_structureRank_cech_spaceY k hi hn hc hc').trans
      (Nat.cast_le.2 (h.structureRank_le hF (2 * i) 1))⟩⟩

end RipsApproximation
