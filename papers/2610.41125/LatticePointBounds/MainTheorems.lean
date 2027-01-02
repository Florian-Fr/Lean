module

public import LatticePointBounds.Defs
public import Mathlib.Data.Nat.Choose.Cast
public import TopComb.GeometryOfNumbers.InteriorLatticePoints
public import TopComb.GeometryOfNumbers.LatticeSimplexCounts
public import TopComb.GeometryOfNumbers.SuccessiveMinimaVolume

/-!
# The bounds for the number of lattice points

The results of Section 1 of arXiv:2610.41125 for a convex body `K` and a lattice `Λ` in `ℝ^n`, with
`λ_i = λ_i(K_s, Λ)` and `G(S) = #(S ∩ Λ)`.

* `equation_1_1_left`, `equation_1_1_right`: Minkowski's second theorem;
* `theorem_1_1`, `theorem_1_1_eq_iff`: the upper bound for `G(K)` and the case of equality;
* `upper_bound_by_minima`: the consequence `G(K) ≤ ∏ i, (2 / λ_i + i)`;
* `theorem_1_2`, `corollary_1_3`: the lower bounds for `G(int K)`;
* `corollary_1_3_bound_le`, `corollary_1_3_bound_eq_iff`: the second bound is at most the first
  one, and for `n ≥ 1` they agree exactly when the first `n - 1` successive minima are equal;
* `isConvexBody_simplex`: the simplices `t + m conv {0, b_1, …, b_n}` are convex bodies;
* `theorem_1_4`, `theorem_1_4_eq`: the product bound in the plane, and its equality for simplices;
* `LowerBoundConjecture`, `SymmetricBoundConjecture`: the two lower bounds of Conjecture 1.1;
* `lowerBoundConjecture_of_le_two`: the first one holds for `n ≤ 2`.
-/

@[expose] public section

open MeasureTheory Module Finset TopComb.GeometryOfNumbers
open scoped Pointwise

namespace LatticePointBounds

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
  [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- The lower bound (1.4) of Conjecture 1.1 of arXiv:2610.41125 in dimension `n`. -/
def LowerBoundConjecture (n : ℕ) : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ], IsConvexBody K → succMin Λ K n ≤ 2 / n →
      volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, (1 - i * succMin Λ K i / 2) ≤
        (interior K ∩ Λ).ncard

/-- The lower bound (1.5) for symmetric bodies of Conjecture 1.1 of arXiv:2610.41125 in
dimension `n`. -/
def SymmetricBoundConjecture (n : ℕ) : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ], IsConvexBody K → K = -K → succMin Λ K n ≤ 2 →
      volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, (1 - succMin Λ K i / 2) ≤
        (interior K ∩ Λ).ncard

/-- **Minkowski's second theorem**, the left inequality in (1.1) of arXiv:2610.41125. -/
theorem equation_1_1_left (hK : IsConvexBody K) :
    2 ^ n / (n.factorial : ℝ) ≤
      volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, succMin Λ K i := by
  rw [prod_Icc_eq]
  exact le_volume_mul_prod_successiveMin hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ

/-- **Minkowski's second theorem**, the right inequality in (1.1) of arXiv:2610.41125. -/
theorem equation_1_1_right (hK : IsConvexBody K) :
    volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, succMin Λ K i ≤ 2 ^ n := by
  rw [prod_Icc_eq]
  exact volume_mul_prod_successiveMin_le hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ

private theorem prod_upper (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin n))) : ∏ i ∈ Icc 1 n, (1 + i * succMin Λ K i / 2) =
      ∏ j : Fin n, (1 + ((j : ℝ) + 1) * successiveMin Λ (halfDifference K) j / 2) := by
  rw [prod_Icc_eq fun i => 1 + (i : ℝ) * succMin Λ K i / 2]
  exact prod_congr rfl fun j _ => by rw [succMin_add_one]; push_cast; rfl

/-- **Theorem 1.1 of arXiv:2610.41125** (the upper bound (1.3) of Conjecture 1.1):
`G(K, Λ) ≤ vol K / det Λ * ∏ i, (1 + i λ_i / 2)`. -/
theorem theorem_1_1 (hK : IsConvexBody K) : ((K ∩ Λ).ncard : ℝ) ≤
    volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, (1 + i * succMin Λ K i / 2) := by
  rw [prod_upper]
  exact ncard_inter_lattice_le hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ

/-- **The case of equality in Theorem 1.1 of arXiv:2610.41125**: equality holds if and only if
`K = t + m conv {0, b_1, …, b_n}` for a lattice point `t`, a positive integer `m` and a basis
`b_1, …, b_n` of `Λ`. -/
theorem theorem_1_1_eq_iff (hK : IsConvexBody K) : ((K ∩ Λ).ncard : ℝ) =
      volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, (1 + i * succMin Λ K i / 2) ↔
    ∃ t ∈ Λ, ∃ m : ℕ, 0 < m ∧ ∃ b : Basis (Fin n) ℤ Λ, K = t +ᵥ (m : ℝ) •
      convexHull ℝ (insert 0 (Set.range fun i => (b i : EuclideanSpace ℝ (Fin n)))) := by
  rw [prod_upper]
  exact ncard_inter_lattice_eq_iff hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ

/-- **The consequence of Theorem 1.1 of arXiv:2610.41125** for the successive minima alone:
`G(K, Λ) ≤ ∏ i, (2 / λ_i + i)`. -/
theorem upper_bound_by_minima (hK : IsConvexBody K) :
    ((K ∩ Λ).ncard : ℝ) ≤ ∏ i ∈ Icc 1 n, (2 / succMin Λ K i + i) := by
  rw [prod_Icc_eq fun i => 2 / succMin Λ K i + (i : ℝ)]
  refine (ncard_inter_lattice_le_prod_add hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ).trans_eq
    (prod_congr rfl fun j _ => ?_)
  rw [succMin_add_one]; push_cast; rfl

/-- **Theorem 1.2 of arXiv:2610.41125**:
`G(int K, Λ) ≥ vol K / det Λ * (1 - n / 4 * ∑ i < n, λ_i - n / 2 * λ_n)`. -/
theorem theorem_1_2 (hK : IsConvexBody K) : volume.real K / ZLattice.covolume Λ *
      (1 - n / 4 * ∑ i ∈ Icc 1 (n - 1), succMin Λ K i - n / 2 * succMin Λ K n) ≤
    (interior K ∩ Λ).ncard := by
  rw [sum_Icc_eq]
  exact ncard_interior_inter_lattice_ge hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ

/-- **Corollary 1.3 of arXiv:2610.41125**:
`G(int K, Λ) ≥ vol K / det Λ * (1 - 1 / 2 * ∑ i, i λ_i)`. -/
theorem corollary_1_3 (hK : IsConvexBody K) : volume.real K / ZLattice.covolume Λ *
      (1 - 1 / 2 * ∑ i ∈ Icc 1 n, i * succMin Λ K i) ≤ (interior K ∩ Λ).ncard := by
  rw [sum_Icc_eq fun i => (i : ℝ) * succMin Λ K i]
  have h := ncard_interior_inter_lattice_ge_sum hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ
  simpa only [succMin_add_one, Nat.cast_add, Nat.cast_one] using h

/-- **Theorem 1.4 of arXiv:2610.41125**: if `n = 2` and `λ_2 ≤ 1`, then
`G(int K, Λ) ≥ vol K / det Λ * (1 - λ_1 / 2) * (1 - λ_2)`. -/
theorem theorem_1_4 {K : Set (EuclideanSpace ℝ (Fin 2))}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hK : IsConvexBody K) (h : succMin Λ K 2 ≤ 1) :
    volume.real K / ZLattice.covolume Λ * (1 - succMin Λ K 1 / 2) * (1 - succMin Λ K 2) ≤
      (interior K ∩ Λ).ncard :=
  ncard_interior_inter_lattice_ge_planar hK.1 hK.2.1 hK.2.2 finrank_euclideanSpace_fin Λ
    (by exact_mod_cast h)

/-- The simplex `t + m conv {0, b_1, …, b_n}` is a convex body. -/
theorem isConvexBody_simplex (b : Basis (Fin n) ℤ Λ) (t : EuclideanSpace ℝ (Fin n)) {m : ℕ}
    (hm : 0 < m) : IsConvexBody (t +ᵥ (m : ℝ) •
      convexHull ℝ (insert 0 (Set.range fun i => (b i : EuclideanSpace ℝ (Fin n))))) := by
  refine ⟨isCompact_simplex b t, ((convex_convexHull ℝ _).smul _).vadd _, ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨x, hx⟩ := (isAntiBlocking_cornerSimplex (ι := Fin n) hm').interior_nonempty
  have h1 : (b.ofZLatticeBasis ℝ Λ).equivFun t +ᵥ x ∈ interior ((b.ofZLatticeBasis ℝ Λ).equivFun t
      +ᵥ cornerSimplex (Fin n) m) := by
    rw [interior_vadd]; exact Set.vadd_mem_vadd_set hx
  rw [← image_equivFun_simplex b t hm', ← image_equivFun_interior] at h1
  obtain ⟨y, hy, -⟩ := h1
  exact ⟨y, hy⟩

/-- **The equality in Theorem 1.4 of arXiv:2610.41125** for `m conv {0, b_1, b_2}`, where
`b_1, b_2` is a basis of `Λ` and `m ≥ 2`; these bodies satisfy `λ_2 ≤ 1`. -/
theorem theorem_1_4_eq {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis (Fin 2) ℤ Λ) {m : ℕ} (hm : 2 ≤ m)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : K = (m : ℝ) •
      convexHull ℝ {0, (b 0 : EuclideanSpace ℝ (Fin 2)), (b 1 : EuclideanSpace ℝ (Fin 2))}) :
    IsConvexBody K ∧ succMin Λ K 2 ≤ 1 ∧
      ((interior K ∩ Λ).ncard : ℝ) =
        volume.real K / ZLattice.covolume Λ * (1 - succMin Λ K 1 / 2) * (1 - succMin Λ K 2) := by
  have h0 : K = (0 : EuclideanSpace ℝ (Fin 2)) +ᵥ (m : ℝ) •
      convexHull ℝ (insert 0 (Set.range fun i => (b i : EuclideanSpace ℝ (Fin 2)))) := by
    rw [hK, zero_vadd]
    congr 2
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  have hm0 : 0 < m := by omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : succMin Λ K 1 = 2 / m := by rw [h0]; exact successiveMin_simplex b 0 hm0 0
  have h2 : succMin Λ K 2 = 2 / m := by rw [h0]; exact successiveMin_simplex b 0 hm0 1
  have h3 : volume.real K / ZLattice.covolume Λ = (m : ℝ) ^ 2 / (2).factorial := by
    rw [h0]; exact volume_simplex b 0 hm0
  have h4 : (interior K ∩ Λ).ncard = (m - 1).choose 2 := by
    rw [h0]; exact ncard_interior_simplex b (zero_mem Λ) hm0
  refine ⟨h0 ▸ isConvexBody_simplex b 0 hm0, ?_, ?_⟩
  · rw [h2, div_le_one (by linarith)]; exact hm'
  · rw [h1, h2, h3, h4, Nat.cast_choose_two, Nat.cast_sub (by omega)]
    have : (m : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial]
    push_cast
    field_simp
    ring

/-- The bound (1.4) of Conjecture 1.1 of arXiv:2610.41125 holds in the dimensions `n ≤ 2`. -/
theorem lowerBoundConjecture_of_le_two (hn : n ≤ 2) : LowerBoundConjecture n := by
  intro K Λ _ _ hK h
  interval_cases n
  · simpa using corollary_1_3 (Λ := Λ) hK
  · simpa [mul_div_right_comm] using corollary_1_3 (Λ := Λ) hK
  · have h1 := theorem_1_4 (Λ := Λ) hK (by simpa using h)
    have h2 : Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
    rw [h2, prod_pair (by norm_num), ← mul_assoc]
    simpa using h1

/-- The numbers `i - (k + 1) / 2`, `1 ≤ i ≤ k`, have the sum `0`. -/
private theorem sum_centered (k : ℕ) : ∑ i ∈ Icc 1 k, ((i : ℝ) - (k + 1) / 2) = 0 := by
  have h (m : ℕ) : ∑ i ∈ Icc 1 m, ((i : ℝ) - (k + 1) / 2) = m * (m - k) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  rw [h, sub_self]; simp

/-- The difference of the factors in Theorem 1.2 and Corollary 1.3, in terms of the differences
`l i - l ((k + 1) / 2)`. -/
private theorem bound_sub_bound (l : ℕ → ℝ) (k : ℕ) :
    1 - (k + 1 : ℕ) / 4 * ∑ i ∈ Icc 1 k, l i - (k + 1 : ℕ) / 2 * l (k + 1) -
        (1 - 1 / 2 * ∑ i ∈ Icc 1 (k + 1), (i : ℝ) * l i) =
      1 / 2 * ∑ i ∈ Icc 1 k, ((i : ℝ) - (k + 1) / 2) * (l i - l ((k + 1) / 2)) := by
  have h2 : ∑ i ∈ Icc 1 k, ((i : ℝ) - (k + 1) / 2) * l i =
      ∑ i ∈ Icc 1 k, (i : ℝ) * l i - (k + 1) / 2 * ∑ i ∈ Icc 1 k, l i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [mul_sub _ (l _)]
  rw [sum_sub_distrib, ← sum_mul, sum_centered, zero_mul, sub_zero, h2,
    sum_Icc_succ_top (by omega)]
  push_cast
  ring

private theorem centered_nonneg {l : ℕ → ℝ} {k : ℕ}
    (hl : ∀ {i j : ℕ}, i ≤ j → 1 ≤ j → j ≤ k → l i ≤ l j) {i : ℕ} (hi : i ∈ Icc 1 k) :
    0 ≤ ((i : ℝ) - (k + 1) / 2) * (l i - l ((k + 1) / 2)) := by
  obtain ⟨h5, h6⟩ := mem_Icc.1 hi
  rcases le_total i ((k + 1) / 2) with h7 | h7
  · have h8 : (2 * i : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 2 * i ≤ k + 1)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (sub_nonpos.2 (hl h7 (by omega) (by omega)))
  · rcases h7.eq_or_lt with h8 | h8
    · simp [h8]
    · have h9 : (k + 1 : ℝ) ≤ 2 * i := by exact_mod_cast (by omega : k + 1 ≤ 2 * i)
      exact mul_nonneg (by linarith) (sub_nonneg.2 (hl h7 h5 h6))

/-- **The comparison of Theorem 1.2 and Corollary 1.3 of arXiv:2610.41125**: the lower bound in
Corollary 1.3 is at most the lower bound in Theorem 1.2. -/
theorem corollary_1_3_bound_le (hK : IsConvexBody K) :
    volume.real K / ZLattice.covolume Λ * (1 - 1 / 2 * ∑ i ∈ Icc 1 n, i * succMin Λ K i) ≤
      volume.real K / ZLattice.covolume Λ *
        (1 - n / 4 * ∑ i ∈ Icc 1 (n - 1), succMin Λ K i - n / 2 * succMin Λ K n) := by
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg measureReal_nonneg (ZLattice.covolume_pos Λ volume).le)
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, ← sub_nonneg, bound_sub_bound]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i hi => centered_nonneg
      (fun hij h1 hj => succMin_mono hK hij h1 (by rw [finrank_euclideanSpace_fin]; omega)) hi)

/-- **The case of equality in the comparison of Theorem 1.2 and Corollary 1.3 of
arXiv:2610.41125**: for `n ≥ 1` the two lower bounds agree if and only if `λ_1 = ⋯ = λ_{n-1}`. -/
theorem corollary_1_3_bound_eq_iff (hn : 1 ≤ n) (hK : IsConvexBody K) :
    volume.real K / ZLattice.covolume Λ * (1 - 1 / 2 * ∑ i ∈ Icc 1 n, i * succMin Λ K i) =
      volume.real K / ZLattice.covolume Λ *
        (1 - n / 4 * ∑ i ∈ Icc 1 (n - 1), succMin Λ K i - n / 2 * succMin Λ K n) ↔
    ∀ i ∈ Icc 1 (n - 1), ∀ j ∈ Icc 1 (n - 1), succMin Λ K i = succMin Λ K j := by
  have hV : volume.real K / ZLattice.covolume Λ ≠ 0 := by
    intro h
    have h1 := equation_1_1_left (Λ := Λ) hK
    rw [h, zero_mul] at h1
    exact absurd h1 (not_le.2 (by positivity))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mul_right_inj' hV, Nat.add_sub_cancel, eq_comm, ← sub_eq_zero, bound_sub_bound,
    mul_eq_zero_iff_left (by norm_num), sum_eq_zero_iff_of_nonneg fun i hi => centered_nonneg
      (fun hij h1 hj => succMin_mono hK hij h1 (by rw [finrank_euclideanSpace_fin]; omega)) hi]
  set l := succMin Λ K
  constructor
  · intro h
    have h5 (i : ℕ) (hi : i ∈ Icc 1 k) : l i = l ((k + 1) / 2) := by
      rcases mul_eq_zero.1 (h i hi) with h6 | h6
      · have h7 : ((2 * i : ℕ) : ℝ) = (k + 1 : ℕ) := by push_cast; linarith
        have h8 : 2 * i = k + 1 := by exact_mod_cast h7
        congr 1
        omega
      · linarith
    exact fun i hi j hj => (h5 i hi).trans (h5 j hj).symm
  · intro h i hi
    have h5 := mem_Icc.1 hi
    rw [h i hi ((k + 1) / 2) (mem_Icc.2 ⟨by omega, by omega⟩), sub_self, mul_zero]

end LatticePointBounds
