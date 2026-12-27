module

public import TopComb.Laplacian.IndependenceSpectrumHomology

/-!
# Fractional quadratic packings and independence complexes

A fractional quadratic packing of a graph `G` is a function `f ≥ 0` on the vertices with
`∑_{u ~ v} f u (f u + f v) ≤ 1` for all vertices `v`. The number `ρ*_q(G)`
(`fractionalQuadraticPackingNumber`) is the supremum of `∑_v (f v)²` over all these functions.

`fractionalQuadraticPackingNumber_le_homologicalConnectivity`: **the homological connectivity of the
independence complex of `G` is at least `ρ*_q(G)`**. This is Theorem 1.6 of A. Lew, *Laplacian
eigenvalues of independence complexes via additive compound matrices* (arXiv:2307.14496). For the
vertex weights `(f v)²` the sum of the `m` largest eigenvalues of the weighted Laplacian matrix is
at most `m` by Gershgorin's theorem.
-/

@[expose] public section

noncomputable section

open Module Finset

open scoped ENNReal

namespace TopComb.Laplacian

open SetChain AdditiveCompound

variable {V : Type*} [Fintype V]

open Classical in
/-- A function `f ≥ 0` on the vertices of a graph is a **fractional quadratic packing** if
`∑_{u ~ v} f u (f u + f v) ≤ 1` for all vertices `v`. -/
structure IsFractionalQuadraticPacking (G : SimpleGraph V) (f : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ f v
  sum_le_one : ∀ v, ∑ u with G.Adj v u, f u * (f u + f v) ≤ 1

/-- The number `ρ*_q(G)`: the supremum of `∑_v (f v)²` over the fractional quadratic packings `f` of
`G`, as an extended nonnegative number. It is `⊤` if `G` has an isolated vertex. -/
def fractionalQuadraticPackingNumber (G : SimpleGraph V) : ℝ≥0∞ :=
  ⨆ f ∈ {f : V → ℝ | IsFractionalQuadraticPacking G f}, ENNReal.ofReal (∑ v, f v ^ 2)

variable [LinearOrder V] {G : SimpleGraph V} {f : V → ℝ}

/-- For the vertex weights `(f v)²` of a fractional quadratic packing `f` the sum of the `m` largest
eigenvalues of the weighted Laplacian matrix is at most `m`. -/
theorem IsFractionalQuadraticPacking.nthLargest_le (hf : IsFractionalQuadraticPacking G f) {m : ℕ}
    (hm : m ≤ Fintype.card V) :
    nthLargest (eigenvalueSums m (weightedLapMatrix G fun v => f v ^ 2)) 0 ≤ m := by
  classical
  rw [eigenvalueSums_congr (charpoly_weightedLapMatrix G fun v => sq_nonneg (f v))]
  refine nthLargest_eigenvalueSums_le_of_forall (isHermitian_symWeightedLapMatrix G _) hm
    fun σ hσ => ?_
  rw [← Finset.sum_add_distrib, ← hσ, Finset.cast_card]
  refine Finset.sum_le_sum fun u hu => le_trans ?_ (hf.sum_le_one u)
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [symWeightedLapMatrix, Matrix.of_apply, ite_eq_left rfl]
    exact Finset.sum_congr (by congr!) fun v _ => sq (f v)
  · rw [Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_univ_sum_of_nonneg
      (s := σᶜ) (f := fun v => if G.Adj u v then f v * f u else 0) fun v => ?_)
    · have huv : u ≠ v := fun h => Finset.mem_compl.1 hv (h ▸ hu)
      rw [symWeightedLapMatrix, Matrix.of_apply, ite_eq_right huv]
      by_cases h : G.Adj u v
      · rw [ite_eq_left h, ite_eq_left h, abs_neg, ← mul_pow, Real.sqrt_sq_eq_abs, abs_abs,
          abs_of_nonneg (mul_nonneg (hf.nonneg u) (hf.nonneg v)), mul_comm]
      · rw [ite_eq_right h, ite_eq_right h, abs_zero]
    · split_ifs
      · exact mul_nonneg (hf.nonneg v) (hf.nonneg u)
      · exact le_rfl

/-- If `G` has a fractional quadratic packing `f` with `∑_v (f v)² > j`, then the reduced homology
of the independence complex of `G` vanishes in degree `j - 1`. -/
theorem IsFractionalQuadraticPacking.acyc (hf : IsFractionalQuadraticPacking G f) {j : ℕ}
    (hj : j < ∑ v, f v ^ 2) : Acyc ℝ (cliqueFaces Gᶜ univ) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hV : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hj
    exact acyc_zero ℝ (singleton_mem_indep G (Classical.arbitrary V))
  · exact acyc_indep_of_nthLargest_lt G (fun v => sq_nonneg (f v)) hj0 fun hm =>
      (hf.nthLargest_le hm).trans_lt hj

/-- **Fractional quadratic packings and homological connectivity**: the homological connectivity of
the independence complex of a graph `G` is at least `ρ*_q(G)`. Theorem 1.6 of arXiv:2307.14496. -/
theorem fractionalQuadraticPackingNumber_le_homologicalConnectivity (G : SimpleGraph V) :
    fractionalQuadraticPackingNumber G ≤
      (homologicalConnectivity (cliqueFaces Gᶜ univ) : ℝ≥0∞) :=
  iSup₂_le fun _ hf => le_homologicalConnectivity_of_forall fun j hj =>
    IsFractionalQuadraticPacking.acyc hf (by
      rw [← ENNReal.ofReal_natCast] at hj
      exact ENNReal.ofReal_lt_ofReal_iff'.1 hj |>.1)

end TopComb.Laplacian
