module

public import SignRank.GHD
public import TopComb.BorsukUlamSignRank

@[expose] public section

/-!
# The logarithmic lower bound for Gap Hamming Distance and sign rank with margin

Two results of H. Hatami, K. Hosseini and X. Meng, *A Borsuk-Ulam lower bound for sign-rank and its
applications*, Proc. 55th ACM Symposium on Theory of Computing (2023), in terms of `signRank`.

* `ghd_log_bound`: `rank^±(GHD_k^n) ≥ c · k / log(n / k)` for `1 ≤ k < n/2`, with `c = log 2`. This
  is the bound (1) of arXiv:2604.01510. It follows from the weak bound `rank^±(GHD_k^n) ≥ k + 1`
  (`succ_le_signRank_ghd`, from Theorem 17 of arXiv:2604.01510), as `log(n / k) ≥ log 2`.
* `exists_signRank_margin_eq`: for `0 < γ < 1` and every `n` there is a finite set of unit vectors
  of `ℝ^{n+1}` for which the partial matrix of the signs of the inner products of absolute value at
  least `γ` has sign rank exactly `n + 1`.
-/

noncomputable section
open Real TopComb.Examples
open scoped RealInnerProductSpace

namespace SignRank

variable {n k : ℕ}

/-- The sign rank of `GHD_k^n` is at least `k + 1`, for `k < n/2`: the bound of the coindex in
Theorem 17 of arXiv:2604.01510. -/
theorem succ_le_signRank_ghd (h : 2 * k < n) : k + 1 ≤ signRank (ghd n k) :=
  le_signRank_of_coindexGE (theorem_17 h)

/-- **The bound of Hatami, Hosseini and Meng for Gap Hamming Distance.** For `1 ≤ k < n/2`,
`rank^±(GHD_k^n) ≥ log 2 · k / log(n / k)`. -/
theorem ghd_log_bound (hk : 1 ≤ k) (h : 2 * k < n) :
    log 2 * (k / log (n / k)) ≤ signRank (ghd n k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (2 : ℝ) ≤ n / k := by
    rw [le_div_iff₀ hk0]
    exact_mod_cast h.le
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlog : log 2 ≤ log (n / k) := log_le_log two_pos h2
  have h1 : (k : ℝ) ≤ signRank (ghd n k) := by
    exact_mod_cast (Nat.le_succ k).trans (succ_le_signRank_ghd h)
  refine le_trans ?_ h1
  rw [mul_div_assoc', div_le_iff₀ (hlog2.trans_le hlog), mul_comm]
  exact mul_le_mul_of_nonneg_left hlog hk0.le

/-- The partial sign matrix of the inner products of absolute value at least `γ` between points
of the set `N` of the sphere `S^n`. -/
def marginMatrix (N : Finset (Sphere n)) (γ : ℝ) (x y : N) : ℝ :=
  if γ ≤ ⟪(x.1 : EuclideanSpace ℝ (Fin (n + 1))), y.1⟫ then 1
  else if ⟪(x.1 : EuclideanSpace ℝ (Fin (n + 1))), y.1⟫ ≤ -γ then -1 else 0

/-- The vectors of `N` themselves realize `marginMatrix N γ`, for `0 < γ`. -/
theorem signRankLE_marginMatrix (N : Finset (Sphere n)) {γ : ℝ} (h0 : 0 < γ) :
    SignRankLE (marginMatrix N γ) (n + 1) := by
  have hne : ∀ x : N, (x.1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun x h => by
    have := mem_sphere_zero_iff_norm.mp x.1.property
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨fun x => x.1, fun y => y.1, hne, hne, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold marginMatrix at h
    split_ifs at h with h1 h2
    · exact h0.trans_le h1
    all_goals norm_num at h
  · unfold marginMatrix at h
    split_ifs at h with h1 h2
    · norm_num at h
    · linarith
    · norm_num at h

/-- **Sign rank and margin** (Hatami, Hosseini and Meng). For `0 < γ < 1` and every `n` there is a
finite set `N` of unit vectors of `ℝ^{n+1}` such that the partial matrix of the signs of the inner
products of absolute value at least `γ` between vectors of `N` has sign rank `n + 1`. -/
theorem exists_signRank_margin_eq (n : ℕ) {γ : ℝ} (h0 : 0 < γ) (hγ : γ < 1) :
    ∃ N : Finset (Sphere n), signRank (marginMatrix N γ) = n + 1 := by
  classical
  obtain ⟨N, hN⟩ := TopComb.BorsukUlam.exists_finset_le_finrank_of_margin n hγ
  refine ⟨N, le_antisymm (signRank_le (signRankLE_marginMatrix N h0)) ?_⟩
  refine le_csInf ⟨n + 1, signRankLE_marginMatrix N h0⟩ fun d hd => ?_
  obtain ⟨u, v, -, -, huv⟩ := hd
  have h := hN (EuclideanSpace ℝ (Fin d)) (fun x => if hx : x ∈ N then u ⟨x, hx⟩ else 0)
    (fun x => if hx : x ∈ N then v ⟨x, hx⟩ else 0) (fun x hx y hy => ?_)
  · rwa [finrank_euclideanSpace_fin] at h
  · have hx' : x ∈ N := hx
    have hy' : y ∈ N := hy
    simp only [hx', hy', dite_true]
    refine ⟨fun h => (huv _ _).1 (ite_eq_left h), fun h => (huv _ _).2 ?_⟩
    unfold marginMatrix
    rw [ite_eq_right (by linarith), ite_eq_left h]

end SignRank
