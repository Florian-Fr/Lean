module

public import TopComb.Laplacian.Links

/-!
# Garland's method for weighted complexes

Let `W` be a balanced weight on the faces of a finite complex `S`, and suppose that the weighted
link graphs of all faces with `k` vertices have spectral gap at least `μ`. Then
(`garland_inequality`)

`μ ((k + 1) ‖φ‖² - ‖δ* φ‖²) ≤ k ‖φ‖² + ‖δ φ‖²`

for all cochains `φ` of degree `k`, that is, on the faces with `k + 1` vertices. Consequences:

* `le_eigenvalue_up`: every nonzero eigenvalue of the up-Laplacian `δ* δ` in degree `k` is at least
  `(k + 1) μ - k`;
* `hasSpectralBound_of_linkGap`: for `μ ≤ 1` every eigenvalue of the Laplacian in degree `k` is at
  least `(k + 1) μ - k`;
* `hZero_of_linkGap`: if `μ > k / (k + 1)`, then `H̃_k(S; ℝ) = 0`;
* `hZero_of_linkGap_topWeight`: the same for a pure complex with arbitrary positive weights of the
  facets.

For the weight that counts the facets, the vanishing theorem is `TopComb.SetChain.garland`. The
inequalities are in H. Garland, *p-adic curvature and the cohomology of discrete subgroups of p-adic
groups*, Ann. of Math. 97 (1973), and in the weighted form in W. Ballmann, J. Świątkowski, *On
L²-cohomology and property (T) for automorphism groups of polyhedral cell complexes*, Geom. Funct.
Anal. 7 (1997), and in A. Gundert, U. Wagner, *On eigenvalues of random complexes*
(arXiv:1411.4906).
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain Cochain

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)} {W : FaceWeight S} {k : ℕ}
  {μ : ℝ}

/-- **Garland's inequality**: if the link graphs of the faces with `k` vertices have spectral gap at
least `μ`, then `μ ((k + 1) ‖φ‖² - ‖δ* φ‖²) ≤ k ‖φ‖² + ‖δ φ‖²` for all cochains `φ` of degree
`k`. -/
theorem garland_inequality (hW : IsBalanced W k) (hW' : IsBalanced W (k + 1))
    (hgap : ∀ σ ∈ S, #σ = k → WeightedGraph.HasGap (linkWeight W σ) μ)
    (φ : Cochain W (k + 1)) :
    μ * ((k + 1) * W.sqNorm φ - W.sqNorm (W.adj φ)) ≤ k * W.sqNorm φ + W.sqNorm (cobd φ) := by
  rw [← sum_normSq_localize hW' φ, ← sum_mean_localize hW hW' φ, ← sum_energy_localize hW' φ,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hσ : σ ∈ S ∧ #σ = k
  · exact (hgap σ hσ.1 hσ.2).centered (linkWeight_nonneg W σ) _
  · have h1 : ∀ v, localize φ v σ = 0 := localize_eq_zero φ hσ
    simp [WeightedGraph.normSq, WeightedGraph.energy, h1]

/-- Every nonzero eigenvalue of the up-Laplacian `δ* δ` in degree `k` is at least `(k + 1) μ - k`,
if the link graphs of the faces with `k` vertices have spectral gap at least `μ`. -/
theorem le_eigenvalue_up (hW : IsBalanced W k) (hW' : IsBalanced W (k + 1))
    (hgap : ∀ σ ∈ S, #σ = k → WeightedGraph.HasGap (linkWeight W σ) μ) {ν : ℝ} (h0 : ν ≠ 0)
    (hν : End.HasEigenvalue (up W (k + 1)) ν) : (k + 1) * μ - k ≤ ν := by
  obtain ⟨φ, hφ⟩ := hν.exists_hasEigenvector
  have h1 := garland_inequality hW hW' hgap φ
  have h2 : W.sqNorm (W.adj φ) = 0 := by
    rw [← norm_adjoint_d_sq]
    have h3 : (d W k).adjoint (up W (k + 1) φ) = 0 := by
      refine ext_inner_right ℝ fun ψ => ?_
      rw [LinearMap.adjoint_inner_left, up, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
        d_d, inner_zero_right, inner_zero_left]
    rw [hφ.apply_eq_smul, map_smul, smul_eq_zero] at h3
    rw [h3.resolve_left h0, norm_zero, sq, zero_mul]
  have h4 := inner_up_self φ
  rw [hφ.apply_eq_smul, inner_smul_left, real_inner_self_eq_norm_sq, Cochain.norm_sq_eq,
    conj_trivial] at h4
  have h5 : 0 < W.sqNorm φ := by
    rw [← Cochain.norm_sq_eq]; have := norm_pos_iff.2 hφ.2; positivity
  rw [h2, ← h4] at h1
  refine le_of_mul_le_mul_right ?_ h5
  linarith

/-- **The spectral form of Garland's method**: if the link graphs of the faces with `k` vertices
have spectral gap at least `μ ≤ 1`, then all eigenvalues of the Laplacian in degree `k` are at least
`(k + 1) μ - k`. -/
theorem hasSpectralBound_of_linkGap (hW : IsBalanced W k) (hW' : IsBalanced W (k + 1))
    (hgap : ∀ σ ∈ S, #σ = k → WeightedGraph.HasGap (linkWeight W σ) μ) (hμ : μ ≤ 1) :
    HasSpectralBound W (k + 1) ((k + 1) * μ - k) := by
  refine hasSpectralBound_iff.2 fun φ => ?_
  have h1 := garland_inequality hW hW' hgap φ
  have h2 : μ * W.sqNorm (W.adj φ) ≤ 1 * W.sqNorm (W.adj φ) :=
    mul_le_mul_of_nonneg_right hμ (W.sqNorm_nonneg _)
  linarith

/-- **Garland's theorem** for weighted complexes: if the link graphs of the faces with `k` vertices
have spectral gap at least `μ > k / (k + 1)`, then `H̃_k(S; ℝ) = 0`. -/
theorem hZero_of_linkGap (hW : IsBalanced W k) (hW' : IsBalanced W (k + 1))
    (hgap : ∀ σ ∈ S, #σ = k → WeightedGraph.HasGap (linkWeight W σ) μ)
    (hμ : (k : ℝ) / (k + 1) < μ) : HZero ℝ S k := by
  have h0 : (0 : ℝ) < k + 1 := by positivity
  have h1 : (k : ℝ) / (k + 1) < min μ 1 :=
    lt_min hμ ((div_lt_one h0).2 (by linarith))
  refine HasSpectralBound.hZero ?_ (hasSpectralBound_of_linkGap hW hW' (μ := min μ 1)
    (fun σ hσ hc => (hgap σ hσ hc).mono (linkWeight_nonneg W σ) (min_le_left _ _))
    (min_le_right _ _))
  rw [div_lt_iff₀ h0] at h1
  linarith

/-- **Garland's theorem** for a pure complex `S` with positive weights `w₀` of its facets, which
have `N` vertices: if `k + 1 < N` and the link graphs of the faces with `k` vertices have spectral
gap at least `μ > k / (k + 1)` for the balanced weight of `w₀`, then `H̃_k(S; ℝ) = 0`. -/
theorem hZero_of_linkGap_topWeight (hS : IsLowerSet S) {N : ℕ}
    (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N) (w₀ : Finset α → ℝ) (hw : ∀ t, 0 < w₀ t)
    (hk : k + 1 < N)
    (hgap : ∀ σ ∈ S, #σ = k → WeightedGraph.HasGap (linkWeight (topWeight hS hN w₀ hw) σ) μ)
    (hμ : (k : ℝ) / (k + 1) < μ) : HZero ℝ S k :=
  hZero_of_linkGap (isBalanced_topWeight hS hN w₀ hw (by omega))
    (isBalanced_topWeight hS hN w₀ hw hk) hgap hμ

end TopComb.Laplacian
