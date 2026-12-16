module

public import TopBounds.Attr
public import TopComb.Index.Spaces
public import TopComb.Index.Products.Stiefel

@[expose] public section

/-!
# Stiefel manifolds

The Stiefel manifold `V_k(ℝ^n)` of orthonormal `k`-frames in `ℝ^n` (`TopComb.Z2.Stiefel k n`, the
type `TauCeti.finiteOrthonormalFrame ℝ k n`), with the free involution `(v₁, …, v_k) ↦
(-v₁, …, -v_k)`.

* `stiefel.z2`: `n - k ≤ coind V_k(ℝ^n) ≤ ind V_k(ℝ^n) ≤ n - 1` for `1 ≤ k ≤ n`. The lower bound
  holds because `V_k(ℝ^n)` is `(n - k - 1)`-connected, the upper bound because the first vector is
  an odd map to `S^{n-1}`. For `k = 1`, `V_1(ℝ^n) = S^{n-1}` and both are equalities.
* `stiefel.z2k`: with generator `i` of `(ℤ/2)^k` negating the `i`-th vector
  (`TopComb.Z2.Stiefel.negAt`), every equivariant map `V_k(ℝ^n) → ℝ^{n-1} ⊕ ⋯ ⊕ ℝ^{n-k}`,
  generator `i` acting by `-1` on the summand `ℝ^{n-(i+1)}` only, has a zero (Y. H. Chan, S. Chen,
  F. Frick, J. T. Hull, arXiv:1902.00935, Theorem 1.1), and so does every equivariant map
  `V_k(ℝ^n) → (V_{ε₀} ⊕ ⋯ ⊕ V_{ε_{k-1}})^{⊕(n-k)}` (E. Fadell, S. Husseini, 1988; Theorem 3.1 of
  arXiv:1902.00935). Both follow from the Fadell–Husseini criterion for `(S^{n-1})^k`, the
  equations `⟨vᵢ, vⱼ⟩ = 0` adding the factor `∏_{i<j} (uᵢ + uⱼ)` to the Euler class.

Equivariance is stated coordinatewise, generators and summands numbered from `0`.
-/

namespace TopBounds.Stiefel

open TopComb TopComb.Products

/-- **The Stiefel manifold `V_k(ℝ^n)` is `(n - k - 1)`-connected**, for `k ≤ n`. -/
@[topbounds "stiefel.z2"]
theorem connGE {k n : ℕ} (hk : k ≤ n) : ConnGE (Z2.Stiefel k n) (((n - k : ℕ) : ℤ) - 1) :=
  Z2.connGE_stiefel hk

/-- **`coind V_k(ℝ^n) ≥ n - k`**: the Stiefel manifold is `(n - k - 1)`-connected, and a free
`(d - 1)`-connected ℤ/2-space has coindex at least `d`. -/
@[topbounds "stiefel.z2"]
theorem coindexGE {k n : ℕ} (hk : k ≤ n) : Z2.CoindexGE (Z2.Stiefel k n) (n - k) :=
  Z2.coindexGE_stiefel hk

/-- **`coind V_k(ℝ^n) ≥ n - k`**, numerical form. -/
@[topbounds "stiefel.z2"]
theorem le_coind {k n : ℕ} (hk : k ≤ n) : ((n - k : ℕ) : WithBot ℕ∞) ≤ Z2.coind (Z2.Stiefel k n) :=
  (coindexGE hk).le_coind

/-- **`ind V_k(ℝ^{m+1}) ≤ m`** for `k ≥ 1`: the first vector of a frame is an odd map to `S^m`. -/
@[topbounds "stiefel.z2"]
theorem indexLE (k m : ℕ) [NeZero k] : Z2.IndexLE (Z2.Stiefel k (m + 1)) m :=
  Z2.indexLE_stiefel k m

/-- **`ind V_k(ℝ^{m+1}) ≤ m`** for `k ≥ 1`, numerical form. -/
@[topbounds "stiefel.z2"]
theorem ind_le (k m : ℕ) [NeZero k] : Z2.ind (Z2.Stiefel k (m + 1)) ≤ m :=
  Z2.ind_le_iff.mpr (indexLE k m)

/-! ### Zeros of `(ℤ/2)^k`-maps -/

/-- **Theorem 1.1 of arXiv:1902.00935 (Y. H. Chan, S. Chen, F. Frick, J. T. Hull).** Let generator
`i` of `(ℤ/2)^k` act on `V_k(ℝ^n)`, `k ≤ n`, by negating the `i`-th vector. Every continuous map
`F : V_k(ℝ^n) → ℝ^{n-1} ⊕ ℝ^{n-2} ⊕ ⋯ ⊕ ℝ^{n-k}` (coordinates indexed by
`Σ j : Fin k, Fin (n - (j + 1))`) on which generator `i` acts by `-1` exactly on the summand
`ℝ^{n-(i+1)}` has a zero. -/
@[topbounds "stiefel.z2k"]
theorem exists_zero {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (n - (j + 1))) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel hk F hF heq

/-- **The Fadell–Husseini theorem for Stiefel manifolds (E. Fadell, S. Husseini, 1988;
Theorem 3.1 of arXiv:1902.00935).** Let generator `i` of `(ℤ/2)^k` act on `V_k(ℝ^n)`, `k ≤ n`,
by negating the `i`-th vector. Every continuous map
`F : V_k(ℝ^n) → (V_{ε₀} ⊕ ⋯ ⊕ V_{ε_{k-1}})^{⊕(n-k)}` (coordinates indexed by
`Fin k × Fin (n - k)`, generator `i` changing the sign of the coordinates `(i, t)` only) has a
zero. -/
@[topbounds "stiefel.z2k"]
theorem exists_zero_fadellHusseini {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → Fin k × Fin (n - k) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel_fadellHusseini hk F hF heq

/-- **Zeros on Stiefel manifolds, fewer coordinates.** As `exists_zero`, for a target
`ℝ^{c 0} ⊕ ⋯ ⊕ ℝ^{c (k-1)}` with `c j ≤ n - (j + 1)`. -/
@[topbounds "stiefel.z2k"]
theorem exists_zero_le {k n : ℕ} (c : Fin k → ℕ) (hc : ∀ j : Fin k, c j + j + 1 ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (c j)) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel_le c hc F hF heq

/-- **Zeros on Stiefel manifolds, the criterion in ideal form (Theorem 3.3 of arXiv:1902.00935,
with the hypothesis in ideal form).** Let `χ : ι → Finset (Fin k)` be characters. If
`(∏ⱼ ∑_{i ∈ χ j} uᵢ) · ∏_{i<j} (uᵢ + uⱼ) ∉ ⟨u_i^{m+1}⟩` in `𝔽₂[u₀, …, u_{k-1}]`, every continuous
`F : V_k(ℝ^{m+1}) → ℝ^ι` whose coordinate `j` changes sign under generator `i` exactly when
`i ∈ χ j` has a zero. -/
@[topbounds "stiefel.z2k"]
theorem exists_zero_of_not_mem_span {k m : ℕ} {ι : Type*} [Fintype ι]
    (χ : ι → Finset (Fin k))
    (hFH : (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) * pairProd k ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m + 1)))
    (F : Z2.Stiefel k (m + 1) → ι → ℝ) (hF : Continuous F)
    (heq : ∀ f i j, F (f.negAt i) j = (if i ∈ χ j then -1 else 1) * F f j) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel_of_not_mem_span χ hFH F hF heq

end TopBounds.Stiefel
