module

public import TopComb.CompactLie.Approximation
public import TopComb.CompactLie.LieBridge
public import TopComb.CompactLie.KernelSpectrum

/-!
# Chapter 0, Section 4: characteristic functions and approximation by representations

Statements of Section 4 of Chapter 0 of G. E. Bredon, *Introduction to Compact Transformation
Groups*: Lemma 0.4.1, Theorems 0.4.2 and 0.4.3 and Corollaries 0.4.4 and 0.4.5. A compact group
is a compact Hausdorff topological group (p. 1) and a representation, like every homomorphism of
topological groups, is continuous (p. 3); `GL(n, ℝ)` is `Matrix.GeneralLinearGroup (Fin n) ℝ`,
acting on `ℝⁿ = Fin n → ℝ` by `v ↦ ρ(g) *ᵥ v`, and `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`
with the subspace topology of the matrices. "Isomorphic to a closed subgroup of `O(n)`" means an
isomorphism of topological groups `G ≃ₜ* K` onto a closed subgroup `K`.

The integral `∫ … dy` of Lemma 0.4.1 is the normalized Haar integral, against TauCeti's
`TauCeti.haarProb G` for a Borel structure on `G`. The operator
`(K f)(x) = ∫ h(x y⁻¹) f(y) dy` on the continuous maps `f : G → ℝⁿ` is
`TopComb.kernelOperator h`; the right and left translates are `(R_y f)(x) = f(x y)` and
`(L_y f)(x) = f(y⁻¹ x)`.

The facts (a), (b) and (c) of p. 16, which the book lists without proof: `G` is a compact group with
its normalized Haar measure `TauCeti.haarProb G` (for a Borel structure on `G`),
`ℝⁿ = EuclideanSpace ℝ (Fin n)` with its euclidean inner product, and `V` is the space `C(G, ℝⁿ)` of
continuous maps `G → ℝⁿ` with `(f, g) = ∫ ⟪f x, g x⟫ dx`. A kernel function is a continuous
`k : G × G → ℝ` with `k(x, y) = k(y, x)`, and the operator `(K f)(x) = ∫ k(x, y) f(y) dy` on `V` is
`TopComb.kernelIntegralOperator k` (`TopComb.kernelIntegralOperator_apply`); it is symmetric,
`(K f, g) = (f, K g)` (`TopComb.integral_inner_kernelIntegralOperator_comm`). A characteristic
function belonging to the characteristic value `λ ∈ ℝ` is a `φ ≠ 0` in `V` with `K φ = λ φ`.
-/

@[expose] public section

open Topology
open scoped Matrix Pointwise

namespace CompactTransformationGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]
omit [T2Space G] in
/-- **Lemma 0.4.1** (p. 16). Let `h : G → ℝ` be continuous and `K` the operator
`(K f)(x) = ∫ h(x y⁻¹) f(y) dy` on the continuous maps `f : G → ℝⁿ`. Then `R_y ∘ K = K ∘ R_y`
for all `y ∈ G` and `A ∘ K = K ∘ A` for every linear map `A : ℝⁿ → ℝⁿ`. If moreover
`h(y x y⁻¹) = h(x)` for all `x, y`, then `L_y ∘ K = K ∘ L_y`. -/
theorem lemma_0_4_1 [MeasurableSpace G] [BorelSpace G] {n : ℕ} (h : C(G, ℝ)) :
    (∀ (y : G) (f : C(G, Fin n → ℝ)),
      TopComb.kernelOperator h (f.comp (ContinuousMap.mulRight y)) =
        (TopComb.kernelOperator h f).comp (ContinuousMap.mulRight y)) ∧
    (∀ (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (f : C(G, Fin n → ℝ)),
      TopComb.kernelOperator h
          ((LinearMap.toContinuousLinearMap A : C(Fin n → ℝ, Fin n → ℝ)).comp f) =
        (LinearMap.toContinuousLinearMap A : C(Fin n → ℝ, Fin n → ℝ)).comp
          (TopComb.kernelOperator h f)) ∧
    ((∀ x y : G, h (y * x * y⁻¹) = h x) → ∀ (y : G) (f : C(G, Fin n → ℝ)),
      TopComb.kernelOperator h (f.comp (ContinuousMap.mulLeft y⁻¹)) =
        (TopComb.kernelOperator h f).comp (ContinuousMap.mulLeft y⁻¹)) :=
  ⟨TopComb.kernelOperator_comp_mulRight h,
    fun A => TopComb.kernelOperator_comp_clm h (LinearMap.toContinuousLinearMap A),
    fun hconj => TopComb.kernelOperator_comp_mulLeft h hconj⟩

section Facts

variable [MeasurableSpace G] [BorelSpace G]

open MeasureTheory Filter
open scoped InnerProductSpace

omit [T2Space G] in
/-- **Section 0.4, fact (a)** (p. 16). Let `G` be a compact group, `k : G × G → ℝ` a continuous
kernel with `k(x, y) = k(y, x)` and `K` the operator `(K f)(x) = ∫ k(x, y) f(y) dy` on the
continuous maps `f : G → ℝⁿ`. For any `c > 0` there are only finitely many characteristic
values `λ` with `|λ| > c`. -/
theorem fact_0_4_a {n : ℕ} (k : C(G × G, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x)) {c : ℝ}
    (hc : 0 < c) :
    {t : ℝ | c < |t| ∧ ∃ φ : C(G, EuclideanSpace ℝ (Fin n)), φ ≠ 0 ∧
      TopComb.kernelIntegralOperator k φ = t • φ}.Finite :=
  TopComb.finite_setOf_charValue k hk hc

omit [T2Space G] in
/-- **Section 0.4, fact (b)** (p. 16). Let `G` be a compact group, `k : G × G → ℝ` a continuous
kernel (the symmetry `k(x, y) = k(y, x)` is not used here) and `K` the operator
`(K f)(x) = ∫ k(x, y) f(y) dy` on the continuous maps `f : G → ℝⁿ`. For `λ ≠ 0` the
characteristic functions belonging to `λ` form (with `0`) a finite-dimensional vector space
`{φ | K φ = λ φ}`. -/
theorem fact_0_4_b {n : ℕ} (k : C(G × G, ℝ)) {t : ℝ} (ht : t ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace
      ((TopComb.kernelIntegralOperator k :
          C(G, EuclideanSpace ℝ (Fin n)) →L[ℝ] C(G, EuclideanSpace ℝ (Fin n))) :
        C(G, EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] C(G, EuclideanSpace ℝ (Fin n))) t) :=
  TopComb.finiteDimensional_eigenspace_kernelIntegralOperator k ht

omit [T2Space G] in
/-- **Section 0.4, fact (c)** (p. 16). Let `G` be a compact group, `k : G × G → ℝ` a continuous
kernel with `k(x, y) = k(y, x)` and `K` the operator `(K f)(x) = ∫ k(x, y) f(y) dy` on the
continuous maps `f : G → ℝⁿ`. There are characteristic functions `φᵢ`, indexed by a countable
set, belonging to nonzero characteristic values `cᵢ` with `cᵢ → 0`, such that
`(φᵢ, φⱼ) = δᵢⱼ` and each characteristic function belonging to `λ ≠ 0` is a linear combination of
those `φᵢ` with `cᵢ = λ`; and for every `g = K f` with `f ∈ V` the Fourier series
`Σ (g, φᵢ) φᵢ` converges uniformly to `g` (unconditionally, in the uniform norm of
`C(G, ℝⁿ)`). -/
theorem fact_0_4_c {n : ℕ} (k : C(G × G, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x)) :
    ∃ (ι : Type) (_ : Countable ι) (φ : ι → C(G, EuclideanSpace ℝ (Fin n))) (c : ι → ℝ),
      (∀ i, c i ≠ 0 ∧ φ i ≠ 0 ∧ TopComb.kernelIntegralOperator k (φ i) = c i • φ i) ∧
      (∀ i, ∫ x, ⟪φ i x, φ i x⟫_ℝ ∂TauCeti.haarProb G = 1) ∧
      (∀ i j, i ≠ j → ∫ x, ⟪φ i x, φ j x⟫_ℝ ∂TauCeti.haarProb G = 0) ∧
      Tendsto c cofinite (𝓝 0) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ ψ : C(G, EuclideanSpace ℝ (Fin n)),
        TopComb.kernelIntegralOperator k ψ = t • ψ →
          ψ ∈ Submodule.span ℝ (φ '' {i | c i = t})) ∧
      ∀ f : C(G, EuclideanSpace ℝ (Fin n)),
        HasSum (fun i => (∫ x, ⟪TopComb.kernelIntegralOperator k f x, φ i x⟫_ℝ
            ∂TauCeti.haarProb G) • φ i)
          (TopComb.kernelIntegralOperator k f) :=
  TopComb.exists_orthonormal_charFunction_hasSum k hk

end Facts

/-- **Theorem 0.4.2** (p. 18). Let `G` be a compact group, `H` a closed subgroup and
`ρ : H → GL(n, ℝ)` a representation of `H`. Then there is a representation `η : G → GL(m, ℝ)`,
for some `m`, such that `ρ` is contained in the restriction of `η` to `H`: `η | H ≈ ρ ⊕ μ` for
some representation `μ : H → GL(k, ℝ)`, that is, through a linear isomorphism
`e : ℝⁿ × ℝᵏ ≃ ℝᵐ` with `η(h) e(u, w) = e(ρ(h) u, μ(h) w)` for `h ∈ H`. -/
theorem theorem_0_4_2 (H : Subgroup G) (hH : IsClosed (H : Set G)) {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    ∃ (m k : ℕ) (η : G →* Matrix.GeneralLinearGroup (Fin m) ℝ)
      (μ : H →* Matrix.GeneralLinearGroup (Fin k) ℝ)
      (e : ((Fin n → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ)), Continuous η ∧ Continuous μ ∧
        ∀ (h : H) (u : Fin n → ℝ) (w : Fin k → ℝ),
          (η h : Matrix (Fin m) (Fin m) ℝ) *ᵥ e (u, w) =
            e ((ρ h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u, (μ h : Matrix (Fin k) (Fin k) ℝ) *ᵥ w) :=
  TopComb.exists_glHom_restrict_equiv H hH ρ hρ

/-- **Theorem 0.4.3** (p. 20). Let `G` be a compact group, `H` a closed subgroup and `U` a
neighbourhood of `e` in `G`. Then there exist a representation `ρ : G → GL(n, ℝ)`, for some `n`,
and a point `v ∈ ℝⁿ` with `H ⊆ G_v ⊆ U H`, where `G_v = {g ∈ G | ρ(g) v = v}`. -/
theorem theorem_0_4_3 (H : Subgroup G) (hH : IsClosed (H : Set G)) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (v : Fin n → ℝ), Continuous ρ ∧
      (H : Set G) ⊆ {g | (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v} ∧
        {g | (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v} ⊆ U * (H : Set G) :=
  TopComb.exists_glHom_isotropy_subset H hH hU

/-- **Corollary 0.4.4** (p. 21). Let `G` be a compact group and `U` a neighbourhood of `e` in `G`.
Then there is a homomorphism `ψ : G → O(n)` with `ker ψ ⊆ U`. -/
theorem corollary_0_4_4 {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (n : ℕ) (ψ : G →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous ψ ∧ (ψ.ker : Set G) ⊆ U :=
  TopComb.exists_orthogonalHom_ker_subset hU

/-- **Corollary 0.4.5** (p. 21). A compact group `G` has no small subgroups (some neighbourhood of
`e` contains no subgroup of `G` other than `{e}`) if and only if it is isomorphic to a closed
subgroup of `O(n)`. -/
theorem corollary_0_4_5 :
    (∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) ↔
      ∃ (n : ℕ) (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
        IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) ∧ Nonempty (G ≃ₜ* K) :=
  TopComb.hasNoSmallSubgroups_iff_exists_orthogonal

end CompactTransformationGroups
