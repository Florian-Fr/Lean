module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The Laplacian of two composable maps of inner product spaces

For linear maps `d₀ : E → F` and `d₁ : F → G` of finite-dimensional real or complex inner product
spaces with `d₁ ∘ d₀ = 0` the Laplacian is `Δ = d₀ d₀* + d₁* d₁ : F → F`. This file contains the
linear algebra of the combinatorial Hodge theorem.

* `hodge d₀ d₁`, `re_inner_hodge`: `⟨Δ x, x⟩ = ‖d₀* x‖² + ‖d₁ x‖²`;
* `ker_hodge`: `ker Δ = ker d₁ ∩ ker d₀*`;
* `harmonicEquiv`: `ker Δ ≃ ker d₁ / im d₀`;
* `exists_add_harmonic`: `ker d₁ = im d₀ ⊕ ker Δ`, and `hodge_decomposition`: `F` is the orthogonal
  sum of `im d₀`, `ker Δ` and `im d₁*`;
* `eigenspaceGramEquiv`: the eigenspaces of `A* A` and `A A*` for an eigenvalue `μ ≠ 0` are
  isomorphic;
* `finrank_eigenspace_hodge`: for `μ ≠ 0` the multiplicity of `μ` in `Δ` is the sum of its
  multiplicities in `d₀ d₀*` and `d₁* d₁`;
* `forall_le_eigenvalue_iff`: all eigenvalues of a symmetric operator are at least `μ` if and only
  if `μ ‖x‖² ≤ ⟨T x, x⟩` for all `x`.

The argument is due to B. Eckmann, *Harmonische Funktionen und Randwertaufgaben in einem Komplex*,
Comment. Math. Helv. 17 (1944/45); see also D. Horak, J. Jost, *Spectra of combinatorial Laplace
operators on simplicial complexes* (arXiv:1105.2712).
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace TopComb.Laplacian

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The Laplacian `d₀ d₀* + d₁* d₁` of two composable maps. -/
def hodge (d₀ : E →ₗ[𝕜] F) (d₁ : F →ₗ[𝕜] G) : F →ₗ[𝕜] F :=
  d₀ ∘ₗ d₀.adjoint + d₁.adjoint ∘ₗ d₁

variable (d₀ : E →ₗ[𝕜] F) (d₁ : F →ₗ[𝕜] G)

theorem hodge_apply (x : F) : hodge d₀ d₁ x = d₀ (d₀.adjoint x) + d₁.adjoint (d₁ x) := rfl

theorem inner_hodge (x y : F) :
    ⟪hodge d₀ d₁ x, y⟫ = ⟪d₀.adjoint x, d₀.adjoint y⟫ + ⟪d₁ x, d₁ y⟫ := by
  rw [hodge_apply, inner_add_left, adjoint_inner_left, adjoint_inner_right]

theorem re_inner_hodge (x : F) :
    RCLike.re ⟪hodge d₀ d₁ x, x⟫ = ‖d₀.adjoint x‖ ^ 2 + ‖d₁ x‖ ^ 2 := by
  rw [inner_hodge, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

theorem isSymmetric_hodge : (hodge d₀ d₁).IsSymmetric :=
  (isSymmetric_self_comp_adjoint d₀).add (isSymmetric_adjoint_comp_self d₁)

/-- The harmonic elements are those with `d₁ x = 0` and `d₀* x = 0`. -/
theorem mem_ker_hodge {x : F} : x ∈ ker (hodge d₀ d₁) ↔ d₁ x = 0 ∧ d₀.adjoint x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := re_inner_hodge d₀ d₁ x
    rw [h, inner_zero_left, map_zero] at h1
    have h2 := sq_nonneg ‖d₀.adjoint x‖
    have h3 := sq_nonneg ‖d₁ x‖
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  · rintro ⟨h1, h2⟩
    rw [hodge_apply, h1, h2, map_zero, map_zero, add_zero]

theorem ker_hodge : ker (hodge d₀ d₁) = ker d₁ ⊓ ker d₀.adjoint := by
  ext x
  rw [mem_ker_hodge, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]

variable {d₀ d₁}

/-- The harmonic part of `ker d₁`: the orthogonal decomposition `ker d₁ = im d₀ ⊕ ker Δ`. -/
theorem exists_add_harmonic (h : d₁ ∘ₗ d₀ = 0) {x : F} (hx : d₁ x = 0) :
    ∃ y, ∃ z ∈ ker (hodge d₀ d₁), x = d₀ y + z := by
  have h1 : x ∈ range d₀ ⊔ (range d₀)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 h1
  refine ⟨y, z, (mem_ker_hodge d₀ d₁).2 ⟨?_, ?_⟩, rfl⟩
  · rw [map_add, show d₁ (d₀ y) = 0 from LinearMap.congr_fun h y, zero_add] at hx
    exact hx
  · rwa [orthogonal_range] at hz

/-- **The combinatorial Hodge theorem** (Eckmann), algebraic form: if `d₁ ∘ d₀ = 0`, every class in
`ker d₁ / im d₀` has exactly one harmonic representative. -/
def harmonicEquiv (h : d₁ ∘ₗ d₀ = 0) :
    ker (hodge d₀ d₁) ≃ₗ[𝕜] ker d₁ ⧸ (range d₀).submoduleOf (ker d₁) :=
  LinearEquiv.ofBijective
    (((range d₀).submoduleOf (ker d₁)).mkQ ∘ₗ
      Submodule.inclusion (fun _ hx => ((mem_ker_hodge d₀ d₁).1 hx).1)) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ hx0
      have h1 : x ∈ range d₀ := by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0
        exact hx0
      have h2 : x ∈ (range d₀)ᗮ := by
        rw [orthogonal_range]; exact ((mem_ker_hodge d₀ d₁).1 hx).2
      exact Subtype.ext (inner_self_eq_zero.1 (h2 x h1))
    · intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨y, z, hz, rfl⟩ := exists_add_harmonic h hx
      refine ⟨⟨z, hz⟩, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change z - (d₀ y + z) ∈ range d₀
      exact ⟨-y, by rw [map_neg]; abel⟩)

theorem harmonicEquiv_apply (h : d₁ ∘ₗ d₀ = 0) (x : ker (hodge d₀ d₁)) :
    harmonicEquiv h x = Submodule.Quotient.mk ⟨x, ((mem_ker_hodge d₀ d₁).1 x.2).1⟩ := rfl

/-- **The Hodge decomposition**: `F` is the sum of `im d₀`, `ker Δ` and `im d₁*`. The three
subspaces are orthogonal, see `inner_range_range_adjoint`, `inner_range_harmonic` and
`inner_range_adjoint_harmonic`. -/
theorem hodge_decomposition (h : d₁ ∘ₗ d₀ = 0) :
    range d₀ ⊔ ker (hodge d₀ d₁) ⊔ range d₁.adjoint = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : x ∈ ker d₁ ⊔ (ker d₁)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨y, z, hz, rfl⟩ := exists_add_harmonic h ha
  rw [orthogonal_ker] at hb
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨y, rfl⟩ hz) hb

omit [FiniteDimensional 𝕜 E] in
theorem inner_range_range_adjoint (h : d₁ ∘ₗ d₀ = 0) (x : E) (y : G) :
    ⟪d₀ x, d₁.adjoint y⟫ = 0 := by
  rw [adjoint_inner_right, show d₁ (d₀ x) = 0 from LinearMap.congr_fun h x, inner_zero_left]

theorem inner_range_harmonic (x : E) {y : F} (hy : y ∈ ker (hodge d₀ d₁)) : ⟪d₀ x, y⟫ = 0 := by
  rw [← adjoint_inner_right, ((mem_ker_hodge d₀ d₁).1 hy).2, inner_zero_right]

theorem inner_range_adjoint_harmonic (x : G) {y : F} (hy : y ∈ ker (hodge d₀ d₁)) :
    ⟪d₁.adjoint x, y⟫ = 0 := by
  rw [adjoint_inner_left, ((mem_ker_hodge d₀ d₁).1 hy).1, inner_zero_right]

/-! ### Eigenvalues -/

/-- For `μ ≠ 0` the map `A` is an isomorphism from the eigenspace of `B A` to the eigenspace of
`A B`. This holds for all linear maps `A : V → W`, `B : W → V` over a field. -/
def eigenspaceCompEquiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (A : V →ₗ[K] W) (B : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0) :
    End.eigenspace (B ∘ₗ A) μ ≃ₗ[K] End.eigenspace (A ∘ₗ B) μ :=
  LinearEquiv.ofLinearMap
    (A.restrict fun x hx => by
      rw [End.mem_eigenspace_iff] at hx ⊢
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply B A, hx, map_smul])
    (μ⁻¹ • B.restrict fun x hx => by
      rw [End.mem_eigenspace_iff] at hx ⊢
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply A B, hx, map_smul])
    (by
      ext ⟨x, hx⟩
      rw [End.mem_eigenspace_iff] at hx
      change A (μ⁻¹ • B x) = x
      rw [map_smul, ← LinearMap.comp_apply A B, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul])
    (by
      ext ⟨x, hx⟩
      rw [End.mem_eigenspace_iff] at hx
      change μ⁻¹ • B (A x) = x
      rw [← LinearMap.comp_apply B A, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul])

/-- For `μ ≠ 0` the eigenspaces of `A* A` and `A A*` are isomorphic. -/
def eigenspaceGramEquiv (A : E →ₗ[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0) :
    End.eigenspace (A.adjoint ∘ₗ A) μ ≃ₗ[𝕜] End.eigenspace (A ∘ₗ A.adjoint) μ :=
  eigenspaceCompEquiv A A.adjoint hμ

/-- `A* A` and `A A*` have the same nonzero eigenvalues. -/
theorem hasEigenvalue_gram_iff (A : E →ₗ[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0) :
    End.HasEigenvalue (A.adjoint ∘ₗ A) μ ↔ End.HasEigenvalue (A ∘ₗ A.adjoint) μ := by
  rw [End.hasEigenvalue_iff, End.hasEigenvalue_iff, not_iff_not,
    ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (eigenspaceGramEquiv A hμ).toEquiv.subsingleton_congr

theorem disjoint_eigenspace (h : d₁ ∘ₗ d₀ = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    Disjoint (End.eigenspace (d₀ ∘ₗ d₀.adjoint) μ) (End.eigenspace (d₁.adjoint ∘ₗ d₁) μ) := by
  rw [Submodule.disjoint_def]
  intro x h1 h2
  rw [End.mem_eigenspace_iff] at h1 h2
  have h3 : ⟪μ • x, μ • x⟫ = 0 := by
    have h4 := inner_range_range_adjoint h (d₀.adjoint x) (d₁ x)
    rwa [show d₀ (d₀.adjoint x) = μ • x from h1, show d₁.adjoint (d₁ x) = μ • x from h2] at h4
  exact (smul_eq_zero.1 (inner_self_eq_zero.1 h3)).resolve_left hμ

/-- For `μ ≠ 0` the eigenspace of the Laplacian is the direct sum of the eigenspaces of the two
summands. -/
theorem eigenspace_hodge (h : d₁ ∘ₗ d₀ = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    End.eigenspace (hodge d₀ d₁) μ =
      End.eigenspace (d₀ ∘ₗ d₀.adjoint) μ ⊔ End.eigenspace (d₁.adjoint ∘ₗ d₁) μ := by
  have h1 : ∀ x, d₁ (d₀ x) = 0 := LinearMap.congr_fun h
  have h2 : ∀ x, d₀.adjoint (d₁.adjoint x) = 0 := fun x => by
    refine ext_inner_right 𝕜 fun y => ?_
    rw [adjoint_inner_left, adjoint_inner_left, h1, inner_zero_right, inner_zero_left]
  apply le_antisymm
  · intro x hx
    rw [End.mem_eigenspace_iff, hodge_apply] at hx
    have hxx : x = μ⁻¹ • d₀ (d₀.adjoint x) + μ⁻¹ • d₁.adjoint (d₁ x) := by
      rw [← smul_add, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [hxx]
    have ha : d₀.adjoint (d₀ (d₀.adjoint x)) = μ • d₀.adjoint x := by
      have := congrArg d₀.adjoint hx
      rwa [map_add, h2, add_zero, map_smul] at this
    have hb : d₁ (d₁.adjoint (d₁ x)) = μ • d₁ x := by
      have := congrArg d₁ hx
      rwa [map_add, h1, zero_add, map_smul] at this
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [End.mem_eigenspace_iff, LinearMap.comp_apply, ha, map_smul]
    · rw [End.mem_eigenspace_iff, LinearMap.comp_apply, hb, map_smul]
  · refine sup_le (fun x hx => ?_) fun x hx => ?_
    · rw [End.mem_eigenspace_iff, LinearMap.comp_apply] at hx
      have : d₁ x = 0 := by
        have h3 := h1 (d₀.adjoint x)
        rw [hx, map_smul] at h3
        exact (smul_eq_zero.1 h3).resolve_left hμ
      rw [End.mem_eigenspace_iff, hodge_apply, hx, this, map_zero, add_zero]
    · rw [End.mem_eigenspace_iff, LinearMap.comp_apply] at hx
      have : d₀.adjoint x = 0 := by
        have h3 := h2 (d₁ x)
        rw [hx, map_smul] at h3
        exact (smul_eq_zero.1 h3).resolve_left hμ
      rw [End.mem_eigenspace_iff, hodge_apply, hx, this, map_zero, zero_add]

/-- For `μ ≠ 0` the multiplicity of `μ` as an eigenvalue of the Laplacian is the sum of the
multiplicities in `d₀ d₀*` and in `d₁* d₁`. -/
theorem finrank_eigenspace_hodge (h : d₁ ∘ₗ d₀ = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    finrank 𝕜 (End.eigenspace (hodge d₀ d₁) μ) =
      finrank 𝕜 (End.eigenspace (d₀ ∘ₗ d₀.adjoint) μ) +
        finrank 𝕜 (End.eigenspace (d₁.adjoint ∘ₗ d₁) μ) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (End.eigenspace (d₀ ∘ₗ d₀.adjoint) μ)
    (End.eigenspace (d₁.adjoint ∘ₗ d₁) μ)
  rw [(disjoint_eigenspace h hμ).eq_bot, finrank_bot, add_zero] at h1
  rw [eigenspace_hodge h hμ, h1]

theorem hasEigenvalue_hodge_iff (h : d₁ ∘ₗ d₀ = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    End.HasEigenvalue (hodge d₀ d₁) μ ↔
      End.HasEigenvalue (d₀ ∘ₗ d₀.adjoint) μ ∨ End.HasEigenvalue (d₁.adjoint ∘ₗ d₁) μ := by
  rw [End.hasEigenvalue_iff, End.hasEigenvalue_iff, End.hasEigenvalue_iff, eigenspace_hodge h hμ,
    Ne, sup_eq_bot_iff, not_and_or]

/-- All eigenvalues of a symmetric operator on a finite-dimensional real inner product space are at
least `μ` if and only if `μ ‖x‖² ≤ ⟨T x, x⟩` for all `x`. -/
theorem forall_le_eigenvalue_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) {μ : ℝ} :
    (∀ ν, End.HasEigenvalue T ν → μ ≤ ν) ↔ ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := by
  constructor
  · intro h x
    have h1 : inner ℝ (T x) x =
        ∑ i, hT.eigenvalues rfl i * (inner ℝ (hT.eigenvectorBasis rfl i) x) ^ 2 := by
      rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT, hT.apply_eigenvectorBasis, inner_smul_right, real_inner_comm]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
    have h2 : ‖x‖ ^ 2 = ∑ i, (inner ℝ (hT.eigenvectorBasis rfl i) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis rfl).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm, sq]
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (h _ (hT.hasEigenvalue_eigenvalues rfl i)) (sq_nonneg _)
  · intro h ν hν
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    have h1 := h x
    rw [hx.apply_eq_smul, inner_smul_left, real_inner_self_eq_norm_sq] at h1
    exact le_of_mul_le_mul_right h1 (by have := norm_pos_iff.2 hx.2; positivity)

end TopComb.Laplacian
