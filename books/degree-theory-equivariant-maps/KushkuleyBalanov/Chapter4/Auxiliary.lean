module

public import TopComb.LeraySchauder.NearbySubspace

/-!
# Chapter 4, §4.1. Pairs of actions and almost invariant subspaces

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§§4.1.3–4.1.7, pp. 76–80.

Lemmas 4.2–4.5 and Proposition 4.1. The relation "`K` is `δ`-close to `L`" of p. 75 is
`TopComb.LeraySchauder.IsCloseTo K L δ`. Norms of operators are operator norms.
-/

@[expose] public section

noncomputable section

open Module TopComb.LeraySchauder

namespace KushkuleyBalanov

/-- **Lemma 4.2** (p. 76). Let `G⁽¹⁾` and `G⁽²⁾` be isometric linear actions of a finite group on a
Hilbert space such that `g⁽¹⁾ - g⁽²⁾` is a compact operator for every `g`, and let `E₁` be a
finite-dimensional subspace. For every `δ > 0` there is a finite-dimensional subspace `Q` with
`E₁ ⊆ Q`, `g⁽¹⁾(Q) = Q` and `g⁽²⁾(Q)` `δ`-close to `Q` for every `g`. Completeness is not needed. -/
theorem lemma_4_2 {G E : Type*} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G₁ G₂ : G →* (E ≃ₗᵢ[ℝ] E)) (hc : ∀ g, IsCompactOperator (fun x => G₁ g x - G₂ g x))
    (E₁ : Submodule ℝ E) [FiniteDimensional ℝ E₁] {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Submodule ℝ E, FiniteDimensional ℝ Q ∧ E₁ ≤ Q ∧
      (∀ g, Q.map ((G₁ g).toLinearEquiv : E →ₗ[ℝ] E) = Q) ∧
        ∀ g, IsCloseTo (Q.map ((G₂ g).toLinearEquiv : E →ₗ[ℝ] E)) Q δ :=
  exists_invariant_finiteDimensional G₁ G₂ hc E₁ hδ

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- **Lemma 4.3** (p. 77). Let `A` and `B` be subspaces of the same finite dimension of a Euclidean
space and let `B` be `δ`-close to `A`. There is an orthogonal operator `f : B → A` with
`‖f - I‖ < 2 δ`. -/
theorem lemma_4_3 {A B : Submodule ℝ M} [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (hdim : finrank ℝ B = finrank ℝ A) {δ : ℝ} (hδ : 0 < δ) (h : IsCloseTo B A δ) :
    ∃ f : B ≃ₗᵢ[ℝ] A,
      ‖A.subtypeL ∘L (f.toContinuousLinearEquiv : B →L[ℝ] A) - B.subtypeL‖ < 2 * δ := by
  obtain ⟨f, c, hc, hf⟩ := exists_linearIsometryEquiv_norm_sub_le hdim hδ h
  refine ⟨f, lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_right c 0) fun x => ?_)
    (max_lt hc (by positivity))⟩
  exact (hf x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg x))

/-- **Lemma 4.4** (p. 79). Let `V` be an orthogonal operator with `V ^ q = I`, `q ≥ 1`, let `K` be a
subspace and let `f : V(K) → K` be an orthogonal operator with `‖f - I‖ < 2 δ`, as in Lemma 4.3.
Then `‖(f V) ^ q x - x‖ < 2 q δ ‖x‖` for every nonzero `x` in `K`. -/
theorem lemma_4_4 (V : M ≃ₗᵢ[ℝ] M) {q : ℕ} (hq : q ≠ 0) (hV : V ^ q = 1) (K : Submodule ℝ M)
    {δ : ℝ} (f : K.map (V.toLinearEquiv : M →ₗ[ℝ] M) ≃ₗᵢ[ℝ] K)
    (hf : ‖K.subtypeL ∘L (f.toContinuousLinearEquiv :
      K.map (V.toLinearEquiv : M →ₗ[ℝ] M) →L[ℝ] K) - Submodule.subtypeL _‖ < 2 * δ)
    {x : K} (hx : x ≠ 0) :
    ‖(((V.submoduleMap K).trans f : K ≃ₗᵢ[ℝ] K) ^ q) x - x‖ < 2 * q * δ * ‖x‖ := by
  set c := ‖K.subtypeL ∘L (f.toContinuousLinearEquiv :
      K.map (V.toLinearEquiv : M →ₗ[ℝ] M) →L[ℝ] K) - Submodule.subtypeL _‖ with hc
  let g : K ≃ₗᵢ[ℝ] K := (V.submoduleMap K).trans f
  have hg (x : K) : ‖(g x : M) - V x‖ ≤ c * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm (K.subtypeL ∘L (f.toContinuousLinearEquiv :
      K.map (V.toLinearEquiv : M →ₗ[ℝ] M) →L[ℝ] K) - Submodule.subtypeL _)
        (V.submoduleMap K x)).trans_eq (congrArg (c * ·) ((V.submoduleMap K).norm_map x))
  have h1 := norm_pow_sub_pow_le V g hg q x
  rw [hV] at h1
  have h2 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  refine (show ‖(g ^ q) x - x‖ ≤ q * c * ‖x‖ from h1).trans_lt
    (mul_lt_mul_of_pos_right ?_ (norm_pos_iff.2 hx))
  calc q * c < q * (2 * δ) := mul_lt_mul_of_pos_left hf h2
    _ = 2 * q * δ := by ring

/-- The estimate behind Lemma 4.5: an orthogonal operator `V` of a finite-dimensional Euclidean
space has distance at most `‖V ^ p - I‖`, `p ≥ 1`, from an orthogonal operator `V₀` with
`V₀ ^ p = I`. -/
theorem exists_pow_eq_one_opNorm_sub_le [FiniteDimensional ℝ M] (V : M ≃ₗᵢ[ℝ] M) {p : ℕ}
    (hp : p ≠ 0) :
    ∃ V₀ : M ≃ₗᵢ[ℝ] M, V₀ ^ p = 1 ∧
      ‖(V.toContinuousLinearEquiv : M →L[ℝ] M) - V₀.toContinuousLinearEquiv‖ ≤
        ‖((V ^ p).toContinuousLinearEquiv : M →L[ℝ] M) - 1‖ := by
  obtain ⟨V₀, h, hd⟩ := exists_pow_eq_one_norm_sub_le V hp
    (((V ^ p).toContinuousLinearEquiv : M →L[ℝ] M) - 1).le_opNorm
  exact ⟨V₀, h, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) hd⟩

/-- **Lemma 4.5** (p. 79). Let `V` be an orthogonal operator of a finite-dimensional Euclidean space
with `‖V ^ p - I‖ < δ`, `p ≥ 1`. There is an orthogonal operator `V₀` with `V₀ ^ p = I` and
`‖V - V₀‖ < 2 δ`, for every `δ`. -/
theorem lemma_4_5 [FiniteDimensional ℝ M] (V : M ≃ₗᵢ[ℝ] M) {p : ℕ} (hp : p ≠ 0) {δ : ℝ}
    (hV : ‖((V ^ p).toContinuousLinearEquiv : M →L[ℝ] M) - 1‖ < δ) :
    ∃ V₀ : M ≃ₗᵢ[ℝ] M, V₀ ^ p = 1 ∧
      ‖(V.toContinuousLinearEquiv : M →L[ℝ] M) - V₀.toContinuousLinearEquiv‖ < 2 * δ := by
  obtain ⟨V₀, h, hd⟩ := exists_pow_eq_one_opNorm_sub_le V hp
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hV
  exact ⟨V₀, h, by linarith⟩

/-- **Proposition 4.1** (p. 77). Let `V` be an orthogonal operator of finite order `q` on a
Euclidean space, let `K` be a finite-dimensional subspace and let `V(K)` be `δ`-close to `K`. There
is an orthogonal operator `V₀ : K → K` with `V₀ ^ q = I` and `‖V - V₀‖ < 2 δ (2 q + 1)`, where `V`
is restricted to `K`. The ambient space may have infinite dimension. -/
theorem proposition_4_1 (V : M ≃ₗᵢ[ℝ] M) {q : ℕ} (hq : 0 < q) (hV : orderOf V = q)
    (K : Submodule ℝ M) [FiniteDimensional ℝ K] {δ : ℝ} (hδ : 0 < δ)
    (h : IsCloseTo (K.map (V.toLinearEquiv : M →ₗ[ℝ] M)) K δ) :
    ∃ V₀ : K ≃ₗᵢ[ℝ] K, V₀ ^ q = 1 ∧
      ‖(V.toContinuousLinearEquiv : M →L[ℝ] M) ∘L K.subtypeL -
        K.subtypeL ∘L (V₀.toContinuousLinearEquiv : K →L[ℝ] K)‖ < 2 * δ * (2 * q + 1) := by
  obtain ⟨V₀, c, h1, hc, hd⟩ := exists_isometry_finiteOrder_of_isCloseTo V hq.ne'
    (hV ▸ pow_orderOf_eq_one V) K hδ h
  refine ⟨V₀, h1, lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_right c 0)
    fun x => ?_) (max_lt hc (by positivity))⟩
  exact (hd x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg x))

end KushkuleyBalanov
