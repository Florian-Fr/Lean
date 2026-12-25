module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TopComb.LeraySchauder.FiniteOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Nearby subspaces and almost invariant finite-dimensional subspaces

A subspace `K` of a normed space is `δ`-close to a subspace `L` if every unit vector of `K` has
distance less than `δ` from some vector of `L` (`TopComb.LeraySchauder.IsCloseTo`).

* `exists_linearIsometryEquiv_norm_sub_le`: if `B` is `δ`-close to `A` and the two subspaces of a
  Euclidean space have the same finite dimension, there is a linear isometry `B ≃ A` at distance
  less than `2 δ` from the inclusion.
* `exists_invariant_finiteDimensional`: two isometric representations of a finite group whose
  differences are compact operators have arbitrarily large finite-dimensional subspaces that are
  invariant under the first and `δ`-close to their images under the second.
* `exists_isometry_finiteOrder_of_isCloseTo`: an isometry `V` with `V ^ q = 1` and `V(K)`
  `δ`-close to `K` is close on `K` to an isometry of `K` of order dividing `q`.

These are Lemmas 4.2–4.4 and Proposition 4.1 of A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (1996), in a slightly more general form.
-/

@[expose] public section

noncomputable section

open Module Metric Set
open scoped RealInnerProductSpace

namespace TopComb.LeraySchauder

/-- The subspace `K` is `δ`-close to `L`: every unit vector of `K` has distance less than `δ` from
some vector of `L`. -/
def IsCloseTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K L : Submodule ℝ E) (δ : ℝ) :
    Prop :=
  ∀ x ∈ K, ‖x‖ = 1 → ∃ x' ∈ L, ‖x - x'‖ < δ

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The values of a compact operator on the unit ball are uniformly close to a finite-dimensional
subspace. -/
theorem exists_finiteDimensional_forall_norm_sub_lt {D : E →ₗ[ℝ] E} (hD : IsCompactOperator D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Submodule ℝ E, FiniteDimensional ℝ T ∧ ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ T, ‖D x - y‖ < ε := by
  have h : TotallyBounded (closure (D '' closedBall 0 1)) :=
    (hD.isCompact_closure_image_closedBall 1).totallyBounded
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.1 h ε hε
  refine ⟨Submodule.span ℝ t, FiniteDimensional.span_of_finite ℝ ht, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hc (subset_closure
    (mem_image_of_mem D (mem_closedBall_zero_iff.2 hx))))
  exact ⟨y, Submodule.subset_span hy, by rwa [mem_ball, dist_eq_norm] at hxy⟩

/-- **Large almost invariant subspaces.** Let `τ` and `ρ` be isometric representations of a finite
group whose differences `τ g - ρ g` are compact operators. Every finite-dimensional subspace lies
in a finite-dimensional subspace `Q` that is invariant under `τ` and such that `ρ g (Q)` is
`δ`-close to `Q` for every `g`. -/
theorem exists_invariant_finiteDimensional {Γ : Type*} [Group Γ] [Finite Γ]
    (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (hc : ∀ g, IsCompactOperator (fun x => τ g x - ρ g x))
    (E₁ : Submodule ℝ E) [FiniteDimensional ℝ E₁] {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Submodule ℝ E, FiniteDimensional ℝ Q ∧ E₁ ≤ Q ∧
      (∀ g, Q.map ((τ g).toLinearEquiv : E →ₗ[ℝ] E) = Q) ∧
        ∀ g, IsCloseTo (Q.map ((ρ g).toLinearEquiv : E →ₗ[ℝ] E)) Q δ := by
  choose T hT hd using fun g => exists_finiteDimensional_forall_norm_sub_lt
    (D := ((τ g).toLinearEquiv : E →ₗ[ℝ] E) - ((ρ g).toLinearEquiv : E →ₗ[ℝ] E)) (hc g) hδ
  let Q₀ : Submodule ℝ E := E₁ ⊔ ⨆ g, T g
  let Q : Submodule ℝ E := ⨆ g, Q₀.map ((τ g).toLinearEquiv : E →ₗ[ℝ] E)
  have hQ₀ : Q₀ ≤ Q := fun x hx => Submodule.mem_iSup_of_mem 1 ⟨x, hx, by simp⟩
  have hinv (g : Γ) : Q.map ((τ g).toLinearEquiv : E →ₗ[ℝ] E) ≤ Q := by
    rw [Submodule.map_iSup]
    refine iSup_le fun h => ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem (g * h) ⟨x, hx, by rw [map_mul]; rfl⟩
  have hinv' (g : Γ) : Q.map ((τ g).toLinearEquiv : E →ₗ[ℝ] E) = Q := by
    refine le_antisymm (hinv g) fun x hx => ⟨τ g⁻¹ x, hinv g⁻¹ ⟨x, hx, rfl⟩, ?_⟩
    change (τ g * τ g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  refine ⟨Q, inferInstance, le_sup_left.trans hQ₀, hinv', fun g => ?_⟩
  rintro _ ⟨y, hy, rfl⟩ hy1
  have hy1' : ‖y‖ = 1 := by rw [← hy1]; exact ((ρ g).norm_map y).symm
  obtain ⟨z, hz, hyz⟩ := hd g y hy1'.le
  refine ⟨τ g y - z, Q.sub_mem (hinv g ⟨y, hy, rfl⟩)
    (hQ₀ ((le_sup_right : (⨆ g, T g) ≤ Q₀) (Submodule.mem_iSup_of_mem g hz))), ?_⟩
  rw [← norm_neg]
  convert hyz using 2
  change -(ρ g y - (τ g y - z)) = (τ g y - ρ g y) - z
  abel

end Compact

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear map of Euclidean spaces takes some orthonormal basis to an orthogonal family. -/
theorem exists_orthonormalBasis_inner_map_eq_zero {F F' : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] (T : F →ₗ[ℝ] F') :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∀ i j, i ≠ j → ⟪T (b i), T (b j)⟫ = 0 := by
  have hS : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
  refine ⟨hS.eigenvectorBasis rfl, fun i j hij => ?_⟩
  have h1 : ⟪(LinearMap.adjoint T ∘ₗ T) (hS.eigenvectorBasis rfl i),
      hS.eigenvectorBasis rfl j⟫ = 0 := by
    rw [hS.apply_eigenvectorBasis rfl i, real_inner_smul_left,
      (hS.eigenvectorBasis rfl).orthonormal.2 hij, mul_zero]
  rwa [LinearMap.comp_apply, LinearMap.adjoint_inner_left] at h1

/-- **An isometry between nearby subspaces.** Let `A` and `B` be subspaces of the same finite
dimension and let `B` be `δ`-close to `A`. There is a linear isometry `f` of `B` onto `A` with
`‖f x - x‖ ≤ c ‖x‖` for some `c < 2 δ`. -/
theorem exists_linearIsometryEquiv_norm_sub_le {A B : Submodule ℝ E} [FiniteDimensional ℝ A]
    [FiniteDimensional ℝ B] (hdim : finrank ℝ B = finrank ℝ A) {δ : ℝ} (hδ : 0 < δ)
    (h : IsCloseTo B A δ) :
    ∃ (f : B ≃ₗᵢ[ℝ] A) (c : ℝ), c < 2 * δ ∧ ∀ x : B, ‖(f x : E) - x‖ ≤ c * ‖x‖ := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · let f : B ≃ₗᵢ[ℝ] A := (stdOrthonormalBasis ℝ B).repr.trans ((LinearIsometryEquiv.piLpCongrLeft
      2 ℝ ℝ (finCongr hdim)).trans (stdOrthonormalBasis ℝ A).repr.symm)
    refine ⟨f, 2, by linarith, fun x => ?_⟩
    have h1 : ‖(f x : E)‖ = ‖x‖ := f.norm_map x
    refine (norm_sub_le _ _).trans_eq ?_
    rw [h1, two_mul]
    rfl
  -- The restriction `T` of the orthogonal projection onto `A`, and an orthonormal eigenbasis of
  -- `T* T`.
  let T : B →ₗ[ℝ] A := A.orthogonalProjectionOnto.toLinearMap ∘ₗ B.subtype
  have hT (x : B) (y : A) : ⟪(T x : E), (y : E)⟫ = ⟪(x : E), (y : E)⟫ :=
    A.inner_starProjection_left_eq_right _ _ |>.trans (by
      rw [A.starProjection_eq_self_iff.2 y.2]
      rfl)
  obtain ⟨b, hTT⟩ := exists_orthonormalBasis_inner_map_eq_zero T
  have hb1 (i) : ‖(b i : E)‖ = 1 := b.orthonormal.1 i
  have hdist (i) : ‖(b i : E) - T (b i)‖ < δ := by
    obtain ⟨x', hx', hlt⟩ := h (b i) (b i).2 (hb1 i)
    refine lt_of_le_of_lt ?_ hlt
    have h1 := A.dist_starProjection_eq_infDist (b i : E)
    rw [dist_eq_norm] at h1
    refine h1.trans_le ?_
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hx'
  have hTne (i) : T (b i) ≠ 0 := fun h0 => by
    have h1 := hdist i
    rw [h0, Submodule.coe_zero, sub_zero, hb1] at h1
    exact absurd h1 (not_lt.2 hδ1)
  have hTpos (i) : 0 < ‖T (b i)‖ := norm_pos_iff.2 (hTne i)
  let a (i : Fin (finrank ℝ B)) : A := ‖T (b i)‖⁻¹ • T (b i)
  have ha : Orthonormal ℝ a := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [a]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hTpos i).ne']
    · simp only [a]
      rw [real_inner_smul_left, real_inner_smul_right, hTT i j hij, mul_zero, mul_zero]
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : B →ₗᵢ[ℝ] A, ∀ i, f₀ (b i) = a i := by
    have h1 (i) : b.toBasis.constr ℝ a (b i) = a i := by
      rw [← b.coe_toBasis, Basis.constr_basis]
    refine ⟨LinearMap.isometryOfOrthonormal (b.toBasis.constr ℝ a) (v := b.toBasis)
      (by rw [b.coe_toBasis]; exact b.orthonormal) (by
        convert ha using 1
        funext i
        rw [Function.comp_apply, b.coe_toBasis, h1]), h1⟩
  -- The vectors `a i - b i` are orthogonal and shorter than `2 δ`.
  let v (i : Fin (finrank ℝ B)) : E := a i - b i
  have hab (i j) (hij : i ≠ j) : ⟪(a i : E), (b j : E)⟫ = 0 := by
    rw [real_inner_comm, ← hT, real_inner_comm]
    change ⟪a i, T (b j)⟫ = 0
    simp only [a]
    rw [real_inner_smul_left, hTT i j hij, mul_zero]
  have hv (i j) (hij : i ≠ j) : ⟪v i, v j⟫ = 0 := by
    have h1 : ⟪(a i : E), (a j : E)⟫ = 0 := ha.2 hij
    have h2 : ⟪(b i : E), (b j : E)⟫ = 0 := b.orthonormal.2 hij
    simp only [v]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, hab i j hij, real_inner_comm,
      hab j i hij.symm]
    ring
  obtain ⟨c, hc0, hc, hvc⟩ : ∃ c, 0 ≤ c ∧ c < 2 * δ ∧ ∀ i, ‖v i‖ ≤ c := by
    have h1 (i) : ‖v i‖ < 2 * δ := by
      have h2 : (a i : E) - T (b i) = (1 - ‖T (b i)‖) • (a i : E) := by
        rw [sub_smul, one_smul]
        congr 1
        simp only [a, Submodule.coe_smul]
        rw [smul_smul, mul_inv_cancel₀ (hTpos i).ne', one_smul]
      have h3 : ‖(a i : E)‖ = 1 := ha.1 i
      have h4 : ‖(a i : E) - T (b i)‖ ≤ ‖(b i : E) - T (b i)‖ := by
        rw [h2, norm_smul, h3, mul_one, Real.norm_eq_abs, ← hb1 i]
        exact abs_norm_sub_norm_le _ _
      calc ‖v i‖ = ‖((a i : E) - T (b i)) - ((b i : E) - T (b i))‖ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
        _ < 2 * δ := by linarith [hdist i]
    rcases isEmpty_or_nonempty (Fin (finrank ℝ B)) with hE | hE
    · exact ⟨0, le_rfl, by linarith, fun i => hE.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
      exact ⟨‖v i‖, norm_nonneg _, h1 i, hi⟩
  refine ⟨f₀.toLinearIsometryEquiv hdim, c, hc, fun x => ?_⟩
  change ‖(f₀ x : E) - x‖ ≤ c * ‖x‖
  let β (i : Fin (finrank ℝ B)) : ℝ := b.repr x i
  have hx : x = ∑ i, β i • b i := (b.sum_repr x).symm
  have h1 : (f₀ x : E) - x = ∑ i, β i • v i := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hf₀, v, smul_sub, Finset.sum_sub_distrib,
      Submodule.coe_sum, Submodule.coe_smul]
  have h2 : ‖∑ i, β i • v i‖ ^ 2 = ∑ i, β i ^ 2 * ‖v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · intro j _ hj
      rw [real_inner_smul_left, real_inner_smul_right, hv i j hj.symm, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 : ‖x‖ ^ 2 = ∑ i, β i ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), h1, h2, mul_pow, h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hvc i) 2) (sq_nonneg _)

/-- Powers of two isometries: if `‖g x - V x‖ ≤ c ‖x‖` on the subspace `K`, preserved by `g`, then
`‖g ^ m x - V ^ m x‖ ≤ m c ‖x‖` on `K`. -/
theorem norm_pow_sub_pow_le {K : Submodule ℝ E} (V : E ≃ₗᵢ[ℝ] E) (g : K ≃ₗᵢ[ℝ] K) {c : ℝ}
    (hc : ∀ x : K, ‖(g x : E) - V x‖ ≤ c * ‖x‖) (m : ℕ) (x : K) :
    ‖((g ^ m) x : E) - (V ^ m) x‖ ≤ m * c * ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((g ^ (m + 1)) x : E) - (V ^ (m + 1)) x =
        ((g ((g ^ m) x) : K) - V ((g ^ m) x : K)) + V (((g ^ m) x : K) - (V ^ m) x) := by
      rw [pow_succ', pow_succ', map_sub]
      change (g ((g ^ m) x) : E) - V ((V ^ m) x) = _
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [V.norm_map]
    have h2 := hc ((g ^ m) x)
    rw [LinearIsometryEquiv.norm_map] at h2
    push_cast
    linarith

/-- **Isometries of finite order on almost invariant subspaces.** Let `V` be a linear isometry of a
Euclidean space with `V ^ q = 1`, `q ≥ 1`, and let `K` be a finite-dimensional subspace such that
`V(K)` is `δ`-close to `K`. There is a linear isometry `V₀` of `K` with `V₀ ^ q = 1` and
`‖V x - V₀ x‖ ≤ c ‖x‖` on `K` for some `c < 2 δ (2 q + 1)`. -/
theorem exists_isometry_finiteOrder_of_isCloseTo (V : E ≃ₗᵢ[ℝ] E) {q : ℕ} (hq : q ≠ 0)
    (hV : V ^ q = 1) (K : Submodule ℝ E) [FiniteDimensional ℝ K] {δ : ℝ} (hδ : 0 < δ)
    (h : IsCloseTo (K.map (V.toLinearEquiv : E →ₗ[ℝ] E)) K δ) :
    ∃ (V₀ : K ≃ₗᵢ[ℝ] K) (c : ℝ), V₀ ^ q = 1 ∧ c < 2 * δ * (2 * q + 1) ∧
      ∀ x : K, ‖V x - V₀ x‖ ≤ c * ‖x‖ := by
  have hdim : finrank ℝ (K.map (V.toLinearEquiv : E →ₗ[ℝ] E)) = finrank ℝ K :=
    LinearEquiv.finrank_map_eq V.toLinearEquiv K
  obtain ⟨f, c, hc, hf⟩ := exists_linearIsometryEquiv_norm_sub_le hdim hδ h
  let g : K ≃ₗᵢ[ℝ] K := (V.submoduleMap K).trans f
  have hg (x : K) : ‖(g x : E) - V x‖ ≤ c * ‖x‖ := by
    exact (hf (V.submoduleMap K x)).trans_eq (congrArg (c * ·) ((V.submoduleMap K).norm_map x))
  obtain ⟨V₀, hV₀, hd⟩ := exists_pow_eq_one_norm_sub_le g hq (η := q * c) fun x => by
    have h1 := norm_pow_sub_pow_le V g hg q x
    rw [hV] at h1
    exact h1
  refine ⟨V₀, (q + 1) * c, hV₀, ?_, fun x => ?_⟩
  · have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
    nlinarith
  · calc ‖V x - V₀ x‖ = ‖(V x - g x) + ((g x - V₀ x : K) : E)‖ := by
          rw [Submodule.coe_sub]; congr 1; abel
      _ ≤ c * ‖x‖ + q * c * ‖x‖ := (norm_add_le _ _).trans
          (add_le_add (by rw [norm_sub_rev]; exact hg x) (hd x))
      _ = _ := by ring

end Euclidean

end TopComb.LeraySchauder
