module

public import TopComb.KTheory.StructuredIndex.PoleDivisibility
public import TopComb.TransformationGroups.FixedPointRepresentationsFamilies

/-!
# Families of linear isomorphisms between two representations of a group of order two

Let `γ₀`, `γ₁` be linear involutions of real vector spaces `V₀`, `V₁`, and let `L_x : V₀ → V₁` be a
family of linear isomorphisms, for the points `x` of the unit sphere of `E`, with
`L_{-x} γ₀ = γ₁ L_x`. If the dimension of `E` is `n + 1`, then the difference of the traces of `γ₀`
and `γ₁` is divisible by `2 · 2 ^ Φ(n)` (`TopComb.exists_trace_eq_of_family`). If the family is
homotopic to a constant family, then the difference is divisible by `2 · 2 ^ Φ(n + 1)`
(`TopComb.exists_trace_eq_of_homotopy`), since the family extends to a family on the sphere of the
next dimension.
-/

@[expose] public section

noncomputable section

open TauCeti (adamsCliffordExp)
open Module Matrix Metric Set Topology
open scoped unitInterval

namespace TopComb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V₀ V₁ : Type}
  [AddCommGroup V₀] [Module ℝ V₀] [TopologicalSpace V₀] [FiniteDimensional ℝ V₀]
  [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁] [IsTopologicalAddGroup V₁]
  [ContinuousSMul ℝ V₁] [T2Space V₁] [FiniteDimensional ℝ V₁]

/-- The matrices of a continuous family of linear isomorphisms. -/
theorem exists_matrix_family {X : Type*} [TopologicalSpace X] (x₀ : X) {L : X → V₀ ≃ₗ[ℝ] V₁}
    (hL : IsContinuousFamily L) {γ₀ : V₀ →ₗ[ℝ] V₀} {γ₁ : V₁ →ₗ[ℝ] V₁} (h0 : ∀ v, γ₀ (γ₀ v) = v)
    (h1 : ∀ v, γ₁ (γ₁ v) = v) :
    ∃ (n : ℕ) (D₀ D₁ : Matrix (Fin n) (Fin n) ℝ) (f : C(X, Matrix (Fin n) (Fin n) ℝ)),
      D₀ * D₀ = 1 ∧ D₁ * D₁ = 1 ∧ (∀ x, (f x).det ≠ 0) ∧ D₀.trace = LinearMap.trace ℝ V₁ γ₁ ∧
        D₁.trace = LinearMap.trace ℝ V₀ γ₀ ∧
          (∀ x y, (∀ u, L x (γ₀ u) = γ₁ (L y u)) → f x * D₁ = D₀ * f y) ∧
            ∀ x y, (∀ u, L x u = L y u) → f x = f y := by
  let b₀ : Basis (Fin (finrank ℝ V₀)) ℝ V₀ := finBasis ℝ V₀
  let b₁ : Basis (Fin (finrank ℝ V₀)) ℝ V₁ := finBasisOfFinrankEq ℝ V₁ (L x₀).finrank_eq.symm
  have hf : Continuous fun x ↦ LinearMap.toMatrix b₀ b₁ (L x).toLinearMap := by
    refine continuous_matrix fun i j ↦ ?_
    have h2 : Continuous fun x ↦ b₁.equivFun (L x (b₀ j)) :=
      b₁.equivFun.toLinearMap.continuous_of_finiteDimensional.comp
        (hL.continuous.comp (continuous_id.prodMk continuous_const))
    have h3 (x) : LinearMap.toMatrix b₀ b₁ (L x).toLinearMap i j = b₁.equivFun (L x (b₀ j)) i := by
      rw [LinearMap.toMatrix_apply, Basis.equivFun_apply]
      rfl
    simp_rw [h3]
    exact (continuous_apply i).comp h2
  refine ⟨_, LinearMap.toMatrix b₁ b₁ γ₁, LinearMap.toMatrix b₀ b₀ γ₀, ⟨_, hf⟩, ?_, ?_, fun x ↦ ?_,
    ?_, ?_, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [← LinearMap.toMatrix_comp, show γ₁ ∘ₗ γ₁ = LinearMap.id from LinearMap.ext h1,
      LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, show γ₀ ∘ₗ γ₀ = LinearMap.id from LinearMap.ext h0,
      LinearMap.toMatrix_id]
  · exact ((L x).isUnit_det b₀ b₁).ne_zero
  · exact (LinearMap.trace_eq_matrix_trace ℝ b₁ γ₁).symm
  · exact (LinearMap.trace_eq_matrix_trace ℝ b₀ γ₀).symm
  · change LinearMap.toMatrix b₀ b₁ _ * _ = _ * LinearMap.toMatrix b₀ b₁ _
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext hxy)
  · exact congrArg (LinearMap.toMatrix b₀ b₁) (LinearMap.ext hxy)

/-- The trace of a linear involution, as the trace of a matrix, for the families on a sphere. -/
theorem ClutchingDivisible.exists_trace_eq_of_family [Nontrivial E] {M : ℕ}
    (h : ClutchingDivisible E M) {L : sphere (0 : E) 1 → V₀ ≃ₗ[ℝ] V₁} (hL : IsContinuousFamily L)
    {γ₀ : V₀ →ₗ[ℝ] V₀} {γ₁ : V₁ →ₗ[ℝ] V₁} (h0 : ∀ v, γ₀ (γ₀ v) = v) (h1 : ∀ v, γ₁ (γ₁ v) = v)
    (hg : ∀ x u, L (-x) (γ₀ u) = γ₁ (L x u)) :
    ∃ z : ℤ, LinearMap.trace ℝ V₀ γ₀ - LinearMap.trace ℝ V₁ γ₁ = M * z := by
  obtain ⟨x, hx⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨n, D₀, D₁, f, h2, h3, hf, h4, h5, h6, -⟩ := exists_matrix_family ⟨x, hx⟩ hL h0 h1
  rw [← h4, ← h5]
  exact h n D₀ D₁ f f.continuous hf h2 h3 fun x ↦ h6 _ _ (hg x)

/-- **Families of isomorphisms on a sphere.** Let `γ₀`, `γ₁` be linear involutions of real vector
spaces `V₀`, `V₁`, and let `L` be a continuous family of linear isomorphisms `V₀ → V₁` on the unit
sphere of a space of dimension `n + 1` with `L_{-x} γ₀ = γ₁ L_x`. Then the difference of the traces
of `γ₀` and `γ₁` is divisible by `2 · 2 ^ Φ(n)`. -/
theorem exists_trace_eq_of_family [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {L : sphere (0 : E) 1 → V₀ ≃ₗ[ℝ] V₁} (hL : IsContinuousFamily L)
    {γ₀ : V₀ →ₗ[ℝ] V₀} {γ₁ : V₁ →ₗ[ℝ] V₁} (h0 : ∀ v, γ₀ (γ₀ v) = v) (h1 : ∀ v, γ₁ (γ₁ v) = v)
    (hg : ∀ x u, L (-x) (γ₀ u) = γ₁ (L x u)) :
    ∃ z : ℤ, LinearMap.trace ℝ V₀ γ₀ - LinearMap.trace ℝ V₁ γ₁ =
      2 * 2 ^ adamsCliffordExp n * z := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨z, hz⟩ := (clutchingDivisible_adamsCliffordExp hE).exists_trace_eq_of_family hL h0 h1 hg
  exact ⟨z, by rw [hz]; push_cast; rfl⟩

/-- The point `s x` of the unit ball. -/
def radialBallPoint (p : sphere (0 : E) 1 × I) : closedBall (0 : E) 1 :=
  ⟨(p.2 : ℝ) • (p.1 : E), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
    exact p.2.2.2⟩

theorem norm_radialBallPoint (p : sphere (0 : E) 1 × I) :
    ‖(radialBallPoint p : E)‖ = p.2 := by
  change ‖(p.2 : ℝ) • (p.1 : E)‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
    abs_of_nonneg p.2.2.1]

theorem isQuotientMap_radialBallPoint [FiniteDimensional ℝ E] [Nontrivial E] :
    IsQuotientMap (radialBallPoint (E := E)) := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  have hc : Continuous (radialBallPoint (E := E)) := .subtype_mk (by fun_prop) _
  refine hc.isClosedMap.isQuotientMap hc fun d ↦ ?_
  have hd : ‖(d : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
  by_cases h : (d : E) = 0
  · obtain ⟨x, hx⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
    refine ⟨(⟨x, hx⟩, 0), Subtype.ext ?_⟩
    change (0 : ℝ) • x = d
    rw [zero_smul, h]
  · have h2 : ‖(d : E)‖ ≠ 0 := norm_ne_zero_iff.2 h
    refine ⟨(⟨‖(d : E)‖⁻¹ • (d : E), ?_⟩, ⟨‖(d : E)‖, norm_nonneg _, hd⟩), Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2]
    · exact smul_inv_smul₀ h2 _

/-- **Families of isomorphisms on a sphere which are homotopic to a constant family.** Let `γ₀`,
`γ₁` be linear involutions of real vector spaces `V₀`, `V₁`, let `S` be the unit sphere of a space
of dimension `n ≥ 1`, and let `L_{(x, s)} : V₀ → V₁` be a continuous family of linear isomorphisms
for `x ∈ S`, `0 ≤ s ≤ 1`, which does not depend on `x` for `s = 0`, and with
`L_{(-x, 1)} γ₀ = γ₁ L_{(x, 1)}`. Then the difference of the traces of `γ₀` and `γ₁` is divisible by
`2 · 2 ^ Φ(n)`. -/
theorem exists_trace_eq_of_homotopy [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n)
    (hn : n ≠ 0) {L : sphere (0 : E) 1 × I → V₀ ≃ₗ[ℝ] V₁} (hL : IsContinuousFamily L)
    {γ₀ : V₀ →ₗ[ℝ] V₀} {γ₁ : V₁ →ₗ[ℝ] V₁} (h0 : ∀ v, γ₀ (γ₀ v) = v) (h1 : ∀ v, γ₁ (γ₁ v) = v)
    (hg : ∀ x u, L (-x, 1) (γ₀ u) = γ₁ (L (x, 1) u)) (hc : ∀ x y u, L (x, 0) u = L (y, 0) u) :
    ∃ z : ℤ, LinearMap.trace ℝ V₀ γ₀ - LinearMap.trace ℝ V₁ γ₁ =
      2 * 2 ^ adamsCliffordExp n * z := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x₀, hx₀⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨m, D₀, D₁, f, h2, h3, hf, h4, h5, h6, h7⟩ :=
    exists_matrix_family (⟨x₀, hx₀⟩, (0 : I)) hL h0 h1
  let q : C(sphere (0 : E) 1 × I, closedBall (0 : E) 1) :=
    ⟨radialBallPoint, isQuotientMap_radialBallPoint.continuous⟩
  have hq : IsQuotientMap q := isQuotientMap_radialBallPoint
  have hfq (a b) (hpq : q a = q b) : f a = f b := by
    obtain ⟨x, s⟩ := a
    obtain ⟨y, t⟩ := b
    have hpq' : radialBallPoint (x, s) = radialBallPoint (y, t) := hpq
    obtain rfl : s = t := Subtype.ext (by
      have h8 := congrArg (fun d : closedBall (0 : E) 1 ↦ ‖(d : E)‖) hpq'
      simpa only [norm_radialBallPoint] using h8)
    by_cases hs : s = 0
    · subst hs
      exact h7 _ _ (hc x y)
    · have h8 : (s : ℝ) • (x : E) = (s : ℝ) • (y : E) := congrArg Subtype.val hpq'
      have h9 : x = y := Subtype.ext
        (smul_right_injective E (fun h ↦ hs (Subtype.ext h) : (s : ℝ) ≠ 0) h8)
      rw [h9]
  let F : C(closedBall (0 : E) 1, Matrix (Fin m) (Fin m) ℝ) := hq.lift f hfq
  have hF (p : sphere (0 : E) 1 × I) : F (radialBallPoint p) = f p :=
    DFunLike.congr_fun (hq.lift_comp f hfq) p
  have hF1 (x : sphere (0 : E) 1) : F ⟨x, sphere_subset_closedBall x.2⟩ = f (x, 1) := by
    rw [← hF]
    exact congrArg F (Subtype.ext (one_smul ℝ (x : E)).symm)
  have h8 : ClutchingDivisible (E × ℝ) (2 * 2 ^ adamsCliffordExp n) :=
    clutchingDivisible_adamsCliffordExp (by rw [finrank_prod, finrank_self, hE])
  obtain ⟨z, hz⟩ := h8.exists_trace_eq_of_extension h2 h3 F (fun d ↦ by
    obtain ⟨p, rfl⟩ := isQuotientMap_radialBallPoint.surjective d
    rw [hF]
    exact hf p) fun x ↦ by
      rw [hF1, hF1]
      exact h6 _ _ (hg x)
  refine ⟨z, ?_⟩
  rw [← h4, ← h5, hz]
  push_cast
  rfl

end TopComb
