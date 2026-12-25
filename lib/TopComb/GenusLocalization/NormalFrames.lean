module

public import TopComb.CircleSigns.SignLemma
public import TopComb.GenusLocalization.NormalBlocks
public import TopComb.GenusLocalization.PathFrames

/-!
# Frames of the normal bundle along a path

Let the circle act smoothly on `M`, let `w = exp(2 π i u / r)`, let `f : N → M` be a map into the
fixed point set of `w`, and let `ξ → N` be a vector bundle with a fibrewise linear map to the
tangent bundle of `M`, for example the normal bundle of a component of the fixed point set. Along a
path between two fixed points of the circle, a weight frame of the tangent space gives a path of
frames of `ξ`, if the tangent bundle is stably framed. At the end of the path the coordinates change
by an operator whose determinant is positive if and only if the sum of the integers `n_j` is even,
where the weights at the two ends are `m_j` and `m_j + r n_j`
(`TopComb.GenusLocalization.exists_normal_frame`).
-/

@[expose] public section

noncomputable section

open Bundle Module Set unitInterval
open scoped Manifold ContDiff
open TopComb.CircleSigns

namespace TopComb.GenusLocalization

/-- If `-1` is not an eigenvalue of `w`, then the sum of the numbers `n_j` is even. -/
theorem even_sum_of_forall_ne {q : ℕ} {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {r : ℕ} {u : ℤ} {m m' n : Fin q → ℤ} {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)}
    {K' : V →L[ℝ] V} {U : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)}
    (hQ : IsWeightSquare r u m m' n K K' U) (h : ∀ j, weightVal m (u / r) j ≠ -1) :
    Even (∑ j, n j) := by
  refine hQ.even_sum_iff.2 ?_
  have h₁ : minusPart (F := F) (weightVal m (u / r)) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) (zero_smul ℝ v.2)
    have h₂ : (weightVal m (u / r) j).re ≠ -1 := fun h₂ ↦ h j (by
      have h₃ := (re_eq_one_iff (z := -weightVal m (u / r) j)
        ((norm_neg _).trans (Circle.norm_coe _))).1 (by rw [Complex.neg_re, h₂, neg_neg])
      rw [← h₃, neg_neg])
    change ((if _ then (1 : ℝ) else 0 : ℝ) : ℂ) * v.1 j = 0
    rw [ite_eq_right h₂, Complex.ofReal_zero, zero_mul]
  have h₂ : blockMap K (minusPart (F := F) (weightVal m (u / r))) = 1 := by
    rw [h₁, blockMap, mul_zero, sub_zero, zero_add]
  rw [h₂]
  exact zero_lt_one.trans_eq LinearMap.det_id.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [MulAction Circle M] [ContMDiffConstSMul J ∞ Circle M] [ContMDiffSMul (𝓡 1) J ∞ Circle M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {A : Set M}
  {N : Type*} [TopologicalSpace N] {Fξ : Type*} [NormedAddCommGroup Fξ] [NormedSpace ℝ Fξ]
  [FiniteDimensional ℝ Fξ] {ξ : N → Type*} [∀ b, AddCommGroup (ξ b)] [∀ b, Module ℝ (ξ b)]
  [∀ b, TopologicalSpace (ξ b)] [TopologicalSpace (TotalSpace Fξ ξ)] [FiberBundle Fξ ξ]
  [VectorBundle ℝ Fξ ξ] {f : N → M} (D : ∀ x, ξ x →ₗ[ℝ] E)
  (hD : Continuous fun p : TotalSpace Fξ ξ ↦ tangentAt J (f p.proj) (D p.proj p.2))
  {q : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

include hD

/-- **Frames of the normal bundle along a path.** Let `ξ → N` be a vector bundle with a continuous
and fibrewise linear map `D` to the tangent bundle of `M`, such that `D v` is fixed by the
differential of `w = exp(2 π i u / r)` for `v = 0` only. Let `γ` be a path in `N` whose ends are
fixed points of the circle with the weights `m_j` and `m_j + r n_j`, and let `η_j` be the
eigenvalues of `w`, with `Im η_j ≥ 0`. If the rank of `ξ` is the real dimension of the space of the
coordinates with `η_j ≠ 1`, then there is a path of isomorphisms `B_s` from this space to
`ξ_{γ(s)}`, which is inverse to the coordinates given by the weight frame at the beginning; at the
end it differs by an operator `T`, and `det T > 0` if and only if `∑ n_j` is even. This sum is even
if `-1` is not an eigenvalue. -/
theorem exists_normal_frame (θ : TangentFraming J A V W) {r : ℕ} (hr : 0 < r) {u : ℤ}
    (hu : Odd u) (hur : IsCoprime u r) {m m' n : Fin q → ℤ} (hn : ∀ j, m' j - m j = r * n j)
    {η : Fin q → ℂ} (hη : ∀ j, η j = weightVal m (u / r) j) (him : ∀ j, 0 ≤ (η j).im)
    (hrank : finrank ℝ Fξ = finrank ℝ (NormalCoord η))
    (hDw : ∀ x (v : ξ x), dAct J (Circle.exp (2 * Real.pi * (u / r))) (f x) (D x v) = D x v → v = 0)
    {γ : I → N} (hγ : Continuous γ)
    (hw : ∀ s, Circle.exp (2 * Real.pi * (u / r)) • f (γ s) = f (γ s))
    (hA : ∀ (c : Circle) s, c • f (γ s) ∈ A) {e e' : ((Fin q → ℂ) × F) ≃L[ℝ] E}
    (he : IsWeightFrame J m (f (γ 0)) e) (he' : IsWeightFrame J m' (f (γ 1)) e') :
    ∃ (B : ∀ s, NormalCoord η ≃ₗ[ℝ] ξ (γ s)) (T : NormalCoord η →L[ℝ] NormalCoord η),
      (Continuous fun p : I × NormalCoord η ↦ (⟨γ p.1, B p.1 p.2⟩ : TotalSpace Fξ ξ)) ∧
        (∀ z, normalProj F η (e.symm (D (γ 0) (B 0 z))) = z) ∧
        (∀ z, normalProj F η (e'.symm (D (γ 1) (B 1 z))) = T z) ∧
        LinearMap.det (T : NormalCoord η →ₗ[ℝ] NormalCoord η) ≠ 0 ∧
        (0 < LinearMap.det (T : NormalCoord η →ₗ[ℝ] NormalCoord η) ↔ Even (∑ j, n j)) ∧
        ((∀ j, η j ≠ -1) → Even (∑ j, n j)) := by
  obtain rfl : η = weightVal m (u / r) := funext hη
  have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
  have hf : Continuous f := (FiberBundle.continuous_proj E (TangentSpace J : M → Type _)).comp
    (hD.comp (Trivialization.continuous_zeroSection ℝ))
  obtain ⟨K, K', Q, h, hQ, hh, hhb, hhw, hh0, hh1⟩ :=
    exists_weightSquare θ hr hu hur hn (hf.comp hγ) hw hA he he'
  have h1 (j) : ‖weightVal m (u / r) j‖ = 1 := Circle.norm_coe _
  obtain ⟨T, hKT, hT, hTd⟩ := exists_normal_block h1 him hQ.isUnit_left hQ.commute
  let h' (s : I) : ((Fin q → ℂ) × F) ≃ₗ[ℝ] E := LinearEquiv.ofBijective (h s).toLinearMap (hhb s)
  have hh' (s v) : h' s v = h s v := rfl
  -- the coordinates of the normal bundle
  have hinj (s : I) : Function.Injective fun v : ξ (γ s) ↦
      normalProj F (weightVal m (u / r)) ((h' s).symm (D (γ s) v)) := by
    refine (injective_iff_map_eq_zero ((normalProj F (weightVal m (u / r))).toLinearMap ∘ₗ
      (h' s).symm.toLinearMap ∘ₗ D (γ s))).2 fun v hv ↦ hDw _ v ?_
    have h₁ := (diagMap_eq_self_iff (weightVal m (u / r)) ((h' s).symm (D (γ s) v))).2 hv
    have h₂ := hhw s ((h' s).symm (D (γ s) v))
    rw [show weightRot F m (u / r) ((h' s).symm (D (γ s) v)) = _ from h₁, ← hh',
      (h' s).apply_symm_apply] at h₂
    exact h₂
  have hbij (s : I) : Function.Bijective fun v : ξ (γ s) ↦
      (normalProj F (weightVal m (u / r))).toLinearMap ((h' s).symm (D (γ s) v)) := by
    have : FiniteDimensional ℝ (ξ (γ s)) :=
      (VectorBundle.continuousLinearEquivAt ℝ Fξ ξ (γ s)).toLinearEquiv.symm.finiteDimensional
    exact ⟨hinj s, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (normalProj F (weightVal m (u / r))).toLinearMap ∘ₗ (h' s).symm.toLinearMap ∘ₗ
        D (γ s)) (((VectorBundle.continuousLinearEquivAt ℝ Fξ ξ
          (γ s)).toLinearEquiv.finrank_eq).trans hrank)).1 (hinj s)⟩
  obtain ⟨B, hB, hBc⟩ := exists_complement_frame (F := E) (E := (TangentSpace J : M → Type _))
    (f := f) D hD hγ h' hh (normalProj F (weightVal m (u / r))).toLinearMap hbij
  have h₀ (v : E) : (h' 0).symm v = e.symm v := by
    rw [LinearEquiv.symm_apply_eq, hh', hh0, e.apply_symm_apply]
  have h₁ (v : E) : e'.symm v = K ((h' 1).symm v) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ← hh1, ← hh', (h' 1).apply_symm_apply]
  refine ⟨B, T, hBc, fun z ↦ ?_, fun z ↦ ?_, hT, hTd.trans hQ.even_sum_iff.symm,
    even_sum_of_forall_ne hQ⟩
  · rw [← h₀]
    exact hB 0 z
  · rw [h₁, hKT]
    exact congrArg T (hB 1 z)

end TopComb.GenusLocalization
