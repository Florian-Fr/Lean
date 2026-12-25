module

public import TopComb.TransformationGroups.SphereInvolutions.AcyclicFixedSets
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Orientations of fixed sets with a trivial normal bundle

Let `T` be a smooth involution of a manifold `M` and `ι : M → V` a smooth map to a euclidean space
that is an immersion along the fixed set of `T`. Suppose that the tangent space of the fixed set at
`y`, as a subspace of `V`, is the kernel of a surjective linear map `Λ y : V → F` that depends
continuously on `y`. Then the gradients of the components of `Λ` trivialize the normal bundle of the
fixed set in `V`, and the fixed set is orientable: a frame is positive if it gives a positive frame
of `V` together with the gradients.

* `TopComb.linearIndependent_gradients`: the gradients are linearly independent of the kernel;
* `TopComb.nonempty_fixedOrientation_of_ker`: the fixed set is orientable.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Function

open scoped Manifold ContDiff

namespace TopComb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {r k : ℕ}

/-- The gradients of the components of a linear map `Λ : V → F` for a basis of `F`. -/
def gradients (B : Basis (Fin r) ℝ F) (Λ : V →L[ℝ] F) (j : Fin r) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((B.coord j).toContinuousLinearMap.comp Λ)

theorem inner_gradients (B : Basis (Fin r) ℝ F) (Λ : V →L[ℝ] F) (j : Fin r) (v : V) :
    inner ℝ (gradients B Λ j) v = B.coord j (Λ v) := by
  rw [gradients, InnerProductSpace.toDual_symm_apply]
  rfl

theorem continuous_gradients (B : Basis (Fin r) ℝ F) (j : Fin r) :
    Continuous fun Λ : V →L[ℝ] F => gradients B Λ j :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (continuous_const.clm_comp continuous_id)

/-- **The gradients of a surjective linear map are normal to the kernel**: together with linearly
independent vectors of the kernel they are linearly independent. -/
theorem linearIndependent_gradients (B : Basis (Fin r) ℝ F) {Λ : V →L[ℝ] F} (hΛ : Surjective Λ)
    {v : Fin k → V} (hv : LinearIndependent ℝ v) (h : ∀ i, Λ (v i) = 0) :
    LinearIndependent ℝ (Sum.elim (gradients B Λ) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  set u := ∑ j, c (.inl j) • gradients B Λ j with hu
  have h1 : ∀ w, inner ℝ u w = ∑ j, c (.inl j) * B.coord j (Λ w) := fun w => by
    rw [hu, sum_inner]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, inner_gradients]
  have h2 : Λ u = 0 := by
    rw [eq_neg_of_add_eq_zero_left hc, map_neg, map_sum]
    simp [h]
  have h3 : u = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), h1, h2]
    simp
  have h4 : ∀ j, c (.inl j) = 0 := fun j => by
    obtain ⟨w, hw⟩ := hΛ (B j)
    have h5 := h1 w
    rw [h3, inner_zero_left, hw] at h5
    simpa [Finsupp.single_apply] using h5.symm
  rw [h3, zero_add] at hc
  rintro (j | i)
  · exact h4 j
  · exact Fintype.linearIndependent_iff.1 hv _ hc i

omit [FiniteDimensional ℝ V] in
/-- Replacing the last vectors of a frame by their images under a matrix multiplies the determinant
of the frame by that of the matrix. -/
theorem det_sumElim (B : Basis (Fin r ⊕ Fin k) ℝ V) (N : Fin r → V) {v w : Fin k → V}
    {A : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i, v i = ∑ j, A i j • w j) :
    B.det (Sum.elim N v) = A.det * B.det (Sum.elim N w) := by
  have h1 : B.toMatrix (Sum.elim N v) =
      B.toMatrix (Sum.elim N w) * (Matrix.fromBlocks 1 0 0 A).transpose := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases j with j | j
    · simp [Basis.toMatrix_apply, Matrix.one_apply]
    · simp [Basis.toMatrix_apply, h, mul_comm]
  rw [Basis.det_apply, Basis.det_apply, h1, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  {T : M → M}

/-- **Fixed sets with a trivial normal bundle are orientable.** Let `ι : M → V` be smooth, with
injective differential along the fixed set of the smooth involution `T`, and let the image of the
tangent space of the fixed set at `y` be the kernel of a surjective map `Λ y : V → F`, where `Λ` is
continuous. Then the fixed set has an orientation, as a manifold of dimension
`k = dim V - dim F`. -/
theorem nonempty_fixedOrientation_of_ker [NeZero k] (hT : Involutive T) (hsm : ContMDiff I I ∞ T)
    {ι : M → V} (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) {Λ : M → V →L[ℝ] F} (hΛ : Continuous Λ)
    (hinj : ∀ y, T y = y → Injective (mfderiv I 𝓘(ℝ, V) ι y))
    (hsurj : ∀ y, T y = y → Surjective (Λ y))
    (hker : ∀ y, T y = y → ∀ v : V, (∃ b : TangentSpace I y, (mfderiv I I T y b : E) = (b : E) ∧
      (mfderiv I 𝓘(ℝ, V) ι y b : V) = v) ↔ Λ y v = 0)
    (hdim : finrank ℝ V = finrank ℝ F + k) : Nonempty (FixedOrientation I T k) := by
  classical
  let d : ∀ y : M, E →L[ℝ] V := fun y => mfderiv I 𝓘(ℝ, V) ι y
  let C : Basis (Fin (finrank ℝ F)) ℝ F := finBasis ℝ F
  let B : Basis (Fin (finrank ℝ F) ⊕ Fin k) ℝ V :=
    (finBasisOfFinrankEq ℝ V hdim).reindex finSumFinEquiv.symm
  let D : ∀ y : M, (Fin k → E) → ℝ := fun y b =>
    B.det (Sum.elim (gradients C (Λ y)) fun i => d y (b i))
  -- The determinant does not vanish on the frames of the fixed set.
  have hD : ∀ y, T y = y → ∀ b : Fin k → TangentSpace I y, IsFixedFrame I T y b → D y b ≠ 0 := by
    intro y hy b hb
    have h1 : LinearIndependent ℝ fun i => d y (b i : E) :=
      hb.1.map' (d y).toLinearMap (LinearMap.ker_eq_bot.2 (hinj y hy))
    have h2 := linearIndependent_gradients C (hsurj y hy) h1 fun i =>
      (hker y hy _).1 ⟨b i, (hb.2 _).1 (Submodule.subset_span ⟨i, rfl⟩), rfl⟩
    exact ((B.is_basis_iff_det).1 ⟨h2, by
      rw [h2.span_eq_top_of_card_eq_finrank']
      simp [hdim]⟩).ne_zero
  have hsign : ∀ y (b c : Fin k → E), 0 < D y c → LinearIndependent ℝ c →
      (∀ i, b i ∈ Submodule.span ℝ (range c)) → (SameSide b c ↔ 0 < D y b) := by
    intro y b c hc hli hb
    obtain ⟨A, hA⟩ := exists_matrix_of_mem_span hb
    have h1 : D y b = A.det * D y c := det_sumElim B _ fun i => by
      rw [hA, map_sum]
      simp only [map_smul]
    rw [sameSide_iff_det_pos hli hA, h1, mul_pos_iff_of_pos_right hc]
  have hflip : ∀ y (c : Fin k → E), D y (flipFrame c) = -D y c := fun y c => by
    have h5 : D y (flipFrame c) = (flipMatrix k).det * D y c := det_sumElim B _ fun i => by
      rw [flipFrame_eq_sum, map_sum]
      simp only [map_smul]
    rw [h5, det_flipMatrix, neg_one_mul]
  -- Frames of the right length exist at each point.
  have hF : ∀ y, T y = y → ∃ b : Fin k → TangentSpace I y, IsFixedFrame I T y b ∧ 0 < D y b := by
    intro y hy
    obtain ⟨m, c, hc⟩ := exists_isFixedFrame I T y
    have h1 : LinearIndependent ℝ fun i => d y (c i : E) :=
      hc.1.map' (d y).toLinearMap (LinearMap.ker_eq_bot.2 (hinj y hy))
    have h2 : Submodule.span ℝ (range fun i => d y (c i : E)) =
        LinearMap.ker (Λ y).toLinearMap := by
      have h3 : (range fun i => d y (c i : E)) = d y '' range (fun i => c i : Fin m → E) :=
        range_comp (d y) (fun i => c i : Fin m → E)
      ext v
      rw [h3]
      change v ∈ Submodule.span ℝ ((d y).toLinearMap '' _) ↔ Λ y v = 0
      rw [Submodule.span_image, Submodule.mem_map, ← hker y hy v]
      exact exists_congr fun b => and_congr (hc.2 b) Iff.rfl
    have h3 : m = k := by
      have h4 := finrank_span_eq_card h1
      have h5 := (Λ y).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (hsurj y hy), finrank_top, ← h2, h4, Fintype.card_fin] at h5
      omega
    subst h3
    rcases lt_or_gt_of_ne (hD y hy c hc) with h4 | h4
    · exact ⟨flipFrame c, hc.flipFrame, (neg_pos.2 h4).trans_eq (hflip y c).symm⟩
    · exact ⟨c, hc, h4⟩
  let P : ∀ y : M, (Fin k → TangentSpace I y) → Prop := fun y b =>
    T y = y ∧ IsFixedFrame I T y b ∧ 0 < D y b
  refine ⟨⟨P, fun h => h.1, fun x hx => ?_⟩⟩
  obtain ⟨b, hb, hb0⟩ := hF x hx
  obtain ⟨P', hP', hPb⟩ := exists_orientsNear hT hsm hx hb
  obtain ⟨W, hW, hWx, h⟩ := (hP'.self_of_nhds hx).exists_field hx hPb
  refine ⟨W, hW, ?_⟩
  -- The determinant of the continuous frame `W` is positive near `x`.
  have hc : ∀ i, ContinuousAt (fun y => d y (W y i)) x := fun i => by
    have h1 : Continuous fun p : TangentBundle I M => (mfderiv I 𝓘(ℝ, V) ι p.1 p.2 : V) :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp
        (hι.continuous_tangentMap (by simp)))
    exact h1.continuousAt.comp (hW i)
  have hDc : ContinuousAt (fun y => D y (W y)) x := by
    have h1 : Continuous fun w : Fin (finrank ℝ F) ⊕ Fin k → V => B.det w := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      exact ((B.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
    refine h1.continuousAt.comp (continuousAt_pi.2 ?_)
    rintro (j | i)
    · exact ((continuous_gradients C j).comp hΛ).continuousAt
    · exact hc i
  have h0 : ∀ᶠ y in 𝓝 x, 0 < D y (W y) :=
    hDc.eventually (lt_mem_nhds (hb0.trans_eq (congrArg (D x) hWx).symm))
  filter_upwards [h, h0] with y hy hy0 hTy
  have hf := (hy hTy).1
  refine ⟨hf, fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact (hsign y c (W y) hy0 hf.1 (hc.2.1.mem_span hf)).2 hc.2.2
  · have h1 := IsFixedFrame.of_sameSide hc hf
    exact ⟨hTy, h1, (hsign y c (W y) hy0 hf.1 (h1.mem_span hf)).1 hc⟩

end TopComb
