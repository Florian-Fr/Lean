module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Oriented frames

Two families `b`, `b'` of `k` vectors are *on the same side* when `b` is the image of `b'` under a
matrix of positive determinant (`TopComb.SameSide`). For linearly independent families with the same
span this is the relation of defining the same orientation of the span.

* `TopComb.SameSide.refl`, `TopComb.SameSide.symm`, `TopComb.SameSide.trans`;
* `TopComb.sameSide_flipFrame_iff`: a family with the span of `b'` is on the side of `b'`, or it is
  so after a change of sign of its first vector;
* `TopComb.eventually_sameSide_iff`: for frames that converge, being on the same side does not
  change near the limit.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

namespace TopComb

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {k : ℕ}

/-- **Families of vectors on the same side**: `b i = ∑ j, A i j • b' j` for a matrix `A` of positive
determinant. For bases of one vector space: they define the same orientation. -/
def SameSide (b b' : Fin k → E) : Prop :=
  ∃ A : Matrix (Fin k) (Fin k) ℝ, 0 < A.det ∧ ∀ i, b i = ∑ j, A i j • b' j

theorem sum_mul_smul (A B : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → E) (i : Fin k) :
    ∑ j, A i j • ∑ l, B j l • b l = ∑ l, (A * B) i l • b l := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem sum_one_smul (b : Fin k → E) (i : Fin k) :
    ∑ l, (1 : Matrix (Fin k) (Fin k) ℝ) i l • b l = b i := by
  simp [Matrix.one_apply]

@[refl] theorem SameSide.refl (b : Fin k → E) : SameSide b b :=
  ⟨1, by simp, fun i => (sum_one_smul b i).symm⟩

theorem SameSide.trans {b b' b'' : Fin k → E} (h : SameSide b b') (h' : SameSide b' b'') :
    SameSide b b'' := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  refine ⟨A * B, by rw [Matrix.det_mul]; exact mul_pos hA hB, fun i => ?_⟩
  rw [h, ← sum_mul_smul]
  simp only [h']

theorem SameSide.symm {b b' : Fin k → E} (h : SameSide b b') : SameSide b' b := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A⁻¹, by rw [Matrix.det_nonsing_inv]; simpa using hA, fun i => ?_⟩
  simp only [h]
  rw [sum_mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA.ne'), sum_one_smul]

theorem SameSide.map (L : E →ₗ[ℝ] E') {b b' : Fin k → E} (h : SameSide b b') :
    SameSide (fun i => L (b i)) fun i => L (b' i) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, fun i => ?_⟩
  change L (b i) = ∑ j, A i j • L (b' j)
  rw [h, map_sum]
  simp only [map_smul]

theorem sameSide_map_iff {L : E →ₗ[ℝ] E'} (hL : Function.Injective L) {b b' : Fin k → E} :
    SameSide (fun i => L (b i)) (fun i => L (b' i)) ↔ SameSide b b' := by
  refine ⟨fun ⟨A, hA, h⟩ => ⟨A, hA, fun i => hL ?_⟩, SameSide.map L⟩
  refine (h i).trans ?_
  rw [map_sum]
  simp only [map_smul]

/-- The matrix that expresses a family in the span of `b'` through `b'`. -/
theorem exists_matrix_of_mem_span {b b' : Fin k → E} (h : ∀ i, b i ∈ Submodule.span ℝ (range b')) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, ∀ i, b i = ∑ j, A i j • b' j := by
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h i)
  exact ⟨A, fun i => (hA i).symm⟩

/-- The matrix that expresses a linearly independent family is invertible. -/
theorem det_ne_zero_of_linearIndependent {b b' : Fin k → E} (hb : LinearIndependent ℝ b)
    {A : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i, b i = ∑ j, A i j • b' j) : A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv (funext fun i => ?_)
  refine Fintype.linearIndependent_iff.1 hb v ?_ i
  calc ∑ i, v i • b i = ∑ i, ∑ j, (v i * A i j) • b' j := by
        simp only [h, Finset.smul_sum, smul_smul]
    _ = ∑ j, (Matrix.vecMul v A) j • b' j := by
        rw [Finset.sum_comm]
        simp only [Matrix.vecMul, dotProduct, Finset.sum_smul]
    _ = 0 := by simp [hv0]

/-- The matrix of a family in a linearly independent one is unique. -/
theorem matrix_unique {b' : Fin k → E} (hb' : LinearIndependent ℝ b')
    {A B : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i, ∑ j, A i j • b' j = ∑ j, B i j • b' j) : A = B := by
  ext i j
  have := Fintype.linearIndependent_iff.1 hb' (fun j => A i j - B i j) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) j
  linarith

/-- Two frames of the same space with matrix `A` are on the same side when `0 < det A`. -/
theorem sameSide_iff_det_pos {b b' : Fin k → E} (hb' : LinearIndependent ℝ b')
    {A : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i, b i = ∑ j, A i j • b' j) :
    SameSide b b' ↔ 0 < A.det := by
  refine ⟨fun ⟨B, hB, h'⟩ => ?_, fun hA => ⟨A, hA, h⟩⟩
  rwa [matrix_unique hb' (A := A) (B := B) fun i => (h i).symm.trans (h' i)]

theorem SameSide.linearIndependent {b b' : Fin k → E} (h : SameSide b b')
    (hb' : LinearIndependent ℝ b') : LinearIndependent ℝ b := by
  obtain ⟨B, hB, h'⟩ := h.symm
  rw [Fintype.linearIndependent_iff]
  intro v hv
  obtain ⟨A, hA, h⟩ := h
  have h0 : Matrix.vecMul v A = 0 := funext fun j => by
    refine Fintype.linearIndependent_iff.1 hb' (Matrix.vecMul v A) ?_ j
    rw [← hv]
    simp only [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul]
  by_contra hne
  exact hA.ne' (Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, fun h => hne fun i => congrFun h i, h0⟩)

theorem SameSide.span_eq {b b' : Fin k → E} (h : SameSide b b') :
    Submodule.span ℝ (range b) = Submodule.span ℝ (range b') := by
  have key : ∀ {c c' : Fin k → E}, SameSide c c' →
      Submodule.span ℝ (range c) ≤ Submodule.span ℝ (range c') := by
    rintro c c' ⟨A, -, h⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (key h).antisymm (key h.symm)

/-- The family with the opposite first vector. -/
def flipFrame [NeZero k] (b : Fin k → E) : Fin k → E := fun i => if i = 0 then -b i else b i

omit [Module ℝ E] in
theorem flipFrame_flipFrame [NeZero k] (b : Fin k → E) : flipFrame (flipFrame b) = b := by
  funext i
  by_cases h : i = 0 <;> simp [flipFrame, h]

theorem flipFrame_map [NeZero k] (L : E →ₗ[ℝ] E') (b : Fin k → E) :
    flipFrame (fun i => L (b i)) = fun i => L (flipFrame b i) := by
  funext i
  by_cases h : i = 0 <;> simp [flipFrame, h]

/-- The diagonal matrix of the change of sign of the first vector. -/
def flipMatrix (k : ℕ) [NeZero k] : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i => if i = 0 then -1 else 1

theorem det_flipMatrix [NeZero k] : (flipMatrix k).det = -1 := by
  rw [flipMatrix, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin k) fun _ =>
    (-1 : ℝ)]
  simp

theorem flipFrame_eq_sum [NeZero k] (b : Fin k → E) (i : Fin k) :
    flipFrame b i = ∑ j, flipMatrix k i j • b j := by
  simp only [flipFrame, flipMatrix, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : i = 0 <;> simp [h]

/-- **The two sides.** For linearly independent families with the same span, exactly one of `b` and
`flipFrame b` is on the side of `b'`. -/
theorem sameSide_flipFrame_iff [NeZero k] {b b' : Fin k → E} (hb : LinearIndependent ℝ b)
    (hb' : LinearIndependent ℝ b') (h : ∀ i, b i ∈ Submodule.span ℝ (range b')) :
    SameSide (flipFrame b) b' ↔ ¬SameSide b b' := by
  obtain ⟨A, hA⟩ := exists_matrix_of_mem_span h
  have h0 := det_ne_zero_of_linearIndependent hb hA
  have h' : ∀ i, flipFrame b i = ∑ j, (flipMatrix k * A) i j • b' j := fun i => by
    rw [flipFrame_eq_sum, ← sum_mul_smul]
    simp only [hA]
  rw [sameSide_iff_det_pos hb' hA, sameSide_iff_det_pos hb' h', Matrix.det_mul, det_flipMatrix]
  constructor
  · intro h1 h2
    linarith
  · intro h1
    have := lt_of_le_of_ne (not_lt.1 h1) h0
    linarith

theorem linearIndependent_flipFrame [NeZero k] {b : Fin k → E} (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (flipFrame b) := by
  have h : flipFrame b = fun i => (if i = 0 then (-1 : ℝˣ) else 1) • b i := by
    funext i
    by_cases h : i = 0 <;> simp [flipFrame, h]
  rw [h]
  exact hb.units_smul _

theorem span_flipFrame [NeZero k] (b : Fin k → E) :
    Submodule.span ℝ (range (flipFrame b)) = Submodule.span ℝ (range b) := by
  have key : ∀ c : Fin k → E,
      Submodule.span ℝ (range (flipFrame c)) ≤ Submodule.span ℝ (range c) := fun c => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : i = 0
    · simp only [flipFrame, h, ite_true]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
    · simp only [flipFrame, h, ite_false]
      exact Submodule.subset_span ⟨i, rfl⟩
  refine (key b).antisymm ?_
  conv_lhs => rw [← flipFrame_flipFrame b]
  exact key _

end TopComb

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- **Being on the same side is locally constant.** Let `V`, `V'` be families of vectors that
depend on `y` and converge to the linearly independent families `b`, `b'` with the same span. If the
span of `V y` lies in the span of `V' y` for all `y` near the limit, then `V y` and `V' y` are on
the same side near the limit exactly when `b` and `b'` are. -/
theorem eventually_sameSide_iff {ι : Type*} {l : Filter ι} {V V' : ι → Fin k → E}
    {b b' : Fin k → E} (hb : LinearIndependent ℝ b) (hb' : LinearIndependent ℝ b')
    (hs : ∀ i, b i ∈ Submodule.span ℝ (range b')) (hV : ∀ i, Tendsto (fun y => V y i) l (𝓝 (b i)))
    (hV' : ∀ i, Tendsto (fun y => V' y i) l (𝓝 (b' i)))
    (hVV' : ∀ᶠ y in l, ∀ i, V y i ∈ Submodule.span ℝ (range (V' y))) :
    ∀ᶠ y in l, (SameSide (V y) (V' y) ↔ SameSide b b') := by
  -- Functionals dual to `b'`.
  obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℝ] (Fin k → ℝ), ∀ i, φ (b' i) = Pi.single i 1 := by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin k)).toLinearMap ∘ₗ hb'.repr)
    refine ⟨φ, fun i => ?_⟩
    have := LinearMap.congr_fun hφ ⟨b' i, Submodule.subset_span ⟨i, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
    refine this.trans ?_
    rw [hb'.repr_eq_single i _ rfl]
    simp
  have hc : Continuous φ := φ.continuous_of_finiteDimensional
  obtain ⟨A, hA⟩ := exists_matrix_of_mem_span hs
  have hA0 := det_ne_zero_of_linearIndependent hb hA
  let M : (Fin k → E) → Matrix (Fin k) (Fin k) ℝ := fun c => Matrix.of fun i j => φ (c i) j
  have hmul : ∀ {c c' : Fin k → E} {B : Matrix (Fin k) (Fin k) ℝ},
      (∀ i, c i = ∑ j, B i j • c' j) → M c = B * M c' := fun {c c' B} h => by
    ext i j
    simp [M, h, Matrix.mul_apply, Finset.sum_apply]
  have hM' : M b' = 1 := by
    ext i j
    simp [M, hφ, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hM : M b = A := by rw [hmul hA, hM', mul_one]
  have hlim : ∀ {W : ι → Fin k → E} {c : Fin k → E}, (∀ i, Tendsto (fun y => W y i) l (𝓝 (c i))) →
      Tendsto (fun y => (M (W y)).det) l (𝓝 (M c).det) := fun {W c} h => by
    refine (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp ?_
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    exact ((continuous_apply j).comp hc).continuousAt.tendsto.comp (h i)
  have h1 := hlim hV
  have h2 := hlim hV'
  rw [hM] at h1
  rw [hM', Matrix.det_one] at h2
  have h2' := h2.eventually (lt_mem_nhds one_pos)
  have h1' : ∀ᶠ y in l, (0 < (M (V y)).det ↔ 0 < A.det) := by
    rcases lt_or_gt_of_ne hA0 with h | h
    · filter_upwards [h1.eventually (gt_mem_nhds h)] with y hy
      exact iff_of_false hy.not_gt h.not_gt
    · filter_upwards [h1.eventually (lt_mem_nhds h)] with y hy
      exact iff_of_true hy h
  filter_upwards [h1', h2', hVV'] with y hy1 hy2 hy3
  obtain ⟨B, hB⟩ := exists_matrix_of_mem_span hy3
  rw [sameSide_iff_det_pos hb' hA, ← hy1, hmul hB, Matrix.det_mul, mul_pos_iff_of_pos_right hy2]
  refine ⟨fun ⟨C, hC, h⟩ => ?_, fun h => ⟨B, h, hB⟩⟩
  have hBC : B * M (V' y) = C * M (V' y) := (hmul hB).symm.trans (hmul h)
  have := congrArg Matrix.det hBC
  rw [Matrix.det_mul, Matrix.det_mul] at this
  rwa [mul_right_cancel₀ hy2.ne' this]

end TopComb
