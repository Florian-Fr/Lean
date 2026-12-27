module

public import TopComb.MassPartition.FourHyperplanes.TensorZeros
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two symmetric tensors on `ℝ⁴` without a common zero on orthonormal frames

For all sufficiently small `τ > 0`, the symmetric trilinear form `A` of `x₀ xᵀMx + 6τ x₁x₂x₃` and
the symmetric four-linear form `B` of `(xᵀNx)²` have the following property: no orthonormal frame
`q₀, q₁, q₂, q₃` satisfies `A(q₁,q₂,q₃) = A(q₀,q₂,q₃) = A(q₀,q₁,q₃) = A(q₀,q₁,q₂) = 0` and
`B(q₀,q₁,q₂,q₃) = 0`.

By compactness of the set of orthonormal frames it suffices to consider a neighborhood of `τ = 0`
and of one frame. If the frame is not a common zero for `τ = 0`, this is continuity. Otherwise it
is a signed permutation of the standard basis, and by symmetry it may be taken to be the standard
basis `e`. Frames near `e` are written as `e + t • b` with `t > 0` and `b` on the unit sphere, and
compactness of the sphere also allows fixing `b`. The orthonormality relations and four of the
equations, divided by `t`, give linear relations for `b` in the limit. For
`y = b₂₀` and `z = b₃₀` these relations give all entries of `b`, and three times the remaining
equation has the form `3τ (1 + o(1)) + t² (y² + z² + (y + z)² + o(1)) = 0`, which is not possible
for `τ, t > 0` close to zero.

## Main results

* `exists_forall_not_isCommonZero`: there are no common zeros for all sufficiently small `τ > 0`.
* `exists_symmetric_tensors_no_common_zero`: the statement for symmetric multilinear maps.

From the formalization of arXiv:2608.23312.
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition.FourHyperplanes

open Function Filter Topology

/-- The standard basis of `ℝ⁴` as a frame. -/
def stdFrame : Fin 4 → E 4 := fun i => EuclideanSpace.single i 1

theorem stdFrame_apply (i j : Fin 4) : stdFrame i j = if j = i then 1 else 0 := by
  simp [stdFrame]

/-! ### Expansion along a line through the standard basis -/

/-- The orthonormality relation of two vectors of `stdFrame + t • b`, divided by `t`. -/
def orthDefect (t : ℝ) (b : Fin 4 → E 4) (i j : Fin 4) : ℝ :=
  b i j + b j i + t * inner ℝ (b i) (b j)

theorem inner_stdFrame_add (t : ℝ) (b : Fin 4 → E 4) (i j : Fin 4) :
    inner ℝ ((stdFrame + t • b) i) ((stdFrame + t • b) j) =
      (if i = j then 1 else 0) + t * orthDefect t b i j := by
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, orthDefect, stdFrame, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply, PiLp.smul_apply,
    smul_eq_mul, eq_comm (a := j)]
  ring

/-- The difference quotient of the cubic form at the standard basis, for the vectors with
indices `i, j, k`. -/
def cubicSlope (τ t : ℝ) (b : Fin 4 → E 4) (i j k : Fin 4) : ℝ :=
  cubicForm τ (b i) ((stdFrame + t • b) j) ((stdFrame + t • b) k) +
    cubicForm τ (stdFrame i) (b j) ((stdFrame + t • b) k) +
    cubicForm τ (stdFrame i) (stdFrame j) (b k)

theorem cubicForm_stdFrame_add (τ t : ℝ) (b : Fin 4 → E 4) (i j k : Fin 4) :
    cubicForm τ ((stdFrame + t • b) i) ((stdFrame + t • b) j) ((stdFrame + t • b) k) =
      cubicForm τ (stdFrame i) (stdFrame j) (stdFrame k) + t * cubicSlope τ t b i j k := by
  simp only [cubicSlope, Pi.add_apply, Pi.smul_apply, cubicForm_add_left, cubicForm_add_mid,
    cubicForm_add_right, cubicForm_smul_left, cubicForm_smul_mid, cubicForm_smul_right]
  ring

/-- The difference quotient of the quartic form at the standard basis. -/
def quarticSlope (t : ℝ) (b : Fin 4 → E 4) : ℝ :=
  quarticForm (b 0) ((stdFrame + t • b) 1) ((stdFrame + t • b) 2) ((stdFrame + t • b) 3) +
    quarticForm (stdFrame 0) (b 1) ((stdFrame + t • b) 2) ((stdFrame + t • b) 3) +
    quarticForm (stdFrame 0) (stdFrame 1) (b 2) ((stdFrame + t • b) 3) +
    quarticForm (stdFrame 0) (stdFrame 1) (stdFrame 2) (b 3)

theorem quarticForm_stdFrame_add (t : ℝ) (b : Fin 4 → E 4) :
    quarticForm ((stdFrame + t • b) 0) ((stdFrame + t • b) 1) ((stdFrame + t • b) 2)
      ((stdFrame + t • b) 3) = t * quarticSlope t b := by
  have h0 : quarticForm (stdFrame 0) (stdFrame 1) (stdFrame 2) (stdFrame 3) = 0 :=
    isCommonZero_zero_single.2.2.2.2
  simp only [quarticSlope, Pi.add_apply, Pi.smul_apply, quarticForm_add_first,
    quarticForm_add_second, quarticForm_add_third, quarticForm_add_fourth, quarticForm_smul_first,
    quarticForm_smul_second, quarticForm_smul_third, quarticForm_smul_fourth, h0]
  ring

/-- The second-order quotient of the cubic form for `τ = 0` at the basis vectors `e₁, e₂, e₃`. -/
def cubicCurvature (t : ℝ) (b : Fin 4 → E 4) : ℝ :=
  b 1 0 * (mForm (b 2) ((stdFrame + t • b) 3) + mForm (stdFrame 2) (b 3)) +
    b 2 0 * (mForm (b 1) ((stdFrame + t • b) 3) + mForm (stdFrame 1) (b 3)) +
    b 3 0 * (mForm (b 1) ((stdFrame + t • b) 2) + mForm (stdFrame 1) (b 2))

theorem cubicForm_stdFrame_add_one_two_three (τ t : ℝ) (b : Fin 4 → E 4) :
    3 * cubicForm τ ((stdFrame + t • b) 1) ((stdFrame + t • b) 2) ((stdFrame + t • b) 3) =
      3 * τ * permForm ((stdFrame + t • b) 1) ((stdFrame + t • b) 2) ((stdFrame + t • b) 3) +
        t ^ 2 * cubicCurvature t b := by
  simp [cubicCurvature, cubicForm, mForm, permForm, stdFrame_apply]
  ring

section Limit

variable {b : Fin 4 → E 4}

/-- The linear relations for `b` that remain in the limit `t → 0`, `τ → 0` give a positive
second-order term, unless `b = 0`. -/
theorem cubicCurvature_pos (hb : b ≠ 0) (ho : ∀ i j, orthDefect 0 b i j = 0)
    (h1 : cubicSlope 0 0 b 0 2 3 = 0) (h2 : cubicSlope 0 0 b 0 1 3 = 0)
    (h3 : cubicSlope 0 0 b 0 1 2 = 0) (h4 : quarticSlope 0 b = 0) :
    0 < cubicCurvature 0 b := by
  simp only [orthDefect, zero_mul, add_zero] at ho
  simp [cubicSlope, cubicForm, mForm, stdFrame_apply] at h1 h2 h3
  simp [quarticSlope, quarticForm, nForm, mForm, stdFrame_apply] at h4
  have d : ∀ i, b i i = 0 := fun i => by linarith [ho i i]
  have o01 := ho 0 1
  have o02 := ho 0 2
  have o03 := ho 0 3
  have o12 := ho 1 2
  have o13 := ho 1 3
  have o23 := ho 2 3
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have e23 : b 2 3 = -(b 2 0 + b 3 0) := by linarith
  have e13 : b 1 3 = -(2 / 3) * (b 1 0 + b 3 0) := by linarith
  have e12 : b 1 2 = -2 * (b 1 0 + b 2 0) := by linarith
  have e10 : b 1 0 = -(b 2 0 + b 3 0) := by linarith
  have hc : cubicCurvature 0 b = b 2 0 ^ 2 + b 3 0 ^ 2 + (b 2 0 + b 3 0) ^ 2 := by
    simp [cubicCurvature, mForm, stdFrame_apply]
    rw [show b 3 2 = -b 2 3 by linarith, show b 3 1 = -b 1 3 by linarith,
      show b 2 1 = -b 1 2 by linarith, e23, e13, e12, e10]
    ring
  rw [hc]
  by_contra hle
  have hy := sq_nonneg (b 2 0)
  have hz := sq_nonneg (b 3 0)
  have hyz := sq_nonneg (b 2 0 + b 3 0)
  have y0 : b 2 0 = 0 := sq_eq_zero_iff.1 (by linarith)
  have z0 : b 3 0 = 0 := sq_eq_zero_iff.1 (by linarith)
  apply hb
  ext i j
  have d0 := d 0
  rw [y0, z0] at e10 e23
  rw [e10] at e12 e13
  rw [y0] at e12
  rw [z0] at e13
  norm_num at e10 e12 e13 e23
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end Limit

/-! ### Frames near the standard basis -/

/-- Locally uniform statement in the direction `b`: for small `τ, t > 0` the frame
`stdFrame + t • b` is not an orthonormal common zero. -/
theorem eventually_not_isCommonZero_add_smul {b₀ : Fin 4 → E 4} (hb : b₀ ≠ 0) :
    ∀ᶠ p : (ℝ × ℝ) × (Fin 4 → E 4) in 𝓝 ((0, 0), b₀), 0 < p.1.1 → 0 < p.1.2 →
      Orthonormal ℝ (stdFrame + p.1.2 • p.2) → ¬IsCommonZero p.1.1 (stdFrame + p.1.2 • p.2) := by
  by_contra hcon
  have key : ∀ g : (ℝ × ℝ) × (Fin 4 → E 4) → ℝ, Continuous g →
      (∀ p, 0 < p.1.1 → 0 < p.1.2 → Orthonormal ℝ (stdFrame + p.1.2 • p.2) →
        IsCommonZero p.1.1 (stdFrame + p.1.2 • p.2) → g p = 0) → g ((0, 0), b₀) = 0 := by
    intro g hg h
    by_contra hne
    exact hcon ((hg.continuousAt.eventually_ne hne).mono fun p hp h1 h2 h3 h4 =>
      hp (h p h1 h2 h3 h4))
  have ho : ∀ i j, orthDefect 0 b₀ i j = 0 := by
    intro i j
    refine key (fun p => orthDefect p.1.2 p.2 i j) (by unfold orthDefect; fun_prop) ?_
    intro p _ ht horth _
    have h := inner_stdFrame_add p.1.2 p.2 i j
    rw [orthonormal_iff_ite.1 horth i j] at h
    exact (mul_eq_zero.1 (by linarith)).resolve_left ht.ne'
  have hc : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → i = 0 →
      cubicSlope 0 0 b₀ i j k = 0 := by
    intro i j k hij hik hjk hi
    refine key (fun p => cubicSlope p.1.1 p.1.2 p.2 i j k)
      (by unfold cubicSlope; fun_prop) ?_
    intro p _ ht _ hz
    have h := cubicForm_stdFrame_add p.1.1 p.1.2 p.2 i j k
    rw [hz.cubicForm_eq_zero hij hik hjk] at h
    have h0 : cubicForm p.1.1 (stdFrame i) (stdFrame j) (stdFrame k) = 0 := by
      subst hi
      have hm : mForm (stdFrame j) (stdFrame k) = 0 := by
        fin_cases j <;> fin_cases k <;> simp [mForm, stdFrame_apply] at hij hik hjk ⊢
      simp [cubicForm, permForm, stdFrame_apply, hm, hij, hik]
    rw [h0, zero_add] at h
    exact (mul_eq_zero.1 h.symm).resolve_left ht.ne'
  have hq : quarticSlope 0 b₀ = 0 := by
    refine key (fun p => quarticSlope p.1.2 p.2) (by unfold quarticSlope; fun_prop) ?_
    intro p _ ht _ hz
    have h := quarticForm_stdFrame_add p.1.2 p.2
    rw [hz.2.2.2.2] at h
    exact (mul_eq_zero.1 h.symm).resolve_left ht.ne'
  have hpos := cubicCurvature_pos hb ho (hc 0 2 3 (by decide) (by decide) (by decide) rfl)
    (hc 0 1 3 (by decide) (by decide) (by decide) rfl)
    (hc 0 1 2 (by decide) (by decide) (by decide) rfl) hq
  have c1 : Continuous fun p : (ℝ × ℝ) × (Fin 4 → E 4) => cubicCurvature p.1.2 p.2 := by
    unfold cubicCurvature; fun_prop
  have c2 : Continuous fun p : (ℝ × ℝ) × (Fin 4 → E 4) =>
      permForm ((stdFrame + p.1.2 • p.2) 1) ((stdFrame + p.1.2 • p.2) 2)
        ((stdFrame + p.1.2 • p.2) 3) := by
    fun_prop
  have e1 := (c1.tendsto ((0, 0), b₀)).eventually_const_lt hpos
  have e2 := (c2.tendsto ((0, 0), b₀)).eventually_const_lt (u := 0)
    (by simp [permForm, stdFrame_apply])
  apply hcon
  filter_upwards [e1, e2] with p h1 h2 hτ ht _ hz
  have h := cubicForm_stdFrame_add_one_two_three p.1.1 p.1.2 p.2
  rw [hz.1] at h
  have := mul_pos hτ h2
  have := mul_pos (pow_pos ht 2) h1
  linarith

/-- For small `τ > 0` no orthonormal frame near the standard basis is a common zero. -/
theorem eventually_not_isCommonZero_stdFrame :
    ∀ᶠ p : ℝ × (Fin 4 → E 4) in 𝓝 (0, stdFrame), 0 < p.1 → Orthonormal ℝ p.2 →
      ¬IsCommonZero p.1 p.2 := by
  have h := (isCompact_sphere (0 : Fin 4 → E 4) 1).eventually_forall_of_forall_eventually
    (x₀ := ((0, 0) : ℝ × ℝ)) (P := fun r b => 0 < r.1 → 0 < r.2 →
      Orthonormal ℝ (stdFrame + r.2 • b) → ¬IsCommonZero r.1 (stdFrame + r.2 • b))
    fun b hb => eventually_not_isCommonZero_add_smul (by rintro rfl; simp at hb)
  have ht : Tendsto (fun p : ℝ × (Fin 4 → E 4) => (p.1, ‖p.2 - stdFrame‖)) (𝓝 (0, stdFrame))
      (𝓝 (0, 0)) := by
    have : Continuous fun p : ℝ × (Fin 4 → E 4) => (p.1, ‖p.2 - stdFrame‖) := by fun_prop
    simpa using this.tendsto (0, stdFrame)
  filter_upwards [ht.eventually h] with p hp hτ horth hz
  by_cases heq : p.2 = stdFrame
  · have h1 := hz.1
    rw [heq] at h1
    simp [cubicForm, mForm, permForm, stdFrame_apply] at h1
    exact hτ.ne' h1
  have hn : 0 < ‖p.2 - stdFrame‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
  have hb : stdFrame + ‖p.2 - stdFrame‖ • (‖p.2 - stdFrame‖⁻¹ • (p.2 - stdFrame)) = p.2 := by
    rw [smul_inv_smul₀ hn.ne', add_sub_cancel]
  have := hp (‖p.2 - stdFrame‖⁻¹ • (p.2 - stdFrame))
    (by simp [norm_smul, hn.ne']) hτ hn
  rw [hb] at this
  exact this horth hz

/-! ### All orthonormal frames -/

/-- The set of orthonormal frames is compact. -/
theorem isCompact_orthonormal_frames : IsCompact {q : Fin 4 → E 4 | Orthonormal ℝ q} := by
  refine (isCompact_closedBall (0 : Fin 4 → E 4) 1).of_isClosed_subset ?_ ?_
  · simp only [orthonormal_iff_ite, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) continuous_const
  · intro q hq
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hq.1 i).le

/-- Orthonormality is invariant under permutations and changes of signs. -/
theorem orthonormal_smul_perm {q : Fin 4 → E 4} (hq : Orthonormal ℝ q) {s : Fin 4 → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (σ : Equiv.Perm (Fin 4)) :
    Orthonormal ℝ fun i => s i • q (σ i) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rcases hs i with h | h <;> simp [h, hq.1]
  · have : inner ℝ (q (σ i)) (q (σ j)) = 0 := hq.2 (σ.injective.ne hij)
    simp [real_inner_smul_left, real_inner_smul_right, this]

/-- For small `τ > 0` no orthonormal frame near a given orthonormal frame is a common zero. -/
theorem eventually_not_isCommonZero {q₀ : Fin 4 → E 4} (hq₀ : Orthonormal ℝ q₀) :
    ∀ᶠ p : ℝ × (Fin 4 → E 4) in 𝓝 (0, q₀), 0 < p.1 → Orthonormal ℝ p.2 →
      ¬IsCommonZero p.1 p.2 := by
  by_cases hz : IsCommonZero 0 q₀
  · obtain ⟨σ, s, hs, h⟩ := (isCommonZero_zero_iff hq₀).1 hz
    have hcont : Continuous fun p : ℝ × (Fin 4 → E 4) =>
        (p.1, fun i => s (σ.symm i) • p.2 (σ.symm i)) := by fun_prop
    have hval : (fun i => s (σ.symm i) • q₀ (σ.symm i)) = stdFrame := by
      funext i
      rw [h, smul_smul, Equiv.apply_symm_apply]
      rcases hs (σ.symm i) with h1 | h1 <;> simp [h1, stdFrame]
    have ht := hcont.tendsto (0, q₀)
    rw [hval] at ht
    filter_upwards [ht.eventually eventually_not_isCommonZero_stdFrame] with p hp hτ horth hzp
    exact hp hτ (orthonormal_smul_perm horth (fun i => hs (σ.symm i)) σ.symm)
      (hzp.smul_perm _ σ.symm)
  · have hclosed : IsClosed {p : ℝ × (Fin 4 → E 4) | IsCommonZero p.1 p.2} := by
      simp only [IsCommonZero, Set.ofPred_and]
      refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_))) <;>
        exact isClosed_eq (by fun_prop) continuous_const
    filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with p hp _ _
    exact hp

/-- For all sufficiently small `τ > 0`, the cubic form of `x₀ xᵀMx + 6τ x₁x₂x₃` and the quartic
form of `(xᵀNx)²` have no common zero on orthonormal frames of `ℝ⁴`.
Theorem 3 of arXiv:2608.23312. -/
theorem exists_forall_not_isCommonZero :
    ∃ τ₀ > 0, ∀ τ, 0 < τ → τ < τ₀ → ∀ q : Fin 4 → E 4, Orthonormal ℝ q →
      ¬(cubicForm τ (q 1) (q 2) (q 3) = 0 ∧ cubicForm τ (q 0) (q 2) (q 3) = 0 ∧
        cubicForm τ (q 0) (q 1) (q 3) = 0 ∧ cubicForm τ (q 0) (q 1) (q 2) = 0 ∧
        quarticForm (q 0) (q 1) (q 2) (q 3) = 0) := by
  have h := isCompact_orthonormal_frames.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun τ q => 0 < τ → Orthonormal ℝ q → ¬IsCommonZero τ q)
    fun q hq => eventually_not_isCommonZero hq
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun τ h0 hτ q hq => h ?_ q hq h0 hq⟩
  rwa [Real.dist_eq, sub_zero, abs_of_pos h0]

/-- For some `τ > 0`, the cubic form of `x₀ xᵀMx + 6τ x₁x₂x₃` and the quartic form of `(xᵀNx)²`
have no common zero on orthonormal frames of `ℝ⁴`. -/
theorem exists_not_isCommonZero :
    ∃ τ > 0, ∀ q : Fin 4 → E 4, Orthonormal ℝ q →
      ¬(cubicForm τ (q 1) (q 2) (q 3) = 0 ∧ cubicForm τ (q 0) (q 2) (q 3) = 0 ∧
        cubicForm τ (q 0) (q 1) (q 3) = 0 ∧ cubicForm τ (q 0) (q 1) (q 2) = 0 ∧
        quarticForm (q 0) (q 1) (q 2) (q 3) = 0) := by
  obtain ⟨τ₀, h0, h⟩ := exists_forall_not_isCommonZero
  exact ⟨τ₀ / 2, half_pos h0, h _ (half_pos h0) (half_lt_self h0)⟩

/-- There are a symmetric trilinear form `A` and a symmetric four-linear form `B` on `ℝ⁴` such that
`A(q₁,q₂,q₃)`, `A(q₀,q₂,q₃)`, `A(q₀,q₁,q₃)`, `A(q₀,q₁,q₂)` and `B(q₀,q₁,q₂,q₃)` are not all zero,
for every orthonormal frame `q₀, q₁, q₂, q₃`. Theorem 2 of arXiv:2608.23312. -/
theorem exists_symmetric_tensors_no_common_zero :
    ∃ (A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E 4) ℝ)
      (B : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E 4) ℝ),
      (∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → E 4), A (fun i => v (σ i)) = A v) ∧
      (∀ (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E 4), B (fun i => v (σ i)) = B v) ∧
      ∀ q : Fin 4 → E 4, Orthonormal ℝ q →
        ¬(A ![q 1, q 2, q 3] = 0 ∧ A ![q 0, q 2, q 3] = 0 ∧ A ![q 0, q 1, q 3] = 0 ∧
          A ![q 0, q 1, q 2] = 0 ∧ B ![q 0, q 1, q 2, q 3] = 0) := by
  obtain ⟨τ, -, h⟩ := exists_not_isCommonZero
  exact ⟨cubicTensor τ, quarticTensor, cubicTensor_comp_perm τ, quarticTensor_comp_perm, h⟩

end TopComb.MassPartition.FourHyperplanes
