module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Points of a ball outside of planks given by an orthonormal family

Let `x_1, …, x_n` be an orthonormal family in a finite-dimensional real inner product space and let
`ℓ_1, …, ℓ_n` be linear functionals with `ℓ_i(x_i) = 1`. Then for all real numbers `c_1, …, c_n`
there is a point `z` with `‖z‖ ≤ √n` and `|ℓ_i(z) - c_i| ≥ 1` for all `i`
(`exists_norm_le_sqrt_card_forall_one_le`). This is the core of the proof of K. Ball's plank theorem
by A. Akopyan and A. Polyanskii.

The version with weights is `exists_norm_sq_le_forall_le_abs_sub`: for positive numbers `s_i` there
is a point `z` with `‖z‖² ≤ ∑ s_i²` and `|ℓ_i(z) - c_i| ≥ s_i` for all `i`.

The proof has two steps.

* Among all orthonormal families `y` and numbers `p_i` with `p_i ℓ_i(y_i) = s_i` choose one for
  which `∑ p_i²` is minimal. Rotations in the plane of `y_i` and `y_j` do not decrease the sum, and
  this gives the identity `s_j p_i³ ℓ_i(y_j) = s_i p_j³ ℓ_j(y_i)`
  (`exists_orthonormal_forall_mul_eq`).
* The point is `z = ∑ ε_i p_i y_i` with signs `ε_i` that maximise a quadratic function
  (`exists_signs`).

## References

* A. Akopyan, A. Polyanskii, *A short proof of Ball's plank theorem*, arXiv:2609.36163.
* K. Ball, *The plank problem for symmetric bodies*, Invent. Math. 104 (1991), 535–543.
-/

@[expose] public section

namespace TopComb.SymmetricPlanks

open Finset Filter Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The choice of signs**: for a symmetric matrix `W` and numbers `g j` there are signs `ε j` with
`W j j ≤ ε j (∑ k, ε k W j k - g j)` for all `j`. -/
theorem exists_signs (W : ι → ι → ℝ) (hW : ∀ i j, W i j = W j i) (g : ι → ℝ) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, W j j ≤ ε j * (∑ k, ε k * W j k - g j) := by
  classical
  let Q : (ι → ℝ) → ℝ := fun ε ↦ ∑ i, ∑ k, ε i * ε k * W i k - 2 * ∑ i, ε i * g i
  obtain ⟨ε, hε, hmax⟩ := exists_max_image (Fintype.piFinset fun _ : ι ↦ ({1, -1} : Finset ℝ)) Q
    ⟨fun _ ↦ 1, by simp⟩
  have hε' : ∀ i, ε i = 1 ∨ ε i = -1 := by simpa using hε
  refine ⟨ε, hε', fun j ↦ ?_⟩
  have hsq : ε j * ε j = 1 := by rcases hε' j with h | h <;> rw [h] <;> norm_num
  let e : ι → ℝ := fun i ↦ if i = j then 1 else 0
  have hflip := hmax (fun i ↦ ε i - 2 * ε j * e i) (by
    simp only [Fintype.mem_piFinset, mem_insert, mem_singleton, e]
    intro i
    by_cases hij : i = j
    · subst hij
      rcases hε' i with h | h <;> rw [h] <;> norm_num
    · simpa [hij] using hε' i)
  have h₁ : ∑ i, ∑ k, (ε i - 2 * ε j * e i) * (ε k - 2 * ε j * e k) * W i k =
      ∑ i, ∑ k, ε i * ε k * W i k - 4 * ε j * ∑ k, ε k * W j k + 4 * W j j := by
    have h : ∀ i k, (ε i - 2 * ε j * e i) * (ε k - 2 * ε j * e k) * W i k =
        ε i * ε k * W i k - 2 * ε j * (e i * (ε k * W i k)) - 2 * ε j * (e k * (ε i * W k i))
          + 4 * (ε j * ε j) * (e i * (e k * W i k)) := by
      intro i k
      rw [hW k i]
      ring
    simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have h₂ : ∑ i, ∑ k, e k * (ε i * W k i) = ∑ k, ε k * W j k := by
      simp [e]
    rw [h₂]
    simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hsq, mul_one]
    ring
  have h₂ : ∑ i, (ε i - 2 * ε j * e i) * g i = ∑ i, ε i * g i - 2 * ε j * g j := by
    simp_rw [sub_mul, sum_sub_distrib]
    simp [e, mul_assoc]
  simp only [Q, h₁, h₂] at hflip
  linarith

omit [Fintype ι] in
/-- A rotation in the plane of two members of an orthonormal family gives an orthonormal family. -/
theorem orthonormal_rotate [DecidableEq ι] {y : ι → E} (hy : Orthonormal ℝ y) {i j : ι}
    (hij : i ≠ j) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    Orthonormal ℝ (Function.update (Function.update y i (a • y i + b • y j)) j
      (-b • y i + a • y j)) := by
  rw [orthonormal_iff_ite] at hy ⊢
  have h : ∀ k l, inner ℝ (y k) (y l) = if k = l then (1 : ℝ) else 0 := hy
  have hii := h i i
  have hjj := h j j
  have hij' := h i j
  have hji' := h j i
  rw [ite_eq_left rfl] at hii hjj
  rw [ite_eq_right hij] at hij'
  rw [ite_eq_right hij.symm] at hji'
  intro k l
  by_cases hkj : k = j
  · subst hkj
    by_cases hlk : l = k
    · subst hlk
      simp only [Function.update_self, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hii, hjj, hij', hji', ite_true]
      linarith
    by_cases hli : l = i
    · subst hli
      simp only [Function.update_self, Function.update_of_ne hlk, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hii, hjj, hij', hji',
        ite_eq_right (Ne.symm hlk)]
      ring
    · simp only [Function.update_self, Function.update_of_ne hlk, Function.update_of_ne hli,
        inner_add_left, real_inner_smul_left, h i l, h k l, ite_eq_right (Ne.symm hlk),
        ite_eq_right (Ne.symm hli)]
      ring
  by_cases hki : k = i
  · subst hki
    by_cases hlj : l = j
    · subst hlj
      simp only [Function.update_self, Function.update_of_ne hkj, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hii, hjj, hij', hji', ite_eq_right hkj]
      ring
    by_cases hlk : l = k
    · subst hlk
      simp only [Function.update_self, Function.update_of_ne hkj, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hii, hjj, hij', hji', ite_true]
      linarith
    · simp only [Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hlj,
        Function.update_of_ne hlk, inner_add_left, real_inner_smul_left, h k l, h j l,
        ite_eq_right (Ne.symm hlk), ite_eq_right (Ne.symm hlj)]
      ring
  · by_cases hlj : l = j
    · subst hlj
      simp only [Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hki,
        inner_add_right, real_inner_smul_right, h k i, h k l, ite_eq_right hki, ite_eq_right hkj]
      ring
    by_cases hli : l = i
    · subst hli
      simp only [Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hki,
        Function.update_of_ne hlj, inner_add_right, real_inner_smul_right, h k l, h k j,
        ite_eq_right hki, ite_eq_right hkj]
      ring
    · simp only [Function.update_of_ne hkj, Function.update_of_ne hki, Function.update_of_ne hlj,
        Function.update_of_ne hli, h k l]

/-- **The extremal orthonormal family**: for linear functionals `l i` that take the value `1` on the
members `x i` of an orthonormal family, there are an orthonormal family `y` and numbers `p i` with
`p i * l i (y i) = s i`, with `∑ p i ^ 2 ≤ ∑ s i ^ 2`, and with
`s j * p i ^ 3 * l i (y j) = s i * p j ^ 3 * l j (y i)`. -/
theorem exists_orthonormal_forall_mul_eq [FiniteDimensional ℝ E] (l : ι → E →ₗ[ℝ] ℝ) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (x : ι → E) (hx : Orthonormal ℝ x) (hl : ∀ i, l i (x i) = 1) :
    ∃ (y : ι → E) (p : ι → ℝ), Orthonormal ℝ y ∧ (∀ i, p i * l i (y i) = s i) ∧
      ∑ i, p i ^ 2 ≤ ∑ i, s i ^ 2 ∧
      ∀ i j, s j * p i ^ 3 * l i (y j) = s i * p j ^ 3 * l j (y i) := by
  classical
  have := FiniteDimensional.proper ℝ E
  have hlc : ∀ i, Continuous (l i) := fun i ↦ (l i).continuous_of_finiteDimensional
  set R := ∑ i, s i ^ 2
  let S : Set ((ι → E) × (ι → ℝ)) := {q | Orthonormal ℝ q.1 ∧ (∀ i, q.2 i * l i (q.1 i) = s i) ∧
    ∑ i, q.2 i ^ 2 ≤ R}
  have hR : 0 ≤ R := sum_nonneg fun i _ ↦ sq_nonneg _
  have hclosed : IsClosed S := by
    have h₁ : IsClosed {q : (ι → E) × (ι → ℝ) | Orthonormal ℝ q.1} := by
      simp only [orthonormal_iff_ite, Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (by fun_prop) continuous_const
    have h₂ : IsClosed {q : (ι → E) × (ι → ℝ) | ∀ i, q.2 i * l i (q.1 i) = s i} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
      exact (by fun_prop : Continuous fun q : (ι → E) × (ι → ℝ) ↦ q.2 i).mul
        ((hlc i).comp (by fun_prop))
    have h₃ : IsClosed {q : (ι → E) × (ι → ℝ) | ∑ i, q.2 i ^ 2 ≤ R} :=
      isClosed_le (by fun_prop) continuous_const
    exact h₁.inter (h₂.inter h₃)
  have hcompact : IsCompact S := by
    refine ((isCompact_closedBall (0 : ι → E) 1).prod
      (isCompact_closedBall (0 : ι → ℝ) (R + 1))).of_isClosed_subset hclosed ?_
    rintro ⟨y, p⟩ ⟨hy, -, hp⟩
    refine Set.mk_mem_prod ?_ ?_
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i ↦ (hy.1 i).le
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      have h₁ : p i ^ 2 ≤ R := (single_le_sum (f := fun i ↦ p i ^ 2)
        (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans hp
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
  obtain ⟨⟨y, p⟩, ⟨hy, hp, hpR⟩, hmin⟩ := hcompact.exists_isMinOn (f := fun q ↦ ∑ i, q.2 i ^ 2)
    ⟨(x, s), hx, fun i ↦ by simp [hl i], le_rfl⟩ (by fun_prop)
  refine ⟨y, p, hy, hp, hpR, fun i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · rfl
  -- rotate `y i` and `y j` in their plane
  let α : ℝ → ℝ := fun t ↦ Real.cos t * l i (y i) + Real.sin t * l i (y j)
  let β : ℝ → ℝ := fun t ↦ -Real.sin t * l j (y i) + Real.cos t * l j (y j)
  have hα0 : α 0 = l i (y i) := by simp [α]
  have hβ0 : β 0 = l j (y j) := by simp [β]
  have hai : l i (y i) ≠ 0 := fun h ↦ (hs i).ne' (by rw [← hp i, h, mul_zero])
  have hbj : l j (y j) ≠ 0 := fun h ↦ (hs j).ne' (by rw [← hp j, h, mul_zero])
  have hα : HasDerivAt α (l i (y j)) 0 := by
    have := ((Real.hasDerivAt_cos 0).mul_const (l i (y i))).fun_add
      ((Real.hasDerivAt_sin 0).mul_const (l i (y j)))
    simpa [α] using this
  have hβ : HasDerivAt β (-l j (y i)) 0 := by
    have := ((Real.hasDerivAt_sin 0).fun_neg.mul_const (l j (y i))).fun_add
      ((Real.hasDerivAt_cos 0).mul_const (l j (y j)))
    simpa [β] using this
  let G : ℝ → ℝ := fun t ↦ (s i / α t) ^ 2 + (s j / β t) ^ 2
  have hpi : p i = s i / l i (y i) := by rw [eq_div_iff hai, hp i]
  have hpj : p j = s j / l j (y j) := by rw [eq_div_iff hbj, hp j]
  have hG0 : G 0 = p i ^ 2 + p j ^ 2 := by simp only [G, hα0, hβ0, hpi, hpj]
  have hloc : IsLocalMin G 0 := by
    have h₁ : ∀ᶠ t in 𝓝 0, α t ≠ 0 := hα.continuousAt.eventually_ne (by rwa [hα0])
    have h₂ : ∀ᶠ t in 𝓝 0, β t ≠ 0 := hβ.continuousAt.eventually_ne (by rwa [hβ0])
    filter_upwards [h₁, h₂] with t h₁ h₂
    by_contra! hlt
    let y' := Function.update (Function.update y i (Real.cos t • y i + Real.sin t • y j)) j
      (-Real.sin t • y i + Real.cos t • y j)
    let p' := Function.update (Function.update p i (s i / α t)) j (s j / β t)
    have hsum : ∑ k, p' k ^ 2 - ∑ k, p k ^ 2 = G t - G 0 := by
      rw [← sum_sub_distrib, Fintype.sum_eq_add i j hij]
      · simp only [p', Function.update_self, Function.update_of_ne hij, hG0, G]
        ring
      · rintro k ⟨hki, hkj⟩
        simp [p', Function.update_of_ne hkj, Function.update_of_ne hki]
    have hmem : (y', p') ∈ S := by
      refine ⟨orthonormal_rotate hy hij (Real.cos_sq_add_sin_sq t), fun k ↦ ?_, by linarith⟩
      simp only [y', p']
      rcases eq_or_ne k j with rfl | hkj
      · simp only [Function.update_self, map_add, map_smul, smul_eq_mul]
        exact div_mul_cancel₀ _ h₂
      rcases eq_or_ne k i with rfl | hki
      · simp only [Function.update_of_ne hkj, Function.update_self, map_add, map_smul, smul_eq_mul]
        exact div_mul_cancel₀ _ h₁
      · simp only [Function.update_of_ne hkj, Function.update_of_ne hki, hp k]
    have := isMinOn_iff.1 hmin _ hmem
    simp only at this
    linarith
  have hGd : HasDerivAt G (2 * (s i / l i (y i)) * (-(s i * l i (y j)) / l i (y i) ^ 2) +
      2 * (s j / l j (y j)) * (s j * l j (y i) / l j (y j) ^ 2)) 0 := by
    have h₁ := ((hasDerivAt_const (0 : ℝ) (s i)).fun_div hα (by rwa [hα0])).pow 2
    have h₂ := ((hasDerivAt_const (0 : ℝ) (s j)).fun_div hβ (by rwa [hβ0])).pow 2
    convert h₁.fun_add h₂ using 1
    simp [hα0, hβ0]
  have h0 := hloc.hasDerivAt_eq_zero hGd
  rw [hpi, hpj]
  have hsi := (hs i).ne'
  have hsj := (hs j).ne'
  field_simp at h0 ⊢
  linarith

/-- **The core theorem with weights**: for linear functionals `l i` that take the value `1` on the
members `x i` of an orthonormal family, positive numbers `s i` and arbitrary real numbers `c i`,
there is a point `z` with `‖z‖ ^ 2 ≤ ∑ s i ^ 2` and `|l i z - c i| ≥ s i` for all `i`. -/
theorem exists_norm_sq_le_forall_le_abs_sub [FiniteDimensional ℝ E] (l : ι → E →ₗ[ℝ] ℝ) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (x : ι → E) (hx : Orthonormal ℝ x) (hl : ∀ i, l i (x i) = 1) (c : ι → ℝ) :
    ∃ z : E, ‖z‖ ^ 2 ≤ ∑ i, s i ^ 2 ∧ ∀ i, s i ≤ |l i z - c i| := by
  obtain ⟨y, p, hy, hp, hpR, hsymm⟩ := exists_orthonormal_forall_mul_eq l s hs x hx hl
  obtain ⟨ε, hε, h⟩ := exists_signs (fun i k ↦ p i ^ 4 * p k * l i (y k) / s i)
    (fun i k ↦ by
      have := hsymm i k
      have hsi := (hs i).ne'
      have hsk := (hs k).ne'
      field_simp
      linear_combination p i * p k * this) (fun i ↦ p i ^ 4 * c i / s i)
  refine ⟨∑ i, (ε i * p i) • y i, ?_, fun j ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, hy.inner_sum]
    refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ ?_) hpR
    have hsq : ε i * ε i = 1 := by rcases hε i with h | h <;> rw [h] <;> norm_num
    simp only [conj_trivial]
    linear_combination p i ^ 2 * hsq
  · have hj := h j
    have hpj : p j ≠ 0 := fun h0 ↦ (hs j).ne' (by rw [← hp j, h0, zero_mul])
    have hpos : 0 < p j ^ 4 / s j := by have := hs j; positivity
    have h₁ : p j ^ 4 * p j * l j (y j) / s j = p j ^ 4 / s j * s j := by
      rw [← hp j]
      ring
    have h₂ : ε j * (∑ k, ε k * (p j ^ 4 * p k * l j (y k) / s j) - p j ^ 4 * c j / s j) =
        p j ^ 4 / s j * (ε j * (l j (∑ i, (ε i * p i) • y i) - c j)) := by
      have : ∑ k, ε k * (p j ^ 4 * p k * l j (y k) / s j) =
          p j ^ 4 / s j * l j (∑ i, (ε i * p i) • y i) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        ring
      rw [this]
      ring
    rw [h₁, h₂] at hj
    refine (le_of_mul_le_mul_left hj hpos).trans ?_
    rcases hε j with h | h <;> rw [h]
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _

/-- **The core theorem** of A. Akopyan and A. Polyanskii, *A short proof of Ball's plank theorem*,
arXiv:2609.36163: for an orthonormal basis `x_1, …, x_n` of `ℝⁿ` and linear functionals `ℓ_i` with
`ℓ_i(x_i) = 1` there is for all real numbers `c_i` a point `z` with `‖z‖ ≤ √n` and
`|ℓ_i(z) - c_i| ≥ 1` for all `i`. -/
theorem exists_norm_le_sqrt_card_forall_one_le {n : ℕ}
    (x : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (l : Fin n → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hl : ∀ i, l i (x i) = 1) (c : Fin n → ℝ) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ √n ∧ ∀ i, 1 ≤ |l i z - c i| := by
  obtain ⟨z, hz, h⟩ := exists_norm_sq_le_forall_le_abs_sub l (fun _ ↦ 1) (fun _ ↦ one_pos) x
    x.orthonormal hl c
  exact ⟨z, Real.le_sqrt_of_sq_le (by simpa using hz), h⟩

end TopComb.SymmetricPlanks
