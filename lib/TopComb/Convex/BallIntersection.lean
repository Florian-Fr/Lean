module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Enlarged balls with a common point: the theorems of Bohnenblust

Let `E` be a real normed space of dimension `n`. If the closed balls `B(xᵢ, rᵢ)` satisfy
`‖xᵢ - xⱼ‖ ≤ rᵢ + rⱼ`, the balls with radii `2n/(n+1) · rᵢ` have a common point
(`TopComb.exists_forall_norm_sub_le_two_mul_div_mul`). By Helly's theorem it is enough to look at
`N ≤ n + 1` balls, and there a weighted mean of the centres works; the weights
`wᵢ = max (0, T / rᵢ - (1 - 2/N)) / 2` are found with the intermediate value theorem
(`TopComb.exists_weights_sum_mul_sub_le`).

The two theorems of F. Bohnenblust, *Convex regions and projections in Minkowski spaces*, Ann. of
Math. 39 (1938), 301–308, follow.

* **Enclosing balls** (`TopComb.exists_forall_dist_le_div_mul`): a set `A ⊆ E` whose points have
  pairwise distances at most `D` lies in a closed ball of radius `n/(n+1) · D`. The constant is best
  possible for every `n` (`TopComb.exists_simplex_enclosing_radius_ge`): take the vertices of a
  regular simplex `S` and the norm with unit ball `S - S`.
* **Projections** (`TopComb.exists_projection_norm_le`): a hyperplane `H ⊆ E` is the range of a
  linear projection of norm at most `2 - 2/n`. This constant is best possible as well
  (`TopComb.two_sub_two_div_le_norm_of_projection`): the hyperplane of the vectors with coordinate
  sum zero in `ℓ₁ⁿ` is an example.
-/

@[expose] public section

open Finset Module

namespace TopComb

/-- For positive numbers `r₁, …, r_N` there are convex weights `w` with
`∑ⱼ wⱼ rⱼ - 2 wᵢ rᵢ ≤ (1 - 2/N) rᵢ` for every `i`. -/
theorem exists_weights_sum_mul_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ i, ∑ j, w j * r j - 2 * (w i * r i) ≤ (1 - 2 / Fintype.card ι) * r i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  rcases hN1.eq_or_lt with h1 | h2
  · -- one ball
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.ge
    have : Unique ι := { default := i₀, uniq := fun _ ↦ Subsingleton.elim _ _ }
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun i ↦ ?_⟩
    rw [hN, ← h1, Fintype.sum_unique, Subsingleton.elim i default]
    norm_num
    linarith
  have hN2 : 2 ≤ N := by rw [hN]; exact_mod_cast h2
  set κ : ℝ := 1 - 2 / N with hκ
  have hNκ : N * (1 - κ) = 2 := by rw [hκ]; field_simp; ring
  have hκ0 : 0 ≤ κ := by
    rw [hκ, sub_nonneg, div_le_one (by linarith)]
    exact hN2
  -- choose `T` with `∑ᵢ max (0, T / rᵢ - κ) = 2`
  obtain ⟨T, ⟨hT0, -⟩, hT⟩ : ∃ T ∈ Set.Icc 0 (r i₀ * (2 + κ)), ∑ i, max 0 (T / r i - κ) = 2 := by
    refine intermediate_value_Icc (f := fun T ↦ ∑ i, max 0 (T / r i - κ))
      (mul_nonneg (hr i₀).le (by linarith)) (Continuous.continuousOn (by fun_prop)) ⟨?_, ?_⟩
    · simp [hκ0]
    · refine le_trans ?_ (single_le_sum (fun i _ ↦ le_max_left _ _) (mem_univ i₀))
      refine le_max_of_le_right (le_of_eq ?_)
      rw [mul_div_cancel_left₀ _ (hr i₀).ne']
      ring
  set u : ι → ℝ := fun i ↦ max 0 (T / r i - κ)
  have hu0 (i : ι) : 0 ≤ u i := le_max_left _ _
  have hu1 (i : ι) : T - κ * r i ≤ u i * r i := by
    have h : (T / r i - κ) * r i = T - κ * r i := by rw [sub_mul, div_mul_cancel₀ _ (hr i).ne']
    exact h ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (hr i).le
  have hu2 (i : ι) : u i * r i ≤ T * ((1 - κ) ^ 2 + κ * u i) := by
    rcases (hu0 i).eq_or_lt with h | h
    · rw [← h, zero_mul]; positivity
    · have h3 : u i = T / r i - κ := by
        rcases max_choice 0 (T / r i - κ) with h4 | h4
        · exact absurd h4 h.ne'
        · exact h4
      have h5 : T = r i * (u i + κ) := by
        rw [h3, sub_add_cancel, mul_div_cancel₀ _ (hr i).ne']
      have h6 : 0 ≤ r i * κ * (u i - (1 - κ)) ^ 2 :=
        mul_nonneg (mul_nonneg (hr i).le hκ0) (sq_nonneg _)
      calc u i * r i ≤ u i * r i + r i * κ * (u i - (1 - κ)) ^ 2 := by linarith
        _ = r i * (u i + κ) * ((1 - κ) ^ 2 + κ * u i) := by ring
        _ = T * ((1 - κ) ^ 2 + κ * u i) := by rw [← h5]
  have hsum : ∑ i, u i * r i ≤ 2 * T := by
    calc ∑ i, u i * r i ≤ ∑ i, T * ((1 - κ) ^ 2 + κ * u i) := sum_le_sum fun i _ ↦ hu2 i
      _ = T * (N * (1 - κ) * (1 - κ) + κ * ∑ i, u i) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        ring
      _ = 2 * T := by rw [hT, hNκ]; ring
  refine ⟨fun i ↦ u i / 2, fun i ↦ div_nonneg (hu0 i) zero_le_two, ?_, fun i ↦ ?_⟩
  · rw [← Finset.sum_div, hT, div_self two_ne_zero]
  · have : ∑ j, u j / 2 * r j = (∑ j, u j * r j) / 2 := by
      rw [Finset.sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [this]
    have := hu1 i
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `N` balls `B(xᵢ, rᵢ)` with `‖xᵢ - xⱼ‖ ≤ rᵢ + rⱼ` in a normed space have a common point after
multiplication of the radii by `2 - 2/N`. -/
theorem exists_forall_norm_sub_le_of_fintype {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → E)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hx : ∀ i j, ‖x i - x j‖ ≤ r i + r j) :
    ∃ c : E, ∀ i, ‖x i - c‖ ≤ (2 - 2 / Fintype.card ι) * r i := by
  classical
  obtain ⟨w, hw0, hw1, hw⟩ := exists_weights_sum_mul_sub_le r hr
  refine ⟨∑ j, w j • x j, fun i ↦ ?_⟩
  have h1 : x i - ∑ j, w j • x j = ∑ j, w j • (x i - x j) := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hw1, one_smul]
  have h2 (j : ι) : ‖w j • (x i - x j)‖ ≤
      w j * r i + w j * r j - if j = i then 2 * (w i * r i) else 0 := by
    rw [norm_smul, Real.norm_of_nonneg (hw0 j)]
    split_ifs with h
    · subst h; simp; linarith
    · rw [sub_zero, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hx i j) (hw0 j)
  calc ‖x i - ∑ j, w j • x j‖ ≤ ∑ j, ‖w j • (x i - x j)‖ := h1 ▸ norm_sum_le _ _
    _ ≤ ∑ j, (w j * r i + w j * r j - if j = i then 2 * (w i * r i) else 0) :=
      sum_le_sum fun j _ ↦ h2 j
    _ = r i + (∑ j, w j * r j - 2 * (w i * r i)) := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hw1, sum_ite_eq' univ i]
      simp only [mem_univ, ite_true]
      ring
    _ ≤ (2 - 2 / Fintype.card ι) * r i := by linarith [hw i]

variable [FiniteDimensional ℝ E]

/-- In a normed space of dimension `n` let `B(xᵢ, rᵢ)` be closed balls with
`‖xᵢ - xⱼ‖ ≤ rᵢ + rⱼ`. The balls with the same centres and the radii `2n/(n+1) · rᵢ` have a common
point. -/
theorem exists_forall_norm_sub_le_two_mul_div_mul {ι : Type*} (x : ι → E) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hx : ∀ i j, ‖x i - x j‖ ≤ r i + r j) :
    ∃ c : E, ∀ i, ‖x i - c‖ ≤ 2 * finrank ℝ E / (finrank ℝ E + 1) * r i := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨c, hc⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
    (F := fun i ↦ Metric.closedBall (x i) (2 * finrank ℝ E / (finrank ℝ E + 1) * r i))
    (fun i ↦ convex_closedBall _ _) (fun i ↦ isCompact_closedBall _ _) fun I hI ↦ by
      rcases I.eq_empty_or_nonempty with rfl | hne
      · simp
      have : Nonempty I := hne.to_subtype
      obtain ⟨c, hc⟩ := exists_forall_norm_sub_le_of_fintype (fun i : I ↦ x i) (fun i ↦ r i)
        (fun i ↦ hr i) fun i j ↦ hx i j
      refine ⟨c, Set.mem_iInter₂.2 fun i hi ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      refine (hc ⟨i, hi⟩).trans (mul_le_mul_of_nonneg_right ?_ (hr i).le)
      have h0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
      have h1 : (Fintype.card I : ℝ) ≤ finrank ℝ E + 1 := by
        rw [Fintype.card_coe]; exact_mod_cast hI
      have h2 : 2 / ((finrank ℝ E : ℝ) + 1) ≤ 2 / Fintype.card I :=
        div_le_div_of_nonneg_left zero_le_two h0 h1
      have h3 : 2 * (finrank ℝ E : ℝ) / (finrank ℝ E + 1) = 2 - 2 / (finrank ℝ E + 1) := by
        field_simp; ring
      linarith
  refine ⟨c, fun i ↦ ?_⟩
  have := Set.mem_iInter.1 hc i
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this

/-- **Bohnenblust's theorem on enclosing balls.** In a normed space of dimension `n`, a set whose
points have pairwise distances at most `D` lies in a closed ball of radius `n/(n+1) · D`
(F. Bohnenblust, *Convex regions and projections in Minkowski spaces* (1938)). -/
theorem exists_forall_dist_le_div_mul {A : Set E} {D : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    ∃ c : E, ∀ x ∈ A, dist x c ≤ finrank ℝ E / (finrank ℝ E + 1) * D := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  have hD : 0 ≤ D := dist_nonneg.trans (hA a ha a ha)
  rcases hD.eq_or_lt with rfl | hD
  · exact ⟨a, fun x hx ↦ by simpa using hA x hx a ha⟩
  obtain ⟨c, hc⟩ := exists_forall_norm_sub_le_two_mul_div_mul (fun x : A ↦ (x : E))
    (fun _ ↦ D / 2) (fun _ ↦ half_pos hD) fun x y ↦ by
      rw [← dist_eq_norm, add_halves]; exact hA x x.2 y y.2
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [dist_eq_norm]
  convert hc ⟨x, hx⟩ using 1
  ring

/-- **Bohnenblust's theorem on projections.** In a normed space of dimension `n`, every linear
subspace of dimension `n - 1` is the range of a linear projection of norm at most `2 - 2/n`
(F. Bohnenblust, *Convex regions and projections in Minkowski spaces* (1938)). -/
theorem exists_projection_norm_le (H : Submodule ℝ E) (hH : finrank ℝ H + 1 = finrank ℝ E) :
    ∃ P : E →L[ℝ] E, (∀ x, P x ∈ H) ∧ (∀ x ∈ H, P x = x) ∧ ‖P‖ ≤ 2 - 2 / finrank ℝ E := by
  have hlt : H < ⊤ := lt_top_iff_ne_top.2 fun h ↦ by
    rw [h, finrank_top] at hH; omega
  obtain ⟨e, -, he⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨f, hfe, hf⟩ := Submodule.exists_le_ker_of_notMem he
  have hker : LinearMap.ker f = H := by
    refine (Submodule.eq_of_le_of_finrank_le hf ?_).symm
    have : LinearMap.ker f ≠ ⊤ := fun h ↦ hfe (by
      have : e ∈ LinearMap.ker f := h ▸ Submodule.mem_top
      exact this)
    have := Submodule.finrank_lt this
    omega
  have hmem {x : E} : x ∈ H ↔ f x = 0 := by rw [← hker, LinearMap.mem_ker]
  have hne (h : H) : 0 < ‖e - h‖ := norm_pos_iff.2 fun h0 ↦ he (sub_eq_zero.1 h0 ▸ h.2)
  obtain ⟨y, hy⟩ := exists_forall_norm_sub_le_two_mul_div_mul (fun h : H ↦ h) (fun h ↦ ‖e - h‖)
    hne fun h h' ↦ by
      have : ‖h - h'‖ = ‖(e - h') - (e - h)‖ := by
        rw [← Submodule.norm_coe]; congr 1; push_cast; abel
      rw [this, add_comm]
      exact norm_sub_le _ _
  set m : ℝ := (finrank ℝ H : ℝ)
  have hm : (finrank ℝ E : ℝ) = m + 1 := by rw [← hH]; push_cast; rfl
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hlam : 2 * m / (m + 1) = 2 - 2 / finrank ℝ E := by rw [hm]; field_simp; ring
  have hlam0 : 0 ≤ 2 * m / (m + 1) := by positivity
  let g : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((f e)⁻¹ • f)
  have hg (x : E) : g x = (f e)⁻¹ * f x := rfl
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - g.smulRight (e - y)
  have hP (x : E) : P x = x - g x • (e - y) := rfl
  have hPH (x : E) (hx : x ∈ H) : P x = x := by rw [hP, hg, hmem.1 hx]; simp
  refine ⟨P, fun x ↦ ?_, hPH, ?_⟩
  · rw [hmem, hP, map_sub, map_smul, map_sub, hmem.1 y.2, hg]
    simp only [smul_eq_mul, sub_zero]
    rw [mul_right_comm, inv_mul_cancel₀ hfe, one_mul, sub_self]
  · rw [← hlam]
    refine P.opNorm_le_bound hlam0 fun x ↦ ?_
    by_cases hx : x ∈ H
    · rw [hPH x hx]
      rcases (Nat.zero_le (finrank ℝ H)).eq_or_lt with h0 | h0
      · have : x = 0 := by simpa [Submodule.finrank_eq_zero.1 h0.symm] using hx
        simp [this]
      · have : 1 ≤ m := by simp only [m]; exact_mod_cast h0
        refine le_mul_of_one_le_left (norm_nonneg x) ?_
        rw [one_le_div (by linarith)]
        linarith
    · have ht : g x ≠ 0 := by
        rw [hg]; exact mul_ne_zero (inv_ne_zero hfe) fun h ↦ hx (hmem.2 h)
      have hh : e - (g x)⁻¹ • x ∈ H := by
        rw [hmem, map_sub, map_smul, hg, smul_eq_mul]
        have : f x ≠ 0 := fun h ↦ hx (hmem.2 h)
        field_simp
        simp
      have h1 := hy ⟨_, hh⟩
      have h2 : e - (e - (g x)⁻¹ • x) = (g x)⁻¹ • x := by abel
      simp only [h2] at h1
      have h3 : P x = -(g x • ((e - (g x)⁻¹ • x) - y)) := by
        rw [hP, smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
        abel
      rw [← Submodule.norm_coe] at h1
      push_cast at h1
      rw [h3, norm_neg, norm_smul]
      calc ‖g x‖ * ‖e - (g x)⁻¹ • x - y‖ ≤ ‖g x‖ * (2 * m / (m + 1) * ‖(g x)⁻¹ • x‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = 2 * m / (m + 1) * ‖x‖ := by
          rw [norm_smul, norm_inv]
          field_simp [norm_ne_zero_iff.2 ht]

/-- In `ℓ₁` a coordinate of a vector with coordinate sum zero is at most half of the norm. -/
theorem two_mul_apply_le_norm_of_sum_eq_zero {ι : Type*} [Fintype ι] (z : PiLp 1 fun _ : ι ↦ ℝ)
    (hz : ∑ k, z k = 0) (i : ι) : 2 * z i ≤ ‖z‖ := by
  classical
  rw [PiLp.norm_eq_of_L1, ← add_sum_erase _ _ (mem_univ i)]
  rw [← add_sum_erase _ _ (mem_univ i)] at hz
  have h1 : |∑ k ∈ univ.erase i, z k| ≤ ∑ k ∈ univ.erase i, ‖z k‖ := abs_sum_le_sum_abs _ _
  have h2 : z i = -∑ k ∈ univ.erase i, z k := by linarith
  have h3 : z i ≤ ‖z i‖ := le_abs_self _
  have h4 := neg_abs_le (∑ k ∈ univ.erase i, z k)
  linarith

/-- The coordinate sum on `ℓ₁ⁿ`, as a linear functional. -/
def coordinateSum (n : ℕ) : (PiLp 1 fun _ : Fin n ↦ ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

theorem coordinateSum_apply {n : ℕ} (x : PiLp 1 fun _ : Fin n ↦ ℝ) :
    coordinateSum n x = ∑ i, x i := rfl

theorem finrank_ker_coordinateSum (n : ℕ) :
    finrank ℝ (LinearMap.ker (coordinateSum (n + 1))) = n := by
  have h : coordinateSum (n + 1) ≠ 0 := fun h ↦ by
    have := congrArg (· (WithLp.toLp 1 (Pi.single 0 1))) h
    simp [coordinateSum_apply] at this
  have := Module.Dual.finrank_ker_add_one_of_ne_zero h
  simp only [finrank_eq_card_basis (PiLp.basisFun 1 ℝ (Fin (n + 1))), Fintype.card_fin] at this
  omega

/-- The constant `n/(n+1)` in Bohnenblust's theorem on enclosing balls is best possible: some normed
space `V` of dimension `n` contains `n + 1` points with pairwise distances at most one such that
every point `c` of `V` has distance at least `n/(n+1)` from one of them. Here `V` is the space of
vectors of `ℝⁿ⁺¹` with coordinate sum zero and the norm `‖x‖₁`, and the points are the vertices of a
regular simplex. -/
theorem exists_simplex_enclosing_radius_ge (n : ℕ) :
    ∃ (V : Submodule ℝ (PiLp 1 fun _ : Fin (n + 1) ↦ ℝ)) (v : Fin (n + 1) → V),
      finrank ℝ V = n ∧ (∀ i j, dist (v i) (v j) ≤ 1) ∧
        ∀ c : V, ∃ i, (n : ℝ) / (n + 1) ≤ dist (v i) c := by
  classical
  have hn : (0 : ℝ) < n + 1 := by positivity
  let w (i : Fin (n + 1)) : PiLp 1 fun _ : Fin (n + 1) ↦ ℝ :=
    WithLp.toLp 1 fun j ↦ (Pi.single i (1 / 2 : ℝ) : Fin (n + 1) → ℝ) j - 1 / (2 * (n + 1))
  have hwφ (i : Fin (n + 1)) : w i ∈ LinearMap.ker (coordinateSum (n + 1)) := by
    rw [LinearMap.mem_ker, coordinateSum_apply]
    simp only [w, sum_sub_distrib, sum_pi_single', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  refine ⟨LinearMap.ker (coordinateSum (n + 1)), fun i ↦ ⟨w i, hwφ i⟩,
    finrank_ker_coordinateSum n, fun i j ↦ ?_, fun c ↦ ?_⟩
  · rw [Subtype.dist_eq, dist_eq_norm, PiLp.norm_eq_of_L1]
    calc ∑ k, ‖(w i - w j) k‖ ≤ ∑ k, ((Pi.single i (1 / 2 : ℝ) : Fin (n + 1) → ℝ) k +
          (Pi.single j (1 / 2 : ℝ) : Fin (n + 1) → ℝ) k) := by
          refine sum_le_sum fun k _ ↦ ?_
          have h1 (l : Fin (n + 1)) : 0 ≤ (Pi.single l (1 / 2 : ℝ) : Fin (n + 1) → ℝ) k := by
            by_cases h : k = l
            · subst h; simp
            · simp [Pi.single_eq_of_ne h]
          have h2 : (w i - w j) k = (Pi.single i (1 / 2 : ℝ) : Fin (n + 1) → ℝ) k -
              (Pi.single j (1 / 2 : ℝ) : Fin (n + 1) → ℝ) k := by simp [w]
          rw [h2, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [h1 i, h1 j]
      _ = 1 := by simp [sum_add_distrib]; norm_num
  · have hc : ∑ k, (c : PiLp 1 fun _ : Fin (n + 1) ↦ ℝ) k = 0 := c.2
    have hsum : ∑ _i : Fin (n + 1), (n : ℝ) / (n + 1) ≤ ∑ i, ‖w i - c‖ := by
      calc ∑ _i : Fin (n + 1), (n : ℝ) / (n + 1)
          = ∑ i, 2 * (w i - (c : PiLp 1 fun _ : Fin (n + 1) ↦ ℝ)) i := by
            rw [← mul_sum]
            simp only [PiLp.sub_apply, sum_sub_distrib, hc, w, Pi.single_eq_same, sum_const,
              card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            field_simp
            ring
        _ ≤ ∑ i, ‖w i - c‖ := sum_le_sum fun i _ ↦ two_mul_apply_le_norm_of_sum_eq_zero _ (by
            have := hwφ i
            rw [LinearMap.mem_ker, coordinateSum_apply] at this
            simp only [PiLp.sub_apply, sum_sub_distrib, hc, this, sub_zero]) i
    obtain ⟨i, -, hi⟩ := exists_le_of_sum_le univ_nonempty hsum
    exact ⟨i, by rwa [Subtype.dist_eq, dist_eq_norm]⟩

/-- The constant `2 - 2/n` in Bohnenblust's theorem on projections is best possible: every linear
projection of `ℓ₁ⁿ` onto the hyperplane of the vectors with coordinate sum zero has norm at least
`2 - 2/n`. -/
theorem two_sub_two_div_le_norm_of_projection {n : ℕ} (hn : 0 < n)
    (P : (PiLp 1 fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 fun _ : Fin n ↦ ℝ)
    (hP : ∀ x, P x ∈ LinearMap.ker (coordinateSum n))
    (hP' : ∀ x ∈ LinearMap.ker (coordinateSum n), P x = x) : 2 - 2 / (n : ℝ) ≤ ‖P‖ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let e (i : Fin n) : PiLp 1 fun _ : Fin n ↦ ℝ := PiLp.single 1 i 1
  have he (i : Fin n) : ∑ k, e i k = 1 := by simp [e]
  -- `z = e i - P (e i)` does not depend on `i`
  let i₀ : Fin n := ⟨0, hn⟩
  let z := e i₀ - P (e i₀)
  have hz (i : Fin n) : P (e i) = e i - z := by
    have h := hP' (e i - e i₀) (by
      rw [LinearMap.mem_ker, map_sub, coordinateSum_apply, coordinateSum_apply, he, he, sub_self])
    rw [map_sub] at h
    simp only [z]
    rw [sub_eq_iff_eq_add] at h
    rw [h]; abel
  have hz1 : ∑ i, z i = 1 := by
    have h := hP (e i₀)
    rw [LinearMap.mem_ker, coordinateSum_apply] at h
    simp only [z, PiLp.sub_apply, sum_sub_distrib, he, h, sub_zero]
  have hsum : ∑ _i : Fin n, (2 - 2 / (n : ℝ)) ≤ ∑ _i : Fin n, ‖P‖ := by
    calc ∑ _i : Fin n, (2 - 2 / (n : ℝ)) = ∑ i, 2 * (P (e i)) i := by
          simp only [hz, PiLp.sub_apply, ← mul_sum, sum_sub_distrib, hz1]
          simp [e]
          field_simp
      _ ≤ ∑ i, ‖P (e i)‖ := sum_le_sum fun i _ ↦
          two_mul_apply_le_norm_of_sum_eq_zero (P (e i)) (hP (e i)) i
      _ ≤ ∑ _i : Fin n, ‖P‖ := sum_le_sum fun i _ ↦ by
          simpa [e] using P.le_opNorm (e i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_left hsum hn0

end TopComb
