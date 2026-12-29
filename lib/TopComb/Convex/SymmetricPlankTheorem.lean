module

public import TopComb.Convex.OrthonormalPlanks
public import TopComb.GeometryOfNumbers.LatticeWidth

/-!
# Ball's plank theorem for symmetric convex bodies

A plank is the region between two parallel hyperplanes. Its relative width with respect to a convex
body `K` is its width divided by the width of `K` in the same direction. K. Ball proved: if finitely
many planks cover a centrally symmetric convex body, then the sum of their relative widths is at
least `1`. This file follows the proof of A. Akopyan and A. Polyanskii.

* `one_lt_sum_relativeWidth`: the theorem for open planks, given by linear forms on a
  finite-dimensional real normed space. For open planks the sum is larger than `1`.
* `one_le_sum_relativeWidth`: the theorem for closed planks.
* `one_le_sum_relativeWidth_euclidean`: the statement for `ℝᵈ` and planks
  `{x | a k < ⟪v k, x⟫ < b k}` of width `b k - a k`, with unit vectors `v k`.

The width of `K` in the direction of a linear form is `GeometryOfNumbers.directionWidth`. The body
may be symmetric with respect to any point.

The proof pulls the planks back to the Euclidean space with one coordinate for each plank. If the
sum of the relative widths `w k` is at most `1`, the linear map that sends the `k`-th basis vector
to `√(w k)` times a point of `K` in which the `k`-th form is maximal maps the unit ball into `K`. By
`exists_norm_sq_le_forall_le_abs_sub` the unit ball contains a point outside of all pulled-back
planks.

## References

* A. Akopyan, A. Polyanskii, *A short proof of Ball's plank theorem*, arXiv:2609.36163.
* K. Ball, *The plank problem for symmetric bodies*, Invent. Math. 104 (1991), 535–543.
-/

@[expose] public section

namespace TopComb.SymmetricPlanks

open Finset GeometryOfNumbers

variable {κ : Type*} [Fintype κ]

/-- A convex set that is symmetric with respect to `z` contains `z + ∑ k, a k • (u k - z)` for
points `u k` of the set and coefficients with `∑ k, |a k| ≤ 1`. -/
theorem add_sum_smul_sub_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) (hne : K.Nonempty) {z : E} (hz : ∀ x ∈ K, (2 : ℝ) • z - x ∈ K) {u : κ → E}
    (hu : ∀ k, u k ∈ K) {a : κ → ℝ} (ha : ∑ k, |a k| ≤ 1) : z + ∑ k, a k • (u k - z) ∈ K := by
  have hzK : z ∈ K := by
    obtain ⟨x, hx⟩ := hne
    have := hK hx (hz x hx) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    module
  let u' : Option κ → E := fun o ↦ o.elim z fun k ↦ if 0 ≤ a k then u k else (2 : ℝ) • z - u k
  let w : Option κ → ℝ := fun o ↦ o.elim (1 - ∑ k, |a k|) fun k ↦ |a k|
  have h₁ : ∑ o, w o • u' o ∈ K := by
    refine hK.sum_mem (fun o _ ↦ ?_) (by simp [w, Fintype.sum_option]) fun o _ ↦ ?_
    · rcases o with _ | k
      · simpa [w] using ha
      · exact abs_nonneg _
    · rcases o with _ | k
      · exact hzK
      · simp only [u', Option.elim]
        split_ifs
        exacts [hu k, hz _ (hu k)]
  convert h₁ using 1
  simp only [Fintype.sum_option, w, u', Option.elim]
  have h₂ : ∀ k, |a k| • (if 0 ≤ a k then u k else (2 : ℝ) • z - u k) =
      a k • (u k - z) + |a k| • z := by
    intro k
    split_ifs with h
    · rw [abs_of_nonneg h]
      module
    · rw [abs_of_neg (not_le.1 h)]
      module
  simp_rw [h₂, sum_add_distrib, ← sum_smul]
  module

/-- **A point outside of the planks**: let `K` be convex and symmetric with respect to `z`, let
`f k` be linear forms and `u k` points of `K` with `f k (u k) - f k z = h k > 0`. For positive
numbers `w k` with sum at most `1` and arbitrary centers `c k` there is a point `x` of `K` with
`|f k x - c k| ≥ w k * h k` for all `k`. -/
theorem exists_mem_forall_le_abs_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) (hne : K.Nonempty) {z : E} (hz : ∀ x ∈ K, (2 : ℝ) • z - x ∈ K)
    (f : κ → E →ₗ[ℝ] ℝ) {u : κ → E} (hu : ∀ k, u k ∈ K) {h : κ → ℝ} (hh : ∀ k, 0 < h k)
    (hfu : ∀ k, f k (u k) - f k z = h k) {w : κ → ℝ} (hw : ∀ k, 0 < w k) (hw1 : ∑ k, w k ≤ 1)
    (c : κ → ℝ) : ∃ x ∈ K, ∀ k, w k * h k ≤ |f k x - c k| := by
  classical
  let F := EuclideanSpace ℝ κ
  let T : F →ₗ[ℝ] E := ∑ k, (LinearMap.toSpanSingleton ℝ E (√(w k) • (u k - z))).comp
    (EuclideanSpace.proj k : F →L[ℝ] ℝ).toLinearMap
  have hT : ∀ t : F, T t = ∑ k, (t k * √(w k)) • (u k - z) := fun t ↦ by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      smul_smul]
    rfl
  have hs : ∀ k, 0 < √(w k) := fun k ↦ Real.sqrt_pos.2 (hw k)
  have hs2 : ∀ k, √(w k) ^ 2 = w k := fun k ↦ Real.sq_sqrt (hw k).le
  obtain ⟨t, ht, htc⟩ := exists_norm_sq_le_forall_le_abs_sub
    (fun k ↦ (√(w k) * h k)⁻¹ • (f k).comp T) (fun k ↦ √(w k)) hs
    (EuclideanSpace.basisFun κ ℝ) (EuclideanSpace.basisFun κ ℝ).orthonormal (fun k ↦ by
      have h₁ := (hs k).ne'
      have h₂ := (hh k).ne'
      have h₃ : T (EuclideanSpace.basisFun κ ℝ k) = √(w k) • (u k - z) := by
        rw [hT, Finset.sum_eq_single k] <;> simp +contextual
      rw [LinearMap.smul_apply, LinearMap.comp_apply, h₃, map_smul, map_sub, hfu k, smul_eq_mul,
        smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero h₁ h₂)])
    fun k ↦ (c k - f k z) / (√(w k) * h k)
  simp_rw [hs2] at ht
  refine ⟨z + T t, ?_, fun k ↦ ?_⟩
  · rw [hT]
    refine add_sum_smul_sub_mem hK hne hz hu ?_
    have h₁ : (∑ k, |t k| * √(w k)) ^ 2 ≤ (∑ k, |t k| ^ 2) * ∑ k, √(w k) ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    simp_rw [hs2, sq_abs] at h₁
    rw [EuclideanSpace.real_norm_sq_eq] at ht
    have h₂ : 0 ≤ ∑ k, w k := sum_nonneg fun k _ ↦ (hw k).le
    have h₃ : (∑ k, |t k| * √(w k)) ^ 2 ≤ 1 := by nlinarith
    simp_rw [abs_mul, abs_of_pos (hs _)]
    nlinarith [sum_nonneg fun k (_ : k ∈ univ) ↦ mul_nonneg (abs_nonneg (t k)) (hs k).le]
  · have h₁ := htc k
    have hpos : 0 < √(w k) * h k := mul_pos (hs k) (hh k)
    have h₂ : ((√(w k) * h k)⁻¹ • (f k).comp T) t - (c k - f k z) / (√(w k) * h k) =
        (f k (z + T t) - c k) / (√(w k) * h k) := by
      rw [LinearMap.smul_apply, LinearMap.comp_apply, map_add, smul_eq_mul]
      ring
    rw [h₂, abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at h₁
    calc w k * h k = √(w k) * (√(w k) * h k) := by rw [← mul_assoc, Real.mul_self_sqrt (hw k).le]
      _ ≤ _ := h₁

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a compact set that is symmetric with respect to `z`, a linear form attains its maximum in a
point `u` with `f u - f z` equal to half of the width. -/
theorem exists_mem_sub_eq_directionWidth {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {z : E}
    (hz : ∀ x ∈ K, (2 : ℝ) • z - x ∈ K) (f : E →ₗ[ℝ] ℝ) :
    ∃ u ∈ K, f u - f z = directionWidth f K / 2 := by
  obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn hne f.continuous_of_finiteDimensional.continuousOn
  refine ⟨u, hu, ?_⟩
  have h₁ := sub_le_directionWidth hK.isBounded f hu (hz u hu)
  have h₂ : ∀ x ∈ K, f x ≤ f u := fun x hx ↦ hmax hx
  have h₃ : ∀ x ∈ K, 2 * f z - f u ≤ f x := fun x hx ↦ by
    have := h₂ _ (hz x hx)
    rw [map_sub, map_smul, smul_eq_mul] at this
    linarith
  have h₄ := directionWidth_le (K := K) f (w := 2 * (f u - f z))
    (by linarith [h₃ u hu]) fun x hx y hy ↦ by linarith [h₂ x hx, h₃ y hy]
  rw [map_sub, map_smul, smul_eq_mul] at h₁
  linarith

/-- The width of a bounded set with interior points in the direction of a nonzero linear form is
positive. -/
theorem directionWidth_pos {K : Set E} (hK : Bornology.IsBounded K) (hi : (interior K).Nonempty)
    {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) : 0 < directionWidth f K := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
    by_contra! h
    refine hf (LinearMap.ext fun v ↦ le_antisymm (h v) ?_)
    have := h (-v)
    rw [map_neg] at this
    simpa using this
  have hcont : Continuous fun t : ℝ ↦ p + t • v := by fun_prop
  have hev := (hcont.tendsto' 0 p (by simp)).eventually (mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have h₁ := sub_le_directionWidth hK f ht (interior_subset hp)
  rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left] at h₁
  exact (mul_pos ht0 hv).trans_le h₁

variable {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) {z : E}
  (hz : ∀ x ∈ K, (2 : ℝ) • z - x ∈ K) {f : κ → E →ₗ[ℝ] ℝ} (hf : ∀ k, f k ≠ 0) {a b : κ → ℝ}

include hK hconv hint hz hf in
/-- **Ball's plank theorem for open planks**: let `K` be a convex body in a finite-dimensional real
normed space that is symmetric with respect to a point `z`. If the open planks
`{x | a k < f k x < b k}` cover `K`, then the sum of their relative widths with respect to `K` is
larger than `1`. A. Akopyan, A. Polyanskii, *A short proof of Ball's plank theorem*,
arXiv:2609.36163. -/
theorem one_lt_sum_relativeWidth (hab : ∀ k, a k < b k)
    (hcov : K ⊆ ⋃ k, {x | a k < f k x ∧ f k x < b k}) :
    1 < ∑ k, (b k - a k) / directionWidth (f k) K := by
  by_contra! hle
  have hne : K.Nonempty := hint.mono interior_subset
  have hW : ∀ k, 0 < directionWidth (f k) K := fun k ↦ directionWidth_pos hK.isBounded hint (hf k)
  choose u hu hfu using fun k ↦ exists_mem_sub_eq_directionWidth hK hne hz (f k)
  obtain ⟨x, hx, h⟩ := exists_mem_forall_le_abs_sub hconv hne hz f hu (fun k ↦ half_pos (hW k)) hfu
    (fun k ↦ div_pos (sub_pos.2 (hab k)) (hW k)) hle fun k ↦ (a k + b k) / 2
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov hx)
  have h₁ := h k
  have h₂ : (b k - a k) / directionWidth (f k) K * (directionWidth (f k) K / 2) =
      (b k - a k) / 2 := by
    have := (hW k).ne'
    field_simp
  rw [h₂] at h₁
  refine absurd h₁ (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith [hk.1, hk.2]

include hK hconv hint hz hf in
/-- **Ball's plank theorem**: let `K` be a convex body in a finite-dimensional real normed space
that is symmetric with respect to a point `z`. If the closed planks `{x | a k ≤ f k x ≤ b k}` cover
`K`, then the sum of their relative widths with respect to `K` is at least `1`. A. Akopyan,
A. Polyanskii, *A short proof of Ball's plank theorem*, arXiv:2609.36163. -/
theorem one_le_sum_relativeWidth (hab : ∀ k, a k ≤ b k)
    (hcov : K ⊆ ⋃ k, {x | a k ≤ f k x ∧ f k x ≤ b k}) :
    1 ≤ ∑ k, (b k - a k) / directionWidth (f k) K := by
  have h : ∀ δ : ℝ, 0 < δ → 1 ≤ ∑ k, ((b k + δ) - (a k - δ)) / directionWidth (f k) K :=
    fun δ hδ ↦ (one_lt_sum_relativeWidth hK hconv hint hz hf
      (fun k ↦ by linarith [hab k]) fun x hx ↦ by
        obtain ⟨k, hk₁, hk₂⟩ := Set.mem_iUnion.1 (hcov hx)
        exact Set.mem_iUnion.2 ⟨k, by linarith, by linarith⟩).le
  have hcont : Continuous fun δ : ℝ ↦
      ∑ k, ((b k + δ) - (a k - δ)) / directionWidth (f k) K :=
    continuous_finsetSum _ fun k _ ↦ Continuous.div_const (by fun_prop) _
  have hlim := (hcont.tendsto' 0 (∑ k, (b k - a k) / directionWidth (f k) K) (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin h)

/-- **Ball's plank theorem in `ℝᵈ`**: if a convex body `K ⊂ ℝᵈ` with `K = -K` is covered by finitely
many planks `{x | a k < ⟪v k, x⟫ < b k}` with unit vectors `v k`, then the sum of their relative
widths `(b k - a k) / width(K, v k)` is at least `1`. A. Akopyan, A. Polyanskii, *A short proof of
Ball's plank theorem*, arXiv:2609.36163. -/
theorem one_le_sum_relativeWidth_euclidean {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hsymm : ∀ x ∈ K, -x ∈ K) (v : κ → EuclideanSpace ℝ (Fin d)) (hv : ∀ k, ‖v k‖ = 1)
    {a b : κ → ℝ} (hab : ∀ k, a k < b k)
    (hcov : K ⊆ ⋃ k, {x | a k < inner ℝ (v k) x ∧ inner ℝ (v k) x < b k}) :
    1 ≤ ∑ k, (b k - a k) / directionWidth (innerₛₗ ℝ (v k)) K := by
  refine (one_lt_sum_relativeWidth hK hconv hint (z := 0) (by simpa using hsymm)
    (fun k h ↦ ?_) hab hcov).le
  have h₁ := LinearMap.congr_fun h (v k)
  simp [hv k] at h₁

end TopComb.SymmetricPlanks
