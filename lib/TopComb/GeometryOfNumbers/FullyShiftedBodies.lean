module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TopComb.GeometryOfNumbers.DiagonalCompression
public import TopComb.GeometryOfNumbers.ShakingIntegral

/-!
# Fully shifted bodies

Let `ι` be linearly ordered. An anti-blocking body `A` in `ℝ^ι` is fully shifted if any part of a
coordinate can be transferred to an earlier coordinate without leaving `A`.

* `IsFullyShifted`: the definition; `isFullyShifted_iff_compress`: an anti-blocking body is fully
  shifted if and only if it is equal to all compressions `compress i j A`, `i < j`;
* `IsFullyShifted.antitone_intercept`: the intercepts are nonincreasing;
* `compress_eq_self_of_lintegral_le`: compression decreases the integral of `exp (∑ c k * x k)`,
  where `c` is strictly increasing, with equality only for a body that is equal to its compression;
* `exists_perm_intercept_compress`: up to a permutation, compression does not decrease the
  intercepts.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Definition 3.2.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal

namespace TopComb.GeometryOfNumbers

section LinearOrder

variable {ι : Type*} [LinearOrder ι] {A B K : Set (ι → ℝ)} {i j : ι} {x : ι → ℝ}

/-- **Fully shifted bodies**: anti-blocking bodies that contain with `x` the points
`x + τ (e_i - e_j)` for `i < j` and `0 ≤ τ ≤ x j`. -/
structure IsFullyShifted (A : Set (ι → ℝ)) : Prop extends IsAntiBlocking A where
  transfer_mem : ∀ x ∈ A, ∀ i j, i < j → ∀ τ : ℝ, 0 ≤ τ → τ ≤ x j →
    x + τ • (Pi.single i 1 - Pi.single j 1) ∈ A

/-- The transfer in terms of the changed coordinates. -/
theorem add_smul_single_sub_single (h : i ≠ j) (x : ι → ℝ) (τ : ℝ) :
    x + τ • (Pi.single i 1 - Pi.single j 1) = update (update x j (x j - τ)) i (x i + τ) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [h]
  · by_cases hk' : k = j
    · subst hk'; simp [hk, sub_eq_add_neg]
    · simp [hk, hk']

theorem IsFullyShifted.update_mem (hA : IsFullyShifted A) (hx : x ∈ A) (h : i < j) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ ≤ x j) : update (update x j (x j - τ)) i (x i + τ) ∈ A := by
  rw [← add_smul_single_sub_single h.ne]; exact hA.transfer_mem x hx i j h τ h0 hτ

/-- The intercepts of a fully shifted body are nonincreasing. -/
theorem IsFullyShifted.antitone_intercept (hA : IsFullyShifted A) : Antitone (intercept A) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · rfl
  · have h1 := (hA.isGreatest_intercept j).1
    have h2 := hA.update_mem h1.2 h h1.1 (by simp)
    have h3 := hA.le_intercept h2 i
    simpa [h.ne] using h3

/-- An anti-blocking body is fully shifted if and only if it is equal to all its compressions in the
directions `i < j`. -/
theorem isFullyShifted_iff_compress (hA : IsAntiBlocking A) :
    IsFullyShifted A ↔ ∀ (i j : ι) (h : i < j), compress h.ne A = A := by
  constructor
  · intro hS i j h
    ext x
    rw [mem_compress_iff]
    constructor
    · rintro ⟨hx, t, hp, hq⟩
      have ht : 0 ≤ t := by simpa [h.ne'] using hA.nonneg _ hp j
      have h1 := hS.update_mem hq h ht (by simp [h.ne', hx])
      have h2 : x i - t + t = x i := by ring
      have h3 : t + x j - t = x j := by ring
      have h4 : update (update (update (update x j (t + x j)) i (x i - t)) j (x j)) i (x i)
          = x := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · by_cases hk' : k = j
          · subst hk'; simp [hk]
          · simp [hk, hk']
      simpa [h.ne', h2, h3, h4] using h1
    · intro hx
      refine ⟨hA.nonneg x hx j, 0, ?_, by simpa using hx⟩
      simpa using hS.update_mem hx h (hA.nonneg x hx j) le_rfl
  · intro hC
    refine ⟨hA, fun x hx i j h τ h0 hτ => ?_⟩
    rw [add_smul_single_sub_single h.ne]
    rw [← hC i j h, mem_compress_iff] at hx ⊢
    obtain ⟨-, t, hp, hq⟩ := hx
    refine ⟨by simpa [h.ne'] using hτ, t, ?_, ?_⟩
    · have h1 : x i + τ + (x j - τ) - t = x i + x j - t := by ring
      have h2 : update (update (update (update x j (x j - τ)) i (x i + τ)) j t) i (x i + x j - t) =
          update (update x j t) i (x i + x j - t) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · by_cases hk' : k = j
          · subst hk'; simp [hk]
          · simp [hk, hk']
      simpa [h.ne', h1, h2] using hp
    · rcases (hτ.trans' h0).eq_or_lt with h3 | h3
      · have : τ = 0 := le_antisymm (by rwa [← h3] at hτ) h0
        subst this
        simpa using hq
      · have h4 := hA.convex hp hq (a := τ / x j) (b := (x j - τ) / x j) (by positivity)
          (div_nonneg (by linarith) h3.le) (by field_simp; ring)
        convert h4 using 1
        ext k
        by_cases hk : k = i
        · subst hk; simp; field_simp; ring
        · by_cases hk' : k = j
          · subst hk'; simp [hk]; field_simp; ring
          · simp [hk, hk']; field_simp; ring

end LinearOrder

section Compression

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A B K : Set (ι → ℝ)} {i j : ι}

/-- The function `exp (∑ c k * x k)` with values in `[0, ∞]`. -/
noncomputable def expWeight (c x : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ k, c k * x k))

omit [DecidableEq ι] in
theorem measurable_expWeight (c : ι → ℝ) : Measurable (expWeight c) := by
  unfold expWeight; fun_prop

omit [DecidableEq ι] in
/-- The integral of `exp (∑ c k * x k)` over a compact set is finite. -/
theorem lintegral_expWeight_ne_top (c : ι → ℝ) (hK : IsCompact K) :
    ∫⁻ x in K, expWeight c x ≠ ∞ := by
  have h : Continuous fun x : ι → ℝ => Real.exp (∑ k, c k * x k) := by fun_prop
  exact (h.continuousOn.integrableOn_compact hK).lintegral_lt_top.ne

/-- **Compression decreases the integral of `exp (∑ c k * x k)`** for `c i < c j`, unless the body
is equal to its compression. -/
theorem compress_eq_self_of_lintegral_le (hB : IsAntiBlocking B) (h : i ≠ j) {c : ι → ℝ}
    (hc : c i < c j) (hle : ∫⁻ x in B, expWeight c x ≤ ∫⁻ x in compress h B, expWeight c x) :
    compress h B = B := by
  have h1 (K : Set (ι → ℝ)) : ∫⁻ x in addCoord h '' K, expWeight c ((addCoord h).symm x) =
      ∫⁻ x in K, expWeight c x := by
    have h2 := (measurePreserving_addCoord h).setLIntegral_comp_emb
      (addCoord h).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (fun x => expWeight c ((addCoord h).symm x)) K
    rw [← h2]
    simp
  have hF : Measurable fun x => expWeight c ((addCoord h).symm x) :=
    (measurable_expWeight c).comp
      (addCoord h).symm.toContinuousLinearEquiv.continuous.measurable
  have h3 : shake j (addCoord h '' B) = addCoord h '' B := by
    refine shake_eq_self_of_lintegral_le hF (fun x => ENNReal.ofReal_ne_top) (fun x s t _ hst => ?_)
      (isCompact_addCoord_image h hB.isCompact) (hB.convex.linear_image (addCoord h).toLinearMap)
      ?_ ?_ ?_ ?_
    · refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (Real.exp_lt_exp.2 ?_)
      have h4 (s : ℝ) : ∑ k, c k * (addCoord h).symm (update x j s) k =
          ∑ k ∈ Finset.univ.erase j \ {i}, c k * x k + c i * x i + (c j - c i) * s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.sum_sdiff (Finset.singleton_subset_iff.2
            (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)), Finset.sum_singleton]
        have h5 : ∑ k ∈ Finset.univ.erase j \ {i}, c k * (addCoord h).symm (update x j s) k =
            ∑ k ∈ Finset.univ.erase j \ {i}, c k * x k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_singleton] at hk
          simp [addCoord_symm_apply, hk.1, hk.2]
        rw [h5]
        simp [addCoord_symm_apply, h, h.symm]
        ring
      rw [h4, h4]
      nlinarith
    · rw [interior_addCoord_image]; exact hB.interior_nonempty.image _
    · rintro _ ⟨x, hx, rfl⟩
      simpa [addCoord_apply, h.symm] using hB.nonneg x hx j
    · rw [← addCoord_image_compress, h1]
      exact lintegral_expWeight_ne_top c (isCompact_compress h hB.isCompact)
    · rwa [← addCoord_image_compress, h1, h1]
  rw [← addCoord_image_compress] at h3
  exact (addCoord h).injective.image_injective h3

/-- Up to a permutation of the coordinates, compression does not decrease the intercepts. -/
theorem exists_perm_intercept_compress (hB : IsAntiBlocking B) (h : i ≠ j) :
    ∃ τ : Equiv.Perm ι, ∀ k, intercept B k ≤ intercept (compress h B) (τ k) := by
  have h1 := hB.max_le_intercept_compress h
  have h2 := hB.intercept_compress_right h
  rcases le_total (intercept B i) (intercept B j) with h3 | h3
  · refine ⟨Equiv.swap i j, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simp [h2, h3]
    by_cases hk' : k = j
    · subst hk'; simpa using (le_max_right _ _).trans h1
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk', hB.intercept_compress_of_ne h hk hk']
  · refine ⟨1, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simpa using (le_max_left _ _).trans h1
    by_cases hk' : k = j
    · subst hk'; simp [h2, h3]
    · rw [Equiv.Perm.one_apply, hB.intercept_compress_of_ne h hk hk']

end Compression

end TopComb.GeometryOfNumbers
