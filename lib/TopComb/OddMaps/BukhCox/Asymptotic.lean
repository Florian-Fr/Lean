module

public import TopComb.OddMaps.BukhCox.MUB
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Bukh–Cox codes in every sufficiently large dimension

The Gram construction of Lemma 16 of arXiv:1803.02949 gives codes when `d + k` is divisible
by the matrix size `n`. Orthogonal padding fills the other dimensions. The rounding remainder
is bounded, so the resulting coherence has leading term `(n / lam) / d`. The error function
in the projective-code statement tends to zero, and its values in finitely many dimensions
use the convention `arccos 1 = 0`.

This is the monotonicity in `d` used in Section 3 and Theorem 21 of arXiv:1803.02949.
-/

noncomputable section

open Filter Topology

namespace TopComb.OddMaps.BukhCox

private theorem quotient_div_tendsto (n k : ℕ) (hn : 0 < n) :
    Tendsto (fun d : ℕ => (((d + k) / n : ℕ) : ℝ) / (d : ℝ)) atTop
      (𝓝 (1 / (n : ℝ))) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hrem : Tendsto (fun d : ℕ => (((d + k) % n : ℕ) : ℝ) / (d : ℝ))
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun d => Nat.cast_nonneg _)
      (Eventually.of_forall fun d =>
        (Nat.cast_le (α := ℝ)).mpr (Nat.mod_lt (d + k) hn).le)
      tendsto_natCast_atTop_atTop
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).sub hrem)).div_const (n : ℝ)
  simp only [sub_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have he : (n : ℝ) * (((d + k) / n : ℕ) : ℝ) + (((d + k) % n : ℕ) : ℝ) =
      (d : ℝ) + k := by
    exact_mod_cast Nat.div_add_mod (d + k) n
  field_simp
  nlinarith

private theorem scaled_coherence_tendsto (n k : ℕ) (hn : 0 < n) (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun d : ℕ => (d : ℝ) / (((((d + k) / n : ℕ) : ℝ) * lam) - 1))
      atTop (𝓝 ((n : ℝ) / lam)) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hlim := ((quotient_div_tendsto n k hn).mul_const lam).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq : 1 / (n : ℝ) * lam - 0 = lam / n := by ring
  rw [heq] at hlim
  have hden : Tendsto
      (fun d : ℕ => ((((d + k) / n : ℕ) : ℝ) * lam - 1) / (d : ℝ))
      atTop (𝓝 (lam / n)) := by
    convert hlim using 1
    funext d
    ring
  simpa only [inv_div] using hden.inv₀ (div_ne_zero hlam.ne' hnR)

private theorem quotient_tendsto_atTop (n k : ℕ) (hn : 0 < n) :
    Tendsto (fun d : ℕ => (d + k) / n) atTop atTop := by
  have h : Tendsto (fun d : ℕ => d / n) atTop atTop :=
    le_of_eq (map_div_atTop_eq_nat n hn)
  exact h.comp (tendsto_add_atTop_nat k)

/-- The coherence obtained by rounding down to a dimension of the construction in Lemma 16
of arXiv:1803.02949. -/
def quotientCoherence (n k : ℕ) (lam : ℝ) (d : ℕ) : ℝ :=
  1 / (((((d + k) / n : ℕ) : ℝ) * lam) - 1)

/-- Rounding to the preceding admissible dimension preserves the leading coefficient in the
asymptotic bound of Section 3 of arXiv:1803.02949. -/
theorem tendsto_mul_quotientCoherence (n k : ℕ) (hn : 0 < n) (lam : ℝ)
    (hlam : 0 < lam) :
    Tendsto (fun d : ℕ => (d : ℝ) * quotientCoherence n k lam d)
      atTop (𝓝 ((n : ℝ) / lam)) := by
  simpa only [quotientCoherence, mul_one_div] using
    scaled_coherence_tendsto n k hn lam hlam

/-- Orthogonal padding extends the arithmetic progression of codes in Lemma 16 of
arXiv:1803.02949 to every sufficiently large dimension. -/
theorem eventually_hasCode_of_arithmetic_progression {n k : ℕ} {lam : ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hfamily : ∀ b : ℕ, 0 < b → 1 < (b : ℝ) * lam → k ≤ n * b →
      HasCode (n * b - k) (n * b) (1 / ((b : ℝ) * lam - 1))) :
    ∀ᶠ d : ℕ in atTop, HasCode d (d + k) (quotientCoherence n k lam d) := by
  have hbtop := quotient_tendsto_atTop n k hn
  have hbR : Tendsto (fun d : ℕ => (((d + k) / n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hbtop
  have hbl : ∀ᶠ d : ℕ in atTop, 1 < (((d + k) / n : ℕ) : ℝ) * lam :=
    (hbR.atTop_mul_const hlam).eventually (eventually_gt_atTop 1)
  filter_upwards [eventually_ge_atTop n, hbtop.eventually (eventually_gt_atTop 0), hbl]
    with d hd hb hbl
  have hmod := Nat.mod_lt (d + k) hn
  have hid := Nat.div_add_mod (d + k) n
  have hkb : k ≤ n * ((d + k) / n) := by omega
  have hdim : n * ((d + k) / n) - k + (d + k) % n = d := by omega
  have hcard : n * ((d + k) / n) + (d + k) % n = d + k := hid
  have h := (hfamily ((d + k) / n) hb hbl hkb).pad
    (le_of_lt (one_div_pos.mpr (sub_pos.mpr hbl))) ((d + k) % n)
  simpa only [hdim, hcard, quotientCoherence] using h

/-- A code family with coherence asymptotic to `c / d` gives a projective bound with a
vanishing error function. This is the form used for Theorem 6 of arXiv:2106.14677. -/
theorem exists_projective_asymptotic_of_eventually_hasCode {k : ℕ} {c : ℝ} (hc : 0 < c)
    (mu : ℕ → ℝ) (hlim : Tendsto (fun d : ℕ => (d : ℝ) * mu d) atTop (𝓝 c))
    (hcode : ∀ᶠ d : ℕ in atTop, HasCode d (d + k) (mu d)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d →
      Real.arccos ((1 + err d) * c / d) ≤ projCode (d - 1) (d + k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcode.and (eventually_ge_atTop 2))
  let err : ℕ → ℝ := fun d =>
    if N ≤ d then (d : ℝ) * mu d / c - 1 else (d : ℝ) / c - 1
  refine ⟨err, ?_, ?_⟩
  · have h := (hlim.div_const c).sub_const 1
    simp only [div_self hc.ne', sub_self] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop N] with d hd
    simp only [err, ite_eq_left hd]
  · intro d hd
    have hdR : (d : ℝ) ≠ 0 := by positivity
    by_cases hNd : N ≤ d
    · have hf := hN d hNd
      have he : (1 + err d) * c / d = mu d := by
        simp only [err, ite_eq_left hNd]
        field_simp
        ring
      rw [he]
      exact hf.1.arccos_le_projCode (by omega) (by omega)
    · have he : (1 + err d) * c / d = 1 := by
        simp only [err, ite_eq_right hNd]
        field_simp
        ring
      rw [he, Real.arccos_one]
      exact projCode_nonneg _ _

/-- The arithmetic progression of the Bukh–Cox construction yields the leading constant
`n / lam` in every dimension, by Section 3 of arXiv:1803.02949. -/
theorem exists_projective_asymptotic_of_arithmetic_progression {n k : ℕ} {lam : ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hfamily : ∀ b : ℕ, 0 < b → 1 < (b : ℝ) * lam → k ≤ n * b →
      HasCode (n * b - k) (n * b) (1 / ((b : ℝ) * lam - 1))) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d →
      Real.arccos ((1 + err d) * ((n : ℝ) / lam) / d) ≤
        projCode (d - 1) (d + k) := by
  exact exists_projective_asymptotic_of_eventually_hasCode (by positivity)
    (quotientCoherence n k lam) (tendsto_mul_quotientCoherence n k hn lam hlam)
    (eventually_hasCode_of_arithmetic_progression hn hlam hfamily)

/-- A real unit-diagonal matrix with bounded entries and a positive-semidefinite spectral
difference gives projective codes with leading constant `n / lam`. This combines Lemma 16
with the monotonicity in `d` used in Section 3 of arXiv:1803.02949. -/
theorem exists_projective_asymptotic_of_psd_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (C : Matrix ι ι ℝ) (lam : ℝ) {k : ℕ}
    (hdiag : ∀ i, C i i = 1) (hbound : ∀ i j, |C i j| ≤ 1)
    (hgap : (lam • 1 - C).PosSemidef)
    (hker : k ≤ Module.finrank ℝ (LinearMap.ker (lam • 1 - C).mulVecLin)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d →
      Real.arccos ((1 + err d) * ((Fintype.card ι : ℝ) / lam) / d) ≤
        projCode (d - 1) (d + k) := by
  have hlam : 0 < lam := zero_lt_one.trans_le (one_le_of_psd_gap C lam hdiag hgap)
  exact exists_projective_asymptotic_of_arithmetic_progression Fintype.card_pos hlam
    (fun b hb hbl hkb => hasCode_sub_of_psd_gap C lam hdiag hbound hgap hker hb hbl hkb)

/-- A family of `ℓ` real mutually unbiased bases in `ℝ^k` gives the asymptotic
coefficient `kℓ / (√k(ℓ - 1) + 1)`, by Lemma 20 and Section 3 of arXiv:1803.02949. -/
theorem exists_projective_asymptotic_of_mutuallyUnbiased {k ℓ : ℕ}
    (B : Fin ℓ → OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (hk : 0 < k) (hℓ : 0 < ℓ) (hB : IsMutuallyUnbiased B) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d →
      Real.arccos ((1 + err d) * (((k : ℝ) * ℓ) / mubEigenvalue k ℓ) / d) ≤
        projCode (d - 1) (d + k) := by
  let : Nonempty (Fin ℓ × Fin k) := ⟨(⟨0, hℓ⟩, ⟨0, hk⟩)⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm (ℓ : ℝ) (k : ℝ)]
    using exists_projective_asymptotic_of_psd_gap (mubMatrix B) (mubEigenvalue k ℓ)
      (mubMatrix_diag B) (mubMatrix_abs_le_one B hk hB) (mubMatrix_gap_posSemidef B hℓ)
      (mubMatrix_kernel_finrank B hℓ)

end TopComb.OddMaps.BukhCox
