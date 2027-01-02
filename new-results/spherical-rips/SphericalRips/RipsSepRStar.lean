import SphericalRips.RipsSepIsol
import SphericalRips.RipsFinal
import SphericalRips.RipsUniqueBridge

/-!
# No stationary diameter just above `r*_n`, without (MW3)

Manuscript, proof of Theorem `thm:second`: "By (MW3) there is `ε_n > 0` such that no stationary
diameter lies in `(r*_n, r*_n + ε_n)` and `r*_n + ε_n < ζ_{n-1}`." This module proves that
statement without the finiteness theorem (MW3), from

* the separation and compactness of stressed sets (modules `RipsSepBound`, `RipsSepLimit`) via
  the abstract isolation lemma `no_stationary_right_of_rigid` (module `RipsSepIsol`);
* Theorem `thm:gap`, second part: every positively stressed set at `r*_n` is congruent to `X^*_d`
  (`IsStressedSet.congr_crit_of_rStar`), which is rigid (Lemma `lem:rigid`, `crit_rigid`), so the
  level `r*_n` is rigid (`rigidLevel_rStar`);
* Proposition `prop:nopentstat`: a positively stressed set of at most `d + 3` points in the band
  `(ζ_n, ζ_{n-1})` has diameter `r*_n` (`stressedSet_eq_crit`), so no stressed set at a diameter
  above `r*_n` is near `X^*_d`.

Main result: `no_stationary_right_rStar`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-- **The level `r*_n` is rigid** (`n = k + 1 ≥ 2`): every positively stressed set at diameter
`r*_n` is congruent to `X^*_d` (Theorem `thm:gap`) and hence compatible-region rigid (Lemma
`lem:rigid`). -/
theorem rigidLevel_rStar {k : ℕ} (hk : 1 ≤ k) : RigidLevel (k + 1) (rStar (k + 1)) := by
  intro S hS y hy hcompat
  have hc : cos (rStar (k + 1)) = -alphaStar (k + 1) := cos_rStar (by omega)
  rw [hc, neg_neg] at hS
  obtain ⟨e, L, hL⟩ := hS.congr_crit_of_rStar hk
  obtain ⟨i, hi⟩ := crit_rigid k (L.symm y) (by rw [LinearIsometryEquiv.norm_map]; exact hy)
    fun i => by
      have := hcompat (e i) (e i).2
      rw [← hL i, hc] at this
      rw [← LinearIsometryEquiv.inner_map_map L, LinearIsometryEquiv.apply_symm_apply]
      exact this
  have hy' : y = L (crit k i) := by rw [← hi, LinearIsometryEquiv.apply_symm_apply]
  rw [hy', hL i]
  exact (e i).2

/-- No positively stressed set at a diameter `D ∈ (r*_n, ζ_{n-1})` has as many points as `X^*_d`
(Proposition `prop:nopentstat`, second part). -/
theorem not_stressedSet_card_of_gt_rStar {k : ℕ} {S : Finset (Eu (k + 2))} {D : ℝ}
    (hS : IsStressedSet S (-cos D)) (hD1 : rStar (k + 1) < D) (hD2 : D < zeta k)
    (hcard : S.card ≤ k + 5) : False := by
  have hz := zeta_lt_rStar (n := k + 1) (by omega)
  obtain ⟨hlo, hhi⟩ := band_of_mem (n := k + 1) (by omega) (hz.trans hD1) (by simpa using hD2)
  push_cast at hlo hhi
  have hpos : 0 < -cos D := lt_trans (by positivity) hlo
  have hne : -cos D * ((k : ℝ) + 2) ≠ 1 := by
    have h2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    rw [div_lt_iff₀ h2] at hlo
    intro h; linarith
  obtain ⟨-, hα, -⟩ := stressedSet_eq_crit (k := k) hS hpos hhi hne hcard
  have hc : cos D = cos (rStar (k + 1)) := by rw [cos_rStar (by omega)]; linarith
  have hDπ : D ≤ π := hD2.le.trans (arccos_le_pi _)
  have h0 := rStar_pos (k + 1)
  have := injOn_cos ⟨by linarith, hDπ⟩ ⟨h0.le, by linarith⟩ hc
  linarith

/-- **No stationary diameter just above `r*_n`** (manuscript, proof of Theorem `thm:second`;
there from (MW3)): for `n ≥ 2` there is `ε > 0` with `r*_n + ε < ζ_{n-1}` such that no
`D ∈ (r*_n, r*_n + ε)` is a stationary diameter of `S^n`. -/
theorem no_stationary_right_rStar {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, rStar n + ε < zeta (n - 1) ∧
      ∀ D, rStar n < D → D < rStar n + ε → ¬ StationaryDiam n D := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hlt : rStar (k + 1) < zeta (k + 1 - 1) := rStar_lt_zeta_pred (by omega)
  set b := (rStar (k + 1) + zeta (k + 1 - 1)) / 2
  have hb1 : rStar (k + 1) < b := by simp only [b]; linarith
  have hb2 : b < zeta (k + 1 - 1) := by simp only [b]; linarith
  obtain ⟨ε, hε, hεb, hno⟩ := no_stationary_right_of_rigid (m := k + 1) (by omega)
    (rStar_pos _) hb1 hb2 (rigidLevel_rStar hk) ⟨1, one_pos, fun S₀ S D hS₀ hS hD1 hD2 hnear => by
      obtain ⟨e, -⟩ := hnear
      have hc := hS₀
      rw [cos_rStar (by omega), neg_neg] at hc
      obtain ⟨e₀, -, -⟩ := hc.congr_crit_of_rStar hk
      have h1 : S₀.card = k + 5 := by
        rw [← Fintype.card_coe, ← Fintype.card_congr e₀, card_idx]
      have h2 : S.card = S₀.card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe S₀, Fintype.card_congr e]
      exact not_stressedSet_card_of_gt_rStar (k := k) hS hD1 (by simpa using hD2.trans hb2)
        (by omega)⟩
  exact ⟨ε, hε, hεb.trans hb2, hno⟩

end SphericalRips
