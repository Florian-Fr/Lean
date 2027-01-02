import SphericalRips.RipsCritical

/-!
# Stationary diameters

A diameter value `D ∈ (0, π)` of `S^n` is *stationary* if some finite configuration of unit
vectors of closed diameter at most `D` carries a nonzero nonnegative equilibrium stress supported
on distinct pairs at distance exactly `D`. By Mémoli–Wang (arXiv:2609.33009v2, Prop. 4.2) these
are exactly the Clarke-critical diameter values, which govern changes of the strict Rips
filtration (their Cor. 3.19(i)).

We prove that `r*_n` (for every `n ≥ 1`) and the odd pyramid scales `r_p` on `S²` are
stationary values, realized by the critical configurations `X_*` and the regular `p`-gonal
pyramids, whose stresses are positive at every site.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-- `D ∈ (0, π)` is a stationary diameter value of `S^n` (Mémoli–Wang Prop. 4.2 form,
manuscript (MW2) and `eq:stress`): some finite labeled configuration of unit vectors with all
pairwise inner products at least `cos D` carries a nonzero equilibrium stress at `α = -cos D`.
The range condition `0 < D < π` is part of the definition, as in (MW2); without it the stress
form would also be satisfied by degenerate values such as `D = 0` (two equal labels). -/
def StationaryDiam (n : ℕ) (D : ℝ) : Prop :=
  0 < D ∧ D < π ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Eu (n + 1)), IsUnit x ∧ PairBound x (-cos D) ∧
      ∃ w, IsStress x (-cos D) w ∧ w ≠ 0

theorem StationaryDiam.pos {n : ℕ} {D : ℝ} (h : StationaryDiam n D) : 0 < D := h.1

theorem StationaryDiam.lt_pi {n : ℕ} {D : ℝ} (h : StationaryDiam n D) : D < π := h.2.1

theorem zeta_pos (n : ℕ) : 0 < zeta n := by
  unfold zeta; apply arccos_pos.mpr
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) this
  linarith

/-- `ζ_n < π` for `n ≥ 1` (`ζ_0 = π`). -/
theorem zeta_lt_pi {n : ℕ} (hn : 1 ≤ n) : zeta n < π := by
  unfold zeta; apply arccos_lt_pi.mpr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem rP_pos {p : ℕ} (hp3 : 2 < p) : 0 < rP p := by
  unfold rP; apply arccos_pos.mpr; linarith [aP_pos hp3]

theorem rP_lt_pi {p : ℕ} (hp3 : 2 < p) : rP p < π := by
  have := rP_lt_two_pi_div_three hp3; linarith [pi_pos]

theorem posStressed_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ι → ℝ} (hw : ∀ i, 0 < ∑ j, w i j) : w ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := hw i; rw [h] at this; simp at this

/-- `r*_n` is a stationary diameter of `S^n` for every `n ≥ 1`, realized by `X_*`. -/
theorem stationary_rStar (k : ℕ) : StationaryDiam (k + 1) (rStar (k + 1)) := by
  refine ⟨rStar_pos _, rStar_lt_pi (by omega), ?_⟩
  rw [cos_rStar (by omega), neg_neg]
  obtain ⟨w, hw, hdeg⟩ := crit_posStressed k
  exact ⟨Idx k, inferInstance, crit k, (crit_props k).1, (crit_pairBound k).1, w, hw,
    posStressed_ne_zero hdeg⟩

/-- Every odd pyramid scale `r_p` (`p ≥ 3`) is a stationary diameter of `S²`, realized by the
regular `p`-gonal pyramid. -/
theorem stationary_rP {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : StationaryDiam 2 (rP p) := by
  refine ⟨rP_pos hp3, rP_lt_pi hp3, ?_⟩
  rw [cos_rP hp3, neg_neg]
  obtain ⟨w, hw, hdeg⟩ := pyramid_posStressed hp hp3
  have : Nonempty (Option (Fin p)) := ⟨none⟩
  exact ⟨Option (Fin p), inferInstance, pyramid p, pyramid_unit hp3,
    pyramid_pairBound hp hp3, w, hw, posStressed_ne_zero hdeg⟩

end SphericalRips
