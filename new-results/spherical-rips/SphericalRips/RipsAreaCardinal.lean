import SphericalRips.RipsAreaTiling
import SphericalRips.RipsSpecCardinal

/-!
# Theorem `thm:cardinal` for every odd `p`, given only Katz's tiling lemma

Manuscript, §`sec:s2stat`, Theorem `thm:cardinal`: *Let `p ≥ 3` be odd. The stressed support of a
stationary configuration on `S²` of positive diameter at most `r_p` has at most `p + 1` points,
and at most `p` points if the diameter is less than `r_p`. It has `p + 1` points exactly when it
is congruent to the regular `p`-gon pyramid.*

The results `card_le_of_stressedSet` (the bound) and `cardinal_eq_pyramid`,
`stressedSupport_congr_pyramid` (the equality case) derive this from the named propositions
`HasPolarPartition` and `HasPolarTiling`. Module `RipsAreaTiling` derives both from `KatzTiling`
(Katz's Lemma 3.2), which is proved as `katzTiling` (`RipsKatzProofFlower`); the unconditional
forms, e.g. `thm_cardinal_uncond` and `cardinal_eq_pyramid_uncond`, are in `RipsKatzProofUncond`.

* `card_le_of_katzTiling`, `cardinal_eq_pyramid_of_katzTiling`: the bound and the equality case
  for positively stressed sets.
* `thm_cardinal`: the theorem as stated in the manuscript, for the stressed support of a
  stationary configuration of diameter `D ∈ (0, r_p]`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-- **Theorem `thm:cardinal`, bound**, for positively stressed sets, given `KatzTiling`: at
`1/3 ≤ a ≤ a_p` there are at most `p + 1` points, and at most `p` if `a < a_p`. -/
theorem card_le_of_katzTiling (hK : KatzTiling) {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)}
    {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) :
    S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_of_stressedSet (hasPolarPartition_of_katzTiling hK) hp3 h13 ha hS

/-- **Theorem `thm:cardinal`, equality case, every odd `p ≥ 3`**, given `KatzTiling`: a
positively stressed set of `p + 1` points on `S²` at `1/3 ≤ a ≤ a_p` has `a = a_p` and is
congruent to the regular `p`-gon pyramid. -/
theorem cardinal_eq_pyramid_of_katzTiling (hK : KatzTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a)
    (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i :=
  cardinal_eq_pyramid (hasPolarTiling_of_katzTiling hK) hp hp3 h13 ha hS hcard

/-- **Theorem `thm:cardinal`** (as stated in the manuscript), given `KatzTiling`. Let `p ≥ 3` be
odd and let `w ≠ 0` be a stress on a configuration `x` of unit vectors of `S²` with all pairwise
distances at most `D`, `0 < D ≤ r_p` (a stationary configuration of diameter `D`). Its stressed
support has at most `p + 1` points, at most `p` if `D < r_p`, and it has `p + 1` points exactly
when `D = r_p` and it is congruent to the regular `p`-gon pyramid. -/
theorem thm_cardinal (hK : KatzTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {ι : Type}
    [Fintype ι] (x : ι → Eu 3) (hx : IsUnit x) {D : ℝ} (hD0 : 0 < D) (hDp : D ≤ rP p)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    (stressedSupport x w).card ≤ p + 1 ∧ (D < rP p → (stressedSupport x w).card ≤ p) ∧
      ((stressedSupport x w).card = p + 1 ↔ D = rP p ∧
        ∃ e : Option (Fin p) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
          ∀ i, L (pyramid p i) = e i) := by
  have hDπ : D < π := hDp.trans_lt (rP_lt_pi hp3)
  have hz : zeta 2 ≤ D := by
    by_contra h
    push Not at h
    exact not_stationaryDiam_of_lt_zeta hD0 h ⟨hD0, hDπ, ι, inferInstance, x, hx, hb, w, hw, hw0⟩
  have hcz : cos (zeta 2) = -1 / 3 := by
    rw [zeta, cos_arccos (by norm_num) (by norm_num)]; norm_num
  have h13 : 1 / 3 ≤ -cos D := by
    have := cos_le_cos_of_nonneg_of_le_pi (zeta_pos 2).le hDπ.le hz; linarith
  have ha : -cos D ≤ aP p := by
    have := cos_le_cos_of_nonneg_of_le_pi hD0.le (rP_lt_pi hp3).le hDp
    rw [cos_rP hp3] at this; linarith
  have hS := isStressedSet_stressedSupport x hx (by linarith) hb hw hw0
  obtain ⟨hle, hlt⟩ := card_le_of_katzTiling hK hp3 h13 ha hS
  refine ⟨hle, fun hD => hlt ?_, ⟨fun hcard => ?_, ?_⟩⟩
  · have := cos_lt_cos_of_nonneg_of_le_pi hD0.le (rP_lt_pi hp3).le hD
    rw [cos_rP hp3] at this; linarith
  · exact stressedSupport_congr_pyramid (hasPolarTiling_of_katzTiling hK) hp hp3 x hx hz hDp hb
      hw hw0 hcard
  · rintro ⟨-, e, -, -⟩
    have := Fintype.card_congr e
    rwa [Fintype.card_option, Fintype.card_fin, Fintype.card_coe, eq_comm] at this

end SphericalRips
