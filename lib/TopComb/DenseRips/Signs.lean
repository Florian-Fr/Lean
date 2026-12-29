module

public import TopComb.DenseRips.Limits
import Mathlib.Tactic.Linarith

/-!
# Planar bounds for general dense sets

In the plane the taxicab norm and the sup norm are linearly isometric.
This improves the dimension estimate at the lower endpoint.
-/

@[expose] public section
noncomputable section

open TopComb.Nerve Set Metric
open scoped ENNReal

namespace TopComb.DenseRips

private theorem sign_norm (a b : ℝ) : max |a+b| |a-b| = |a| + |b| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- **Lemma 21 of arXiv:2406.08664.** The two-dimensional sign isometry. -/
def signIsometry : Space 1 2 ≃ₗᵢ[ℝ] Space ∞ 2 where
  toFun x := WithLp.toLp ∞ ![x 0 + x 1, x 0 - x 1]
  invFun x := WithLp.toLp 1 ![(x 0 + x 1)/2, (x 0 - x 1)/2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    have hm (f : Fin 2 → ℝ) : iSup f = max (f 0) (f 1) := by
      refine le_antisymm (ciSup_le fun i => ?_) (max_le (le_ciSup (finite_range f).bddAbove _)
        (le_ciSup (finite_range f).bddAbove _))
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [PiLp.norm_eq_ciSup, hm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    exact sign_norm (x 0) (x 1)

theorem jung_taxicab : jung (Space 1 2) = 1 / 2 := by
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ ?_) (half_le_jung _)
  rintro _ (rfl | ⟨S, hS, hd, rfl⟩)
  · norm_num
  have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hd
  obtain ⟨c, hc⟩ := coordinate_center (hS.image signIsometry) (hn.image _)
  rw [signIsometry.isometry.diam_image] at hc
  rw [div_le_iff₀ hd, one_div, inv_mul_eq_div]
  refine (circumradius_le_radiusAt S (signIsometry.symm c)).trans
    (radiusAt_le (by positivity) fun x hx => ?_)
  rw [← signIsometry.isometry.dist_eq, signIsometry.apply_symm_apply, PiLp.dist_eq_iSup]
  exact ciSup_le (hc _ (mem_image_of_mem _ hx))

/-- **Corollary 22 of arXiv:2406.08664.** The planar taxicab open threshold. -/
theorem open_taxicab {Y : Set (Space 1 2)} {δ r : ℝ} (h : Covers Y δ) (hr : 2 * δ < r) :
    ContractibleSpace (Poly (vietorisRipsLt Y r)) := by
  apply open_contractible h
  rw [jung_taxicab, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
  linarith

/-- The coefficient cₚ of (3). -/
def planeCoefficient (p : ℝ≥0∞) :=
  if p = 1 ∨ p = ∞ then (2 : ℝ) else 1 / (1 - lpBound p.toReal 2)

/-- **Corollary 35 of arXiv:2406.08664.** The closed threshold in the plane. -/
theorem closed_plane {p : ℝ≥0∞} [Fact (1 ≤ p)] {Y : Set (Space p 2)} {δ r : ℝ}
    (h : Covers Y δ) (hl : LocallyFiniteSites Y) (hr : planeCoefficient p * δ ≤ r) :
    ContractibleSpace (Poly (vietorisRipsLe Y r)) := by
  refine closed_contractible h hl (le_trans ?_ hr)
  unfold planeCoefficient
  split
  · next he =>
      have hj : jung (Space p 2) = 1/2 := by
        rcases he with rfl | rfl
        · exact jung_taxicab
        · exact jung_top _
      rw [hj, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one, mul_comm]
  · next he =>
      have hp : p ≠ ∞ := fun h => he (Or.inr h)
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left h.nonneg (sub_pos.mpr (lpBound_lt_one hp 2))
        (sub_le_sub_left (jung_lp hp 2) _)

end TopComb.DenseRips
