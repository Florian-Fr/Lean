module

public import GHSpheres.KatzComparison
public import GHSpheres.KatzMove
public import GHSpheres.ScaleConventions

@[expose] public section

/-!
# The two Rips conventions in the interval of Remark 5.7

For a closed simplex, the points within the strict bound of every vertex
form a contractible Rips subcomplex. A perturbation at one vertex produces
a cone over any finite subset. On the subdivision these subcomplexes carry
a homotopy inverse to the inclusion of the strict complex.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb TopComb.Rips AbstractSimplicialComplex Finset
open scoped RealInnerProductSpace ContinuousMap Classical

local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {r : ℝ} (hr : r < Real.pi) (h0 : 0 < r)

/-- The strict Rips complex of the two-sphere at radius `r`. -/
abbrev strictVR := FlagComplex.complex (strictGraph 2 hr.le) (strictGraph_refl 2 h0 hr.le)

/-- The inclusion on vertices of the strict complex into the closed complex. -/
theorem strict_le : strictVR hr h0 ≤ vr (whole 2) hr h0.le :=
  flag_le _ _ (fun _ _ he => le_of_lt he)

include hr h0 in
theorem angle_lt_iff (x y : S 2) :
    θ x y < r ↔ Real.cos r < ⟪x.val, y.val⟫ := by
  rw [angle_formula, ← Real.arccos_cos h0.le hr.le]
  rw [Real.cos_arccos (Real.neg_one_le_cos r) (Real.cos_le_one r)]
  refine ⟨fun h => lt_of_not_ge fun he => h.not_ge (Real.arccos_le_arccos he), fun h => ?_⟩
  apply Real.arccos_lt_arccos (Real.neg_one_le_cos r) h
  exact (le_abs_self _).trans (by simpa using abs_real_inner_le_norm x.val y.val)

include hr h0 in
theorem angle_le_iff (x y : S 2) :
    θ x y ≤ r ↔ Real.cos r ≤ ⟪x.val, y.val⟫ := by
  rw [angle_formula, ← Real.arccos_cos h0.le hr.le]
  rw [Real.cos_arccos (Real.neg_one_le_cos r) (Real.cos_le_one r)]
  refine ⟨fun h => le_of_not_gt fun he => h.not_gt ?_, Real.arccos_le_arccos⟩
  apply Real.arccos_lt_arccos _ he (Real.cos_le_one r)
  exact (abs_le.mp (show |⟪x.val, y.val⟫| ≤ 1 by
    simpa using abs_real_inner_le_norm x.val y.val)).1

/-- The strict common neighbors of every closed face admit finite cones. -/
theorem strict_cones (hq : 1 / 3 < -Real.cos r) (hb : -Real.cos r < cutoff)
    (s : Finset (S 2)) (hs : s ∈ vr (whole 2) hr h0.le) : Cones (strictGraph 2 hr.le) s := by
  intro B hB
  have hunit : ∀ t ∈ s.image Subtype.val, ‖t‖ = 1 := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht
    exact Rips.unit u
  have hd : ∀ t ∈ s.image Subtype.val, ∀ u ∈ s.image Subtype.val,
      - -Real.cos r ≤ ⟪t, u⟫ := by
    intro t ht u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    rw [neg_neg]
    exact (angle_le_iff hr h0 x y).mp (hs.2 _ hx _ hy)
  obtain ⟨t, ht, hf⟩ := perturb_vertex hq hb (hs.1.image Subtype.val) hunit hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  have hnear : ∀ y ∈ B.image Subtype.val, - -Real.cos r < ⟪x.val, y⟫ := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    rw [neg_neg, real_inner_comm]
    exact (angle_lt_iff hr h0 u x).mp (hB hu x hx)
  obtain ⟨z, _, hnorm, hz, hz'⟩ := hf Set.univ Filter.univ_mem _ hnear
  let v : S 2 := ⟨z, by simpa using hnorm⟩
  simp only [neg_neg] at hz hz'
  exact ⟨v, fun y hy => (angle_lt_iff hr h0 v y).mpr (hz _ (mem_image_of_mem _ hy)),
    fun y hy => (angle_lt_iff hr h0 v y).mpr (hz' _ (mem_image_of_mem _ hy))⟩

/-- Throughout the interval of Remark 5.7 of arXiv:2301.00246 the inclusion
from strict to closed Rips complexes is a homotopy equivalence. -/
theorem strict_equivalence (hl : Real.arccos (-1 / 3) < r) (hu : r < Real.arccos (-cutoff)) :
    ∃ e : (strictVR hr h0).Realization ≃ₕ (vr (whole 2) hr h0.le).Realization,
      ∀ x, e x = realizationMap (strict_le hr h0) x := by
  rw [← Real.arccos_cos h0.le hr.le] at hl hu
  have hq : Real.cos r < -1 / 3 := lt_of_not_ge fun he => hl.not_ge (Real.arccos_le_arccos he)
  have hb : -cutoff < Real.cos r := lt_of_not_ge fun he => hu.not_ge (Real.arccos_le_arccos he)
  exact flag_equivalence (strictGraph_refl 2 h0 hr.le) (Rips.refl (whole 2) hr h0.le)
    (fun _ _ he => le_of_lt he) (strict_cones hr h0 (by linarith) (by linarith))

end GHSpheres.Katz
