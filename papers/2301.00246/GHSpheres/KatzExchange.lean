module

public import GHSpheres.KatzTetra

@[expose] public section

/-!
# Exchanging a vertex in a tetrahedron about the origin

For Remark 5.7 of arXiv:2301.00246, every extra vertex in a simplex containing a
tetrahedron about zero belongs to such a tetrahedron itself. Subtract its coordinates
from a multiple of the positive dependence on the original vertices. At the least
multiple giving nonnegative coefficients, some original vertex drops out.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped Classical RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Any point in three-space can replace some vertex while retaining zero in the hull. -/
theorem exchange {T : Finset E} (hu : ∀ x ∈ T, ‖x‖ = 1)
    (hp : ∀ x ∈ T, ∀ y ∈ T, -1 / 2 < ⟪x, y⟫)
    (hz : (0 : E) ∈ convexHull ℝ (T : Set E)) (hc : T.card = 4)
    (x : E) (hx : x ∉ T) :
    ∃ a ∈ T, (0 : E) ∈ convexHull ℝ (↑(insert x (T.erase a)) : Set E) := by
  have hi := tetra_independent hu hp hz hc
  have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hc])
  have hr : Set.range ((↑) : T → E) = (T : Set E) := by ext; simp
  rw [hr] at htop
  have hsp : x ∈ Submodule.span ℝ (T : Set E) :=
    affineSpan_subset_span (show x ∈ affineSpan ℝ (T : Set E) by rw [htop]; trivial)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hsp
  obtain ⟨w, hw, -, he⟩ := tetra_weights hu hp hz hc
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image (fun y => f y / w y)
    (card_pos.mp (by omega))
  let bound := f a / w a
  let c : E → ℝ := fun y => if y = x then 1 else bound * w y - f y
  have hcx : c x = 1 := ite_eq_left rfl
  have hct (y : E) (hy : y ∈ T) : c y = bound * w y - f y :=
    ite_eq_right (ne_of_mem_of_not_mem hy hx)
  have hca : c a = 0 := by
    rw [hct a ha, div_mul_cancel₀ _ (hw a ha).ne', sub_self]
  have hpos (y : E) (hy : y ∈ T.erase a) : 0 ≤ c y := by
    have h := mem_of_mem_erase hy
    rw [hct y h]
    exact sub_nonneg.mpr ((div_le_iff₀ (hw y h)).mp (hmax y h))
  have hxt : x ∉ T.erase a := fun h => hx (mem_of_mem_erase h)
  have hnonneg (y : E) (hy : y ∈ insert x (T.erase a)) : 0 ≤ c y := by
    rcases mem_insert.mp hy with rfl | h
    · exact hcx.symm ▸ zero_le_one
    exact hpos y h
  have hsum : 0 < ∑ y ∈ insert x (T.erase a), c y := by
    rw [sum_insert hxt, hcx]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg hpos)
  have hvec : ∑ y ∈ T, c y • y = -x := by
    calc
      _ = ∑ y ∈ T, (bound * w y - f y) • y :=
        sum_congr rfl fun y hy => by rw [hct y hy]
      _ = -x := by
        simp only [sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum, he, hf,
          smul_zero, zero_sub]
  refine ⟨a, ha, ?_⟩
  have h := centerMass_mem_convexHull _ hnonneg hsum
    (s := (↑(insert x (T.erase a)) : Set E)) (z := id) (fun _ hy => hy)
  simpa only [centerMass, id_eq, sum_insert hxt, hcx, one_smul,
    sum_erase T (f := fun y => c y • y) (a := a) (by rw [hca, zero_smul]), hvec, add_neg_cancel,
    smul_zero] using h

end GHSpheres.Katz
