module

public import TopComb.Polytope.Cube

/-!
# Two models of the cube

The cube `TopComb.Polytope.cube n` is `[-1, 1]ⁿ`, and in the theory of point configurations the
cube is `[0, 1]ⁿ`, given as `Set.Icc 0 1`.

* `TopComb.Polytope.image_Icc_zero_one`: the map `x ↦ 2 x - 1` maps `[0, 1]ⁿ` onto `[-1, 1]ⁿ`.
-/

public section

open Set

namespace TopComb.Polytope

/-- The map `x ↦ 2 x - 1` maps the cube `[0, 1]ⁿ` onto the cube `[-1, 1]ⁿ`. -/
theorem image_Icc_zero_one (n : ℕ) :
    (fun x : Fin n → ℝ => (2 : ℝ) • x - 1) '' Icc 0 1 = cube n := by
  rw [cube_eq_Icc]
  ext y
  simp only [mem_image, mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h0 i <;> have := h1 i <;>
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply,
        smul_eq_mul] at * <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨(2 : ℝ)⁻¹ • (y + 1), ⟨fun i => ?_, fun i => ?_⟩, by simp⟩ <;> have := h0 i <;>
      have := h1 i <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply,
        smul_eq_mul] at * <;> linarith

end TopComb.Polytope
