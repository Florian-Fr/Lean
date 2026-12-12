module

public import Youden.CoverUnordered

@[expose] public section

/-! # Affine general position and the origin in the linear-separation count -/

noncomputable section
namespace Youden.Cover

/-- A point at the origin lies on every homogeneous hyperplane, ruling out
strict homogeneous separation for every labeling. -/
theorem not_strictSeparation_of_origin {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : Fin n → E} {i : Fin n} (hi : x i = 0) (A : Finset (Fin n)) :
    ¬ StrictSeparation (fun j => Module.Dual.eval ℝ E (x j)) A := by
  rintro ⟨u,hp,hn⟩
  by_cases h : i ∈ A
  · simpa only [Module.Dual.eval_apply,hi,map_zero,LinearMap.zero_apply,lt_self_iff_false] using hp i h
  · simpa only [Module.Dual.eval_apply,hi,map_zero,LinearMap.zero_apply,lt_self_iff_false] using hn i h

/-- One point at the origin in the real line is in affine general position.
Its number of unordered strict linear separations is zero; the one-dimensional
linear formula would give the single binomial coefficient `0.choose 0 = 1`. -/
theorem singleton_origin_has_no_linear_cuts :
    AffineGeneralPosition (fun _ : Fin 1 => (0 : ℝ)) ∧
      (unorderedCuts 1 0 (StrictSeparation (fun _ => Module.Dual.eval ℝ ℝ 0))).card = 0 := by
  constructor
  · intro m e _
    let : Subsingleton (Fin m) := ⟨fun a b => e.injective (Subsingleton.elim (e a) (e b))⟩
    exact affineIndependent_of_subsingleton ℝ _
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    exact not_strictSeparation_of_origin (x := fun _ : Fin 1 => (0 : ℝ)) (i := 0) rfl A
      (mem_unorderedCuts.mp hA).2

end Youden.Cover
