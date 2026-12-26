module

public import TopComb.CarnotCaratheodory.Distance
import TopComb.MetricCurves.FinslerLength
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Linear changes of coordinates for Carnot–Carathéodory distances

Let `L : E ≃ E'` be a continuous linear isomorphism of normed spaces that maps the fields `V i` to
the fields `W i`, that is, `W i (L x) = L (V i x)`. Then `L` preserves the Carnot–Carathéodory
distances (`controlDistance_map`). The norms of `E` and `E'` play no role, since the length of a
path is defined by the controls.
-/

@[expose] public section

open Set MeasureTheory TopComb.LengthStructures TopComb.CarnotCaratheodory
open scoped ENNReal

namespace TopComb.BallBox

variable {E E' ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [Fintype ι] {V : ι → E → E} {W : ι → E' → E'}

/-- A linear isomorphism that maps the fields `V i` to the fields `W i` preserves the control
norms. -/
theorem controlNorm_map (L : E ≃L[ℝ] E') (h : ∀ i x, W i (L x) = L (V i x)) (x v : E) :
    controlNorm W (L x) (L v) = controlNorm V x v := by
  refine eq_of_forall_gt_iff fun r => ?_
  simp only [controlNorm_lt_iff, h, ← map_smul, ← map_sum, L.injective.eq_iff]

private theorem controlDistance_map_le (L : E ≃L[ℝ] E') (h : ∀ i x, W i (L x) = L (V i x))
    (x y : E) : controlDistance W univ ⟨L x, mem_univ _⟩ ⟨L y, mem_univ _⟩ ≤
      controlDistance V univ ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩ := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, a, b, hγ, -, hx, hy, hlen⟩ := pathEDist_finslerOn_lt_iff.1 hr
  refine pathEDist_finslerOn_lt_iff.2 ⟨fun t => L (γ t), a, b, hγ.clm_comp (L : E →L[ℝ] E'),
    fun t _ => mem_univ _, congrArg L hx, congrArg L hy, lt_of_eq_of_lt ?_ hlen⟩
  refine lintegral_congr fun t => ?_
  have h1 : deriv (fun t => L (γ t)) t = L (deriv γ t) := by
    have h2 := L.comp_fderiv (f := γ) (x := t)
    rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun h2 1
  rw [h1, controlNorm_map L h]

/-- **Linear changes of coordinates.** A linear isomorphism that maps the fields `V i` to the fields
`W i` preserves the Carnot–Carathéodory distances. -/
theorem controlDistance_map (L : E ≃L[ℝ] E') (h : ∀ i x, W i (L x) = L (V i x)) (x y : E) :
    controlDistance W univ ⟨L x, mem_univ _⟩ ⟨L y, mem_univ _⟩ =
      controlDistance V univ ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩ := by
  refine (controlDistance_map_le L h x y).antisymm ?_
  have h1 := controlDistance_map_le (V := W) (W := V) L.symm (fun i z => by
    rw [L.eq_symm_apply, ← h, L.apply_symm_apply]) (L x) (L y)
  simpa only [L.symm_apply_apply] using h1

end TopComb.BallBox
