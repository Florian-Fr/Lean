module

public import Trapezoid.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Analysis.Normed.Module.Ball.Action

@[expose] public section

/-! # The configuration sphere in the test-map domain -/

noncomputable section
namespace Trapezoid
open Set Topology

/-- Split the `2d+1` coordinates into time and the two `d`-dimensional configurations. -/
private def parameterCoordinates (d : ℕ) : E (2 * d + 1) ≃L[ℝ] Parameters d := by
  rw [show 2 * d + 1 = 1 + (d + d) by omega]
  exact EuclideanSpace.finAddEquivProd.trans <|
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).prodCongr
      (EuclideanSpace.finAddEquivProd (n := d) (m := d))

/-- A small affine copy of the round sphere around `(1/2,0,e₁)` lies in
`(0,1) × F₂(ℝᵈ)`. In particular its antipodal pairs are distinct configurations. -/
theorem exists_parameterSphere {d : ℕ} (hd : 0 < d) :
    ∃ h : Metric.sphere (0 : E (2 * d + 1)) 1 → Parameters d, IsEmbedding h ∧
      ∀ u, (h u).1 ∈ Ioo (0 : ℝ) 1 ∧ (h u).2.1 ≠ (h u).2.2 := by
  let i : Fin d := ⟨0, hd⟩
  let e : E d := EuclideanSpace.single i 1
  have en : e ≠ 0 := by
    intro eq
    have coord := congrArg (fun v : E d => v i) eq
    simp [e] at coord
  let c : Parameters d := (1/2, 0, e)
  let X : Set (Parameters d) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ≠ p.2.2}
  have openX : IsOpen X :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_ne_fun continuous_snd.fst continuous_snd.snd)
  have center : c ∈ X := ⟨by constructor <;> norm_num [c], en.symm⟩
  obtain ⟨r, hr, inside⟩ := Metric.isOpen_iff.mp openX c center
  let L := (parameterCoordinates d).toContinuousLinearMap
  let a := r / (‖L‖ + 1)
  have ap : 0 < a := div_pos hr (by positivity)
  have radius : a * ‖L‖ < r := by
    have eq : a * (‖L‖ + 1) = r := div_mul_cancel₀ _ (by positivity)
    linarith
  let H : E (2 * d + 1) ≃ₜ Parameters d :=
    (parameterCoordinates d).toHomeomorph.trans <|
      (Homeomorph.smulOfNeZero a ap.ne').trans (Homeomorph.addLeft c)
  refine ⟨fun u => H u.val, H.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  intro u
  apply inside
  have unit : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  have bound := L.le_opNorm u.val
  rw [unit, mul_one] at bound
  change dist (c + a • L u.val) c < r
  rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ap]
  exact (mul_le_mul_of_nonneg_left bound ap.le).trans_lt radius

end Trapezoid
