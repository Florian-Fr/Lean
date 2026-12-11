module

public import TopComb.Cohomology.LieGroups.LineRotation
import all TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.Projective.LineProjection

public section

/-!
# Line rotations and the sphere

Evaluation of the line rotation at a unit vector. Away from that vector
each point of the sphere occurs exactly once, and its projective line is
the span of the difference of the two vectors.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/LineRotationSphere.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open Projectivization TauCeti
open scoped InnerProductSpace LinearAlgebra.Projectivization
variable {n : ℕ}

private theorem displacement (x : ComplexEuclidean n) (z : Circle) (L : ComplexLines n) :
    operator z L x - x = ((z:ℂ)-1) • L.submodule.starProjection x := by
  simp [operator,sub_smul]
  abel

private theorem line_of_image {x y : ComplexEuclidean n} (hy : y≠x) (z : Circle) (L : ComplexLines n)
    (h : operator z L x=y) : L = mk ℂ (y-x) (sub_ne_zero.mpr hy) := by
  apply Projectivization.submodule_injective
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [submodule_mk,Submodule.span_singleton_le_iff_mem,←h,displacement]
    exact L.submodule.smul_mem _ (L.submodule.starProjection_apply_mem _)
  · rw [finrank_submodule,finrank_submodule]

/-- Each sphere point other than the basepoint has one preimage under unitary
line rotation. This holds on any sphere centered at zero. -/
theorem unique_line_rotation (x y : ComplexEuclidean n) (hn : ‖y‖=‖x‖) (hy : y≠x) :
    ∃! w : Circle × ComplexLines n, operator w.1 w.2 x=y := by
  let v := y-x
  have hv : v≠0 := sub_ne_zero.mpr hy
  let L := mk ℂ v hv
  let P := L.submodule.starProjection
  have mem : v ∈ L.submodule := Submodule.mem_span_singleton_self v
  have Pv : P v=v := L.submodule.starProjection_eq_self_iff.mpr mem
  have Py : P y = P x + v := by rw [show y=x+v by dsimp [v]; abel,map_add,Pv]
  have normP : ‖P y‖=‖P x‖ := by
    have hx := L.submodule.norm_sq_eq_add_norm_sq_starProjection x
    have hy' := L.submodule.norm_sq_eq_add_norm_sq_starProjection y
    rw [L.submodule.starProjection_orthogonal_val] at hx hy'
    change ‖x‖^2=‖P x‖^2+‖x-P x‖^2 at hx
    change ‖y‖^2=‖P y‖^2+‖y-P y‖^2 at hy'
    have perp : y-P y=x-P x := by rw [Py]; dsimp [v]; abel
    rw [hn,perp] at hy'
    nlinarith [norm_nonneg (P x),norm_nonneg (P y)]
  have hpx : P x≠0 := by
    intro hx
    have he : P y=0 := norm_eq_zero.mp (by rw [normP,hx,norm_zero])
    rw [Py,hx,zero_add] at he
    exact hv he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show P x ∈ ℂ ∙ v from L.submodule.starProjection_apply_mem x)
  have hc0 : c≠0 := by intro hz; rw [hz,zero_smul] at hc; exact hpx hc.symm
  have hcy : (c+1) • v = P y := by rw [add_smul,one_smul,hc,Py]
  let z := (c+1)/c
  have hz : z • P x = P y := by rw [←hc,smul_smul,div_mul_cancel₀ _ hc0,hcy]
  have hz1 : ‖z‖=1 := by
    have hnorm := congrArg norm hz
    rw [norm_smul,normP] at hnorm
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hpx)) (hnorm.trans (one_mul _).symm)
  let phase : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz1⟩
  have hits : operator phase L x=y := by
    change z • P x + (x-P x)=y
    rw [hz,Py]
    dsimp [v]; abel
  refine ⟨(phase,L),hits,?_⟩
  rintro ⟨w,K⟩ hk
  obtain rfl : K=L := line_of_image hy _ _ hk
  refine Prod.ext (x := (w,L)) (y := (phase,L)) ?_ rfl
  apply Circle.ext
  apply smul_left_injective ℂ hpx
  change (w:ℂ) • P x + (x-P x) = y at hk
  exact add_right_cancel (hk.trans hits.symm)

/-- Evaluation preserves the sphere containing the basepoint. -/
theorem norm_operator (z : Circle) (L : ComplexLines n) (x : ComplexEuclidean n) :
    ‖operator z L x‖ = ‖x‖ := by
  let P := L.submodule.starProjection
  have ha : (z:ℂ) • P x ∈ L.submodule := L.submodule.smul_mem _ (L.submodule.starProjection_apply_mem x)
  have hb := L.submodule.sub_starProjection_mem_orthogonal x
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((L.submodule.mem_orthogonal _).mp hb _ ha)
  have hx := L.submodule.norm_sq_eq_add_norm_sq_starProjection x
  rw [L.submodule.starProjection_orthogonal_val] at hx
  rw [norm_smul,Circle.norm_coe,one_mul] at hp
  change ‖(z:ℂ) • P x+(x-P x)‖=‖x‖
  nlinarith [norm_nonneg x,norm_nonneg ((z:ℂ) • P x + (x-P x))]

end TopComb.Geometry.LineRotation
