module

public import Trapezoid.RegularDimension
public import Trapezoid.RegularObstruction
public import Trapezoid.Hopf
public import Trapezoid.HurwitzRadon
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-! # Sharp small-dimensional examples of regular maps from Section 3 -/

noncomputable section
namespace Trapezoid
open TopComb.Examples

variable {d n k : ℕ}

/-- The real moment curve, with coordinates 1,t,…,tᵏ⁻¹. -/
def momentCurve (k : ℕ) (x : E 1) : E k := WithLp.toLp 2 (fun j => (x 0) ^ (j : ℕ))

theorem momentCurve_regular (k : ℕ) : IsKRegular k (momentCurve k) := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (PiLp.continuous_apply 2 _ 0).pow j.val), ?_⟩
  intro x hx
  have hi : Function.Injective (fun i => x i 0) := by
    intro i j h
    apply hx
    ext v
    simpa only [Subsingleton.elim v (0 : Fin 1)] using h
  apply Fintype.linearIndependent_iff.mpr
  intro w zero i
  apply congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi (v := w) ?_) i
  intro j
  simpa [momentCurve, Function.comp_def] using congrArg (EuclideanSpace.proj j) zero

/-- A k-regular map on a positive-dimensional Euclidean space needs at least k
coordinates, since its source contains k distinct points. -/
theorem IsKRegular.le_target {f : E d → E n} (h : IsKRegular k f) (hd : 0 < d) : k ≤ n := by
  let j : Fin d := ⟨0, hd⟩
  let x (i : Fin k) := EuclideanSpace.single j (i.val : ℝ)
  have inj : Function.Injective x := by
    intro a b eq
    have hval : (a.val : ℝ) = (b.val : ℝ) := by
      simpa [x, PiLp.single_apply] using congrArg (fun v : E d => v j) eq
    exact Fin.ext (by exact_mod_cast hval)
  simpa using (h.2 x inj).fintype_card_le_finrank

/-- The moment curve attains the optimal target dimension for the real line. -/
theorem regularDimension_line (k : ℕ) : regularDimension 1 k = k := by
  obtain ⟨_, h⟩ := exists_at_regularDimension 1 k
  exact le_antisymm (regularDimension_le (momentCurve_regular k)) (h.le_target (by decide))

private theorem le_of_continuous_injective {f : E d → E n} (hc : Continuous f)
    (hi : Function.Injective f) : d ≤ n := by
  by_contra! h
  obtain ⟨L, hL⟩ := exists_euclidean_inclusion (show n+1 ≤ d by omega)
  let F : C(Sphere n, E n) := ⟨fun z => f (L z.val) - f (L (-z.val)),
    (hc.comp (L.continuous_of_finiteDimensional.comp continuous_subtype_val)).sub
      (hc.comp (L.continuous_of_finiteDimensional.comp continuous_subtype_val.neg))⟩
  obtain ⟨z, hz⟩ := oddSphere_zero F (fun z => by simp [F])
  have eq : z.val = -z.val := hL (hi (sub_eq_zero.mp hz))
  exact (projectiveDoubleCover n).free z (Subtype.ext eq.symm)

/-- The inclusion of an affine d-plane at height one is 2-regular. -/
theorem exists_twoRegular (d : ℕ) : ∃ f : E d → E (d+1), IsKRegular 2 f := by
  apply (lemma10 (by decide : 1 ≤ 2) (Nat.succ_pos d)).mpr
  refine ⟨id, continuous_id, fun x hx => ?_⟩
  have eq : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  exact eq ▸ affineIndependent_of_ne ℝ (hx.ne (by decide : (0 : Fin 2) ≠ 1))

/-- The optimal dimension for 2-regular maps from ℝᵈ. -/
theorem regularDimension_two (hd : 0 < d) : regularDimension d 2 = d+1 := by
  obtain ⟨_, upper⟩ := exists_twoRegular d
  refine le_antisymm (regularDimension_le upper) ?_
  obtain ⟨f, hf⟩ := exists_at_regularDimension d 2
  have bound := hf.le_target hd
  obtain ⟨g, hg⟩ := (lemma10 (by decide : 1 ≤ 2) (show 1 ≤ regularDimension d 2 by omega)).mp ⟨f,hf⟩
  have dim := le_of_continuous_injective hg.1 hg.injective_one
  omega

/-- An embedded d-sphere patch consists of affinely independent triples of
points. Homogenization therefore gives a 3-regular map into ℝᵈ⁺². -/
theorem exists_threeRegular (d : ℕ) : ∃ f : E d → E (d+2), IsKRegular 3 f := by
  have : Fact (Module.finrank ℝ (E (d+1)) = d+1) := ⟨by simp [E]⟩
  let e := stereographic' d (TopComb.sphere_nonempty d).some
  have target : e.target = Set.univ := stereographic'_target _
  have cont : Continuous e.symm := continuousOn_univ.mp (target ▸ e.continuousOn_symm)
  have inj : Function.Injective e.symm := fun _ _ h => e.symm.injOn (by simp [target]) (by simp [target]) h
  apply (lemma10 (by decide : 1 ≤ 3) (by omega : 1 ≤ d+2)).mpr
  refine ⟨fun x => (e.symm x).val, continuous_subtype_val.comp cont, ?_⟩
  intro x hx
  have cosp : EuclideanGeometry.Cospherical (Metric.sphere (0 : E (d+1)) 1) := ⟨0, 1, fun _ h => h⟩
  exact cosp.affineIndependent (Set.range_subset_iff.mpr fun i => (e.symm (x i)).property)
    (Subtype.val_injective.comp (inj.comp hx))

private theorem not_affRegular_two_self (hd : 0 < d) {f : E d → E d} (h : IsAffRegular 2 f) : False := by
  have inj := (h.pred hd).injective_one
  have hir : IsOpen (Set.range f) := (h.1.isOpenEmbedding_of_injective (E := E d) (F := E d) inj rfl).isOpen_range
  obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp hir (f 0) (Set.mem_range_self 0)
  let j : Fin d := ⟨0, hd⟩
  let v := EuclideanSpace.single j (1 : ℝ)
  have unit : ‖v‖ = 1 := by simp [v]
  let t (i : Fin 3) := (i.val : ℝ) * (r/4)
  let points (i : Fin 3) := t i • v + f 0
  have in_range (i : Fin 3) : points i ∈ Set.range f := by
    apply ball
    rw [Metric.mem_ball, dist_eq_norm]
    have quarter : 0 < r/4 := by positivity
    have nonneg : 0 ≤ t i := mul_nonneg (Nat.cast_nonneg _) quarter.le
    simp only [points, add_sub_cancel_right, norm_smul, unit, Real.norm_eq_abs, mul_one, abs_of_nonneg nonneg]
    have small : (i.val : ℝ) < 3 := by exact_mod_cast i.isLt
    dsimp only [t]
    nlinarith [mul_pos (sub_pos.mpr small) quarter]
  choose z hz using in_range
  have pi : Function.Injective points := by
    intro a b eq
    have e : (a.val : ℝ) * (r/4) = (b.val : ℝ) * (r/4) := by
      simpa [points, t, v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using congrArg (fun x : E d => x j) eq
    exact Fin.ext (by exact_mod_cast (mul_right_cancel₀ (by positivity : r/4 ≠ 0) e))
  have zi : Function.Injective z := fun _ _ eq => pi ((hz _).symm.trans ((congrArg f eq).trans (hz _)))
  apply affineIndependent_iff_not_collinear.mp (h.2 z zi)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨f 0, v, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨t i, hz i⟩

/-- The optimal dimension for 3-regular maps from ℝᵈ. -/
theorem regularDimension_three (hd : 0 < d) : regularDimension d 3 = d+2 := by
  obtain ⟨_, upper⟩ := exists_threeRegular d
  refine le_antisymm (regularDimension_le upper) ?_
  obtain ⟨f, hf⟩ := exists_at_regularDimension d 3
  have bound := hf.le_target hd
  by_contra! low
  obtain ⟨g, hg⟩ := (lemma10 (by decide : 1 ≤ 3) (show 1 ≤ regularDimension d 3 by omega)).mp ⟨f,hf⟩
  obtain ⟨L, hL⟩ := exists_euclidean_inclusion (show regularDimension d 3 - 1 ≤ d by omega)
  apply not_affRegular_two_self hd (f := L ∘ g)
  refine ⟨L.continuous_of_finiteDimensional.comp hg.1, fun z hz => ?_⟩
  exact (L.toAffineMap.affineIndependent_iff hL).mpr (hg.2 z hz)

end Trapezoid
