module

public import TopComb.Rips.Critical.MovingSimplex
public import TopComb.Rips.Critical.SimplexRotation

/-! # A circle of congruent regular simplices with antipodal vertex sets -/

public section

noncomputable section
namespace TopComb.Rips

open TopComb.Rips
open scoped RealInnerProductSpace

private def semicircleTime (z : S 1) : ℝ := (1-z.val 0)/2

private theorem time_neg (z : S 1) : semicircleTime (-z) = 1-semicircleTime z := by
  change (1- -z.val 0)/2 = 1 - (1-z.val 0)/2
  ring

private theorem seam_time (z : S 1) (hz : z.val 1 = 0) : semicircleTime z = 0 ∨ semicircleTime z = 1 := by
  have hu : inner ℝ z.val z.val = 1 := inner_self_eq_one_of_norm_eq_one (unit z)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hu
  change ∑ i : Fin 2, z.val i * z.val i = 1 at hu
  rw [Fin.sum_univ_two,hz,mul_zero,add_zero] at hu
  rcases mul_self_eq_one_iff.mp hu with h | h <;> simp [semicircleTime,h]

/-- Glue a path of simplex frames to its negative on the second semicircle.
The terminal involution reindexes the lower semicircle so each vertex track closes. -/
theorem exists_movingSimplex (n : ℕ) : Nonempty (MovingSimplex n) := by
  classical
  obtain ⟨R,σ,hσ,hR,h₀,h₁⟩ := RegularSimplex.exists_rotation n
  let arc (i : Fin (n+2)) (z : S 1) : S n := ⟨R (semicircleTime z) (RegularSimplex.vertex n i).val,
    mem_sphere_zero_iff_norm.mpr (((R _).norm_map _).trans (unit _))⟩
  have cont (i : Fin (n+2)) : Continuous (arc i) := by
    apply Continuous.subtype_mk
    exact hR.comp (f := fun z : S 1 => (semicircleTime z,(RegularSimplex.vertex n i).val))
      ((show Continuous semicircleTime by unfold semicircleTime; fun_prop).prodMk continuous_const)
  have seam (i : Fin (n+2)) (z : S 1) (hz : z.val 1 = 0) : arc i z = -arc (σ i) (-z) := by
    apply Subtype.ext
    change R (semicircleTime z) _ = - R (semicircleTime (-z)) _
    rw [time_neg]
    rcases seam_time z hz with h | h <;> rw [h]
    · rw [sub_zero,h₀,h₁,hσ,neg_neg]
    · rw [sub_self,h₁,h₀]
  let v (i : Fin (n+2)) (z : S 1) := if 0 ≤ z.val 1 then arc i z else -arc (σ i) (-z)
  have vcont (i : Fin (n+2)) : Continuous (v i) :=
    (cont i).if_le ((cont (σ i)).comp continuous_neg).neg continuous_const (by fun_prop)
      (fun z hz => seam i z hz.symm)
  have vneg (i : Fin (n+2)) (z : S 1) : v i (-z) = -v (σ i) z := by
    have coe_neg : (-z).val 1 = -z.val 1 := rfl
    rcases lt_trichotomy (z.val 1) 0 with h | h | h
    · simp only [v,coe_neg,neg_nonneg,ite_eq_left h.le,ite_eq_right h.not_ge,hσ i,neg_neg]
    · simp only [v,coe_neg,h,neg_zero,le_refl,ite_true]
      simpa using seam i (-z) (by rw [coe_neg,h,neg_zero])
    · simp only [v,coe_neg,neg_nonneg,ite_eq_right h.not_ge,ite_eq_left h.le,neg_neg]
  have arc_dist (z : S 1) (i j : Fin (n+2)) : θ (arc i z) (arc j z) ≤ simplexAngle n := by
    have e : θ (arc i z) (arc j z) = θ (RegularSimplex.vertex n i) (RegularSimplex.vertex n j) := by
      rw [angle_formula,angle_formula]
      exact congrArg Real.arccos ((R _).inner_map_map _ _)
    rw [e]
    by_cases h : i=j
    · subst j
      rw [self]
      exact Real.arccos_nonneg _
    · exact (RegularSimplex.angle_vertex_ne h).le
  have arc_support (x : S n) (z : S 1) : ∃ i, 0 ≤ ⟪x.val,(arc i z).val⟫ := by
    obtain ⟨i,hi,_⟩ := RegularSimplex.exists_max_inner n ((R (semicircleTime z)).symm x.val)
    refine ⟨i,?_⟩
    have e := (R (semicircleTime z)).inner_map_map ((R (semicircleTime z)).symm x.val)
      (RegularSimplex.vertex n i).val
    rw [LinearIsometryEquiv.apply_symm_apply] at e
    exact e.ge.trans' hi
  refine ⟨{ v := fun i => ⟨v i,vcont i⟩, σ := σ, odd := vneg, diam := ?_, support := ?_ }⟩
  · intro z i j
    change θ (v i z) (v j z) ≤ _
    by_cases h : 0 ≤ z.val 1
    · simpa only [v,ite_eq_left h] using arc_dist z i j
    · simpa only [v,ite_eq_right h,neg_both] using arc_dist (-z) (σ i) (σ j)
  · intro x z
    change ∃ i, 0 ≤ ⟪x.val,(v i z).val⟫
    by_cases h : 0 ≤ z.val 1
    · simpa only [v,ite_eq_left h] using arc_support x z
    obtain ⟨i,hi⟩ := arc_support (-x) (-z)
    refine ⟨σ i,?_⟩
    rw [show v (σ i) z = -arc i (-z) by simp only [v,ite_eq_right h,hσ i]]
    change 0 ≤ ⟪x.val,-(arc i (-z)).val⟫
    change 0 ≤ ⟪-x.val,(arc i (-z)).val⟫ at hi
    rwa [inner_neg_right, ← inner_neg_left]

end TopComb.Rips
