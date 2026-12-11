module

public import TopComb.MW.LML.Tube
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-!
# The terminal germ of a piecewise-affine arc

A finite convex cover of a real interval has a member containing an entire
one-sided neighborhood of its endpoint. A PL embedded arc there has a single
nonzero velocity vector, including when the endpoint is a vertex of the cover.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Filter Set Metric TauCeti Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A piecewise-affine embedded interval is exactly affine up to its endpoint
on a nontrivial terminal subinterval. -/
theorem exists_endpointVelocity {f : ℝ → F} {a b : ℝ} (hab : a < b)
    (hf : IsPiecewiseAffineOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ b-a ∧ ∃ v : F, v ≠ 0 ∧
      ∀ s ∈ Icc 0 ε, f (b-s) = f b + s • v := by
  classical
  obtain ⟨n,C,P,hC,hcov,hP⟩ := isPiecewiseAffineOn_iff.mp hf
  have he (i : Fin n) : ∀ᶠ t in 𝓝 b, t ∈ C i → b ∈ C i := by
    by_cases h : b ∈ C i
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(hC i).isClosed.isOpen_compl.mem_nhds h] with t ht using fun h => (ht h).elim
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr he)
  let ε := min (r/2) ((b-a)/2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεr : ε < r := (min_le_left _ _).trans_lt (by linarith)
  have hεb : ε ≤ b-a := (min_le_right _ _).trans (by linarith)
  have hbε : b-ε ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨i,hiε⟩ := mem_iUnion.mp (hcov hbε)
  have hbi : b ∈ C i := hnear (a:=b-ε) (by simpa [Real.dist_eq, abs_of_pos hε] using hεr) i hiε
  have hseg : Icc (b-ε) b ⊆ C i := by
    rw [← segment_eq_Icc (by linarith)]
    exact (hC i).convex.segment_subset hiε hbi
  let v := (P i).toAffineMap.linear (-1)
  have hfb := hP i ⟨(show b ∈ Icc a b from ⟨hab.le,le_rfl⟩),hbi⟩
  have hlin (s : ℝ) (hs : s ∈ Icc 0 ε) : f (b-s) = f b + s • v := by
    obtain ⟨hs,hs'⟩ := hs
    have ht : b-s ∈ Icc (b-ε) b := ⟨by linarith,by linarith⟩
    rw [hP i ⟨⟨by linarith,ht.2⟩,hseg ht⟩,hfb]
    have h := (P i).toAffineMap.linear_apply_vsub (b-s) b
    change (P i).toAffineMap.linear (b-s-b) = (P i) (b-s) - (P i) b at h
    rw [show b-s-b = s • (-1:ℝ) by simp, map_smul] at h
    change (P i) (b-s) = (P i) b + s • (P i).toAffineMap.linear (-1)
    exact (sub_eq_iff_eq_add'.mp h.symm)
  refine ⟨ε,hε,hεb,v, ?_,hlin⟩
  intro hv
  have h := hlin ε ⟨hε.le,le_rfl⟩
  rw [hv,smul_zero,add_zero] at h
  have := hi hbε ⟨hab.le,le_rfl⟩ h
  linarith

/-- The linear map that sends the diagonal to a prescribed nonzero vector.
Changing the coordinate with nonzero output and shearing the other coordinates
makes the map injective, without choosing a new basis. -/
theorem exists_linear_markedRay {q : ℕ} {v : Fin q → ℝ} (hv : v ≠ 0) :
    ∃ L : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ), Function.Injective L ∧ L (fun _ => 1) = v := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let L : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) := {
    toFun := fun x j => x j + (v j - 1) * x i
    map_add' := by
      intro x y
      ext j
      change x j + y j + (v j - 1) * (x i + y i) = (x j + (v j - 1) * x i) + (y j + (v j - 1) * y i)
      ring
    map_smul' := by
      intro t x
      ext j
      change t * x j + (v j - 1) * (t * x i) = t * (x j + (v j - 1) * x i)
      ring }
  refine ⟨L.toContinuousLinearMap, ?_, funext fun j => ?_⟩
  · intro x y h
    have hcoord (j : Fin q) : x j + (v j - 1) * x i = y j + (v j - 1) * y i := congrFun h j
    have hxy : x i = y i := mul_left_cancel₀ hi (by nlinarith [hcoord i])
    ext j
    have h' := hcoord j
    rw [hxy] at h'
    exact add_right_cancel h'
  · change 1 + (v j - 1) * 1 = v j
    ring

end TopComb.MW.LinearFrame.LML
