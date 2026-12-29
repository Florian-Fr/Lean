module

public import TopComb.Polytopes.NormalFans
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The dimension of the normal cone of a face -/

@[expose] public section

noncomputable section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E}

/-- Linear span of a dual cone, using the identification of linear and continuous
linear functionals in finite dimension. -/
def dualSpan (N : PointedCone ℝ (StrongDual ℝ E)) : Submodule ℝ (Dual ℝ E) :=
  Submodule.span ℝ {f : Dual ℝ E | f.toContinuousLinearMap ∈ N}

/-- The normal cone spans the annihilator of the direction of the face.
Adding a sufficiently large multiple of an exposing functional suffices. -/
theorem span_normal (hP : IsPolytope P) (hf : IsFace P F) (hn : F.Nonempty) :
    dualSpan (normalCone P F) = (vectorSpan ℝ F).dualAnnihilator := by
  obtain ⟨x, hx⟩ := hn
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro f he
    change f.toContinuousLinearMap ∈ normalCone P F at he
    apply (Submodule.mem_dualAnnihilator f).mpr
    have hs : vectorSpan ℝ F ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, z, hz, rfl⟩
      change f (y - z) = 0
      rw [map_sub, sub_eq_zero]
      exact le_antisymm (he z hz y (hf.subset hy)) (he y hy z (hf.subset hz))
    exact fun w hw => hs hw
  intro f he
  have hc (y) (hy : y ∈ F) : f y = f x := by
    have h := (Submodule.mem_dualAnnihilator f).mp he _ (vsub_mem_vectorSpan ℝ hy hx)
    rwa [vsub_eq_sub, map_sub, sub_eq_zero] at h
  obtain ⟨g, hg⟩ := exists_toExposed_eq hf ⟨x, hx⟩
  have hmax (u) (hu : u ∈ F) : ∀ y ∈ P, g y ≤ g u :=
    (mem_toExposed.mp (show u ∈ g.toExposed P by rwa [hg])).2
  have hg' : g.toLinearMap ∈ dualSpan (normalCone P F) :=
    Submodule.subset_span (show g ∈ normalCone P F from hmax)
  obtain ⟨t, ht⟩ := (hP.extremePoints_finite.image
    (fun v => (f v - f x) / (g x - g v))).bddAbove
  let l := f + t • g.toLinearMap
  have hle (v) (hv : v ∈ P.extremePoints ℝ) : l v ≤ l x := by
    change f v + t * g v ≤ f x + t * g x
    by_cases h : v ∈ F
    · rw [hc v h, le_antisymm (hmax _ hx v hv.1) (hmax _ h x (hf.subset hx))]
    have hlt : g v < g x := (hmax _ hx _ hv.1).lt_of_ne (by
      intro he'
      apply h
      rw [← hg]
      exact ⟨hv.1, fun y hy => (hmax _ hx y hy).trans_eq he'.symm⟩)
    have hq : (f v - f x) / (g x - g v) ≤ t := ht (mem_image_of_mem _ hv)
    linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hq]
  have hall : P ⊆ {y | l y ≤ l x} := by
    rw [hP.convexHull_extremePoints]
    exact convexHull_min (fun v hv => hle v hv) (convex_halfSpace_le l.isLinear _)
  have hl : l ∈ dualSpan (normalCone P F) := by
    apply Submodule.subset_span
    intro u hu v hv
    change l v ≤ l u
    refine (show l v ≤ l x from hall hv).trans_eq ?_
    change f x + t * g x = f u + t * g u
    rw [hc u hu, le_antisymm (hmax _ hu x (hf.subset hx)) (hmax _ hx u (hf.subset hu))]
  simpa [l] using (dualSpan (normalCone P F)).sub_mem hl
    ((dualSpan (normalCone P F)).smul_mem t hg')

theorem dimension_normal (hP : IsPolytope P) (hf : IsFace P F) (hn : F.Nonempty) :
    affineDim F + finrank ℝ (dualSpan (normalCone P F)) = finrank ℝ E := by
  rw [span_normal hP hf hn]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

end TopComb.SkeletonConnectivity
