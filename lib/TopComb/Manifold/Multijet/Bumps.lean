module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiffMap

/-! # Local interpolation at finitely many moving points

Compactly supported smooth functions on the source distinguish the points
throughout a common open neighborhood of a configuration.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TopComb.Multijet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {W : Type*} [TopologicalSpace W] {ι : Type*} [Finite ι] [DecidableEq ι]

/-- Near a parameter where the points are distinct, one fixed family of compactly supported
smooth functions realizes the identity matrix under evaluation at the moving points. -/
theorem exists_local_bumps (a : ι → W → X) (ha : ∀ i, Continuous (a i)) (w : W)
    (hi : Function.Injective (fun i => a i w)) :
    ∃ (U : Set W) (ψ : ι → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), IsOpen U ∧ w ∈ U ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      ∀ z ∈ U, ∀ i j, ψ i (a j z) = if i = j then 1 else 0 := by
  have sep (i : ι) : ∃ f : SmoothBumpFunction I (a i w),
      ∀ j, i ≠ j → a j w ∉ tsupport f := by
    let s := (fun j => a j w) '' {j | i ≠ j}
    have hs : IsClosed s := ((Set.toFinite _).image _).isClosed
    have h : a i w ∈ sᶜ := by
      rintro ⟨j, hj, he⟩
      exact hj (hi he.symm)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (a i w)).mem_iff.mp
      (hs.isOpen_compl.mem_nhds h)
    exact ⟨f, fun j hj hmem => hf hmem ⟨j, hj, rfl⟩⟩
  choose f hf using sep
  have h : ∀ᶠ z in 𝓝 w, ∀ i j, f i (a j z) = if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine (ha j).continuousAt.eventually (p := fun x => f i x = if i = j then 1 else 0) ?_
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact (f i).eventuallyEq_one
    · rw [ite_eq_right hij]
      exact notMem_tsupport_iff_eventuallyEq.mp (hf i j hij)
  obtain ⟨U, hU, ho, hw⟩ := mem_nhds_iff.mp h
  exact ⟨U, fun i => ⟨f i, (f i).contMDiff⟩, ho, hw,
    fun i => (f i).hasCompactSupport, fun _ hz => hU hz⟩

end TopComb.Multijet
