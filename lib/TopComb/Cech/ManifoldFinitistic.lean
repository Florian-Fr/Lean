module

public import TopComb.Cech.Finitistic
public import TopComb.Dimension.ManifoldDimension
public import TopComb.Dimension.PaperLib

/-!
# Connected paracompact manifolds are finitistic

Smith theory in Čech cohomology (Section III.7 of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972) applies to finitistic spaces. Bredon assumes all
manifolds paracompact (p. 170); this file shows that a connected paracompact Hausdorff manifold
is finitistic.

* `sigmaCompactSpace_of_paracompactSpace`: a connected, locally compact, paracompact Hausdorff
  space is `σ`-compact. A locally finite covering by open sets with compact closures is chained
  from a point: the union of the closures reached in `k` steps is compact, and the union over
  all `k` is open and closed;
* `Cech.finitistic_of_chartedSpace`: a connected paracompact Hausdorff manifold modelled on a
  finite-dimensional real space is `σ`-compact, hence second countable, so it has covering
  dimension `dim E`, and it is finitistic.
-/

@[expose] public section

open Set Topology

namespace TopComb

/-- **Connected paracompact spaces are `σ`-compact**: a connected, locally compact, paracompact
Hausdorff space is a countable union of compact sets. -/
theorem sigmaCompactSpace_of_paracompactSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [ParacompactSpace X] [T2Space X] [ConnectedSpace X] :
    SigmaCompactSpace X := by
  choose K hKc hKx using fun x : X => exists_compact_mem_nhds x
  obtain ⟨v, hvo, hvc, hvf, hvu⟩ := precise_refinement (fun x : X => interior (K x))
    (fun _ => isOpen_interior)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hKx x)⟩)
  let w : X → Set X := fun i => closure (v i)
  have hwc : ∀ i, IsCompact (w i) := fun i =>
    (hKc i).of_isClosed_subset isClosed_closure
      (closure_minimal ((hvu i).trans interior_subset) (hKc i).isClosed)
  have hwf : LocallyFinite w := hvf.closure
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let A : ℕ → Set X := fun k => Nat.rec {x₀}
    (fun _ B => B ∪ ⋃ i ∈ {i | (w i ∩ B).Nonempty}, w i) k
  have hA0 : A 0 = {x₀} := rfl
  have hAs : ∀ k, A (k + 1) = A k ∪ ⋃ i ∈ {i | (w i ∩ A k).Nonempty}, w i := fun _ => rfl
  have hAc : ∀ k, IsCompact (A k) := by
    intro k
    induction k with
    | zero => exact isCompact_singleton
    | succ k ih =>
      rw [hAs]
      exact ih.union ((hwf.finite_nonempty_inter_compact ih).isCompact_biUnion fun i _ => hwc i)
  have hsub : ∀ k i, (w i ∩ A k).Nonempty → w i ⊆ A (k + 1) := fun k i hi => by
    rw [hAs]
    exact subset_union_of_subset_right (subset_biUnion_of_mem (u := w) hi) _
  have hcov : ∀ y : X, ∃ i, y ∈ v i := fun y => mem_iUnion.1 (hvc ▸ mem_univ y)
  have hopen : IsOpen (⋃ k, A k) := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    obtain ⟨i, hi⟩ := hcov y
    exact ⟨v i, fun z hz => mem_iUnion.2 ⟨k + 1, hsub k i ⟨y, subset_closure hi, hk⟩
      (subset_closure hz)⟩, hvo i, hi⟩
  have hclosed : IsClosed (⋃ k, A k) := by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
    obtain ⟨i, hi⟩ := hcov y
    refine ⟨v i, fun z hz hzA => ?_, hvo i, hi⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzA
    exact hy (mem_iUnion.2 ⟨k + 1, hsub k i ⟨z, subset_closure hz, hk⟩ (subset_closure hi)⟩)
  have huniv : (⋃ k, A k) = univ :=
    (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
      (Nonempty.ne_empty ⟨x₀, mem_iUnion.2 ⟨0, by rw [hA0]; exact mem_singleton _⟩⟩)
  exact ⟨⟨A, hAc, huniv⟩⟩

namespace Cech

/-- **Connected paracompact manifolds are finitistic.** A connected paracompact Hausdorff manifold
modelled on a finite-dimensional real normed space is finitistic. -/
theorem finitistic_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
    [ParacompactSpace X] [ConnectedSpace X] : Finitistic X := by
  have := ChartedSpace.locallyCompactSpace E X
  have := sigmaCompactSpace_of_paracompactSpace X
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : coveringDim X = Module.finrank ℝ E := coveringDim_eq_of_chartedSpace
  exact finitistic_of_coveringDimLE (n := Module.finrank ℝ E)
    (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hdim.le))

end Cech

end TopComb
