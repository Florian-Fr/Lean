module

public import TopComb.TransformationGroups.SliceTheorem

/-!
# Slices and orbit retractions in prescribed neighborhoods

For Montgomery and Yang, *The existence of a slice*. Shrink a slice inside
any invariant open neighborhood of the orbit, retaining its retraction.
-/

@[expose] public section

namespace TopComb

open Set MulAction Pointwise
open scoped ContDiff

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- Intersecting with an invariant open neighborhood preserves the slice conditions. -/
theorem IsSlice.inter_open [IsTopologicalGroup G] {x : X} {S U : Set X}
    (hs : IsSlice G x S) (hu : IsOpen U) (hx : x ∈ U)
    (hi : ∀ (g : G) y, y ∈ U → g • y ∈ U) : IsSlice G x (S ∩ U) := by
  obtain ⟨hc, ho, hi', ht⟩ := (isSlice_iff hs.mem).mp hs
  have he : (univ : Set G) • (S ∩ U) = ((univ : Set G) • S) ∩ U := by
    ext y
    constructor
    · rintro ⟨g, hg, s, ⟨h, h'⟩, rfl⟩
      exact ⟨⟨g, hg, s, h, rfl⟩, hi g s h'⟩
    · rintro ⟨⟨g, hg, s, h, rfl⟩, h'⟩
      exact ⟨g, hg, s, ⟨h, by simpa using hi g⁻¹ _ h'⟩, rfl⟩
  rw [isSlice_iff (show x ∈ S ∩ U from ⟨hs.mem, hx⟩), he]
  exact ⟨fun y hy hy' => ⟨hc y hy.1 (closure_mono inter_subset_left hy'), hy.2⟩,
    ho.inter hu, fun g hg s h => ⟨hi' g hg s h.1, hi g s h.2⟩,
    fun g s h h' => ht g s h.1 h'.1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  [ChartedSpace M G] [LieGroup I ∞ G]

include I in
omit [T1Space X] in
/-- The saturation is an open neighborhood of the entire orbit inside U.
The slice through x is exactly the fibre of the equivariant retraction at x. -/
theorem exists_slice_retraction [CompletelyRegularSpace X] [T2Space X] (x : X)
    {U : Set X} (hu : IsOpen U) (hx : x ∈ U)
    (hi : ∀ (g : G) y, y ∈ U → g • y ∈ U) :
    ∃ S : Set X, IsSlice G x S ∧ IsOpen (saturation G S : Set X) ∧
      orbit G x ⊆ saturation G S ∧ (saturation G S : Set X) ⊆ U ∧
      ∃ r : C(saturation G S, orbit G x), (∀ (g : G) y, r (g • y) = g • r y) ∧
        (∀ (y : saturation G S) (hy : (y : X) ∈ orbit G x), r y = ⟨y, hy⟩) ∧
        ∀ y, r y = ⟨x, mem_orbit_self x⟩ ↔ (y : X) ∈ S := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨S, hs⟩ := exists_isSlice_of_lieGroup (G := G) I x
  have h := hs.inter_open hu hx hi
  refine ⟨S ∩ U, h, h.isOpen_smul isOpen_univ, ?_, ?_, h.exists_retraction⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨g, mem_univ _, x, h.mem, rfl⟩
  · rintro _ ⟨g, _, s, h, rfl⟩
    exact hi g s h.2

end TopComb
