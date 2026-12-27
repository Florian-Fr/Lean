module

public import TopComb.MultiNecklace.FairDivision
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The cells of a cube cut by hyperplanes perpendicular to the axes

For finite sets `S i ⊆ ℝ` the hyperplanes `{x | x i = s}`, for `s ∈ S i`, dissect the cube
`[0, 1]^ι`. The cells are the connected components of the complement of the hyperplanes in the
cube.

* `cutCube S`, `cells S`: the complement of the hyperplanes and the set of its components.
* `connectedComponentIn_cutCube`: two points belong to the same cell if and only if they are on the
  same sides of all hyperplanes.
* `share S ω j`: the union of the cells with label `j`, for a labelling `ω` of the cells.
* `exists_labelling_of_isBoxColoring`: a function that is constant on the boxes comes from a
  labelling of the cells.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace TopComb.MultiNecklace

variable {ι : Type*} {κ : Type*}

/-- The part of the cube `[0, 1]^ι` outside of the hyperplanes `{x | x i = s}`, for `s ∈ S i`. -/
def cutCube (S : ι → Finset ℝ) : Set (ι → ℝ) :=
  Icc 0 1 \ ⋃ i, ⋃ s ∈ S i, {x | x i = s}

/-- The cells into which the hyperplanes `{x | x i = s}`, for `s ∈ S i`, dissect the cube: the
connected components of their complement in the cube. -/
def cells (S : ι → Finset ℝ) : Set (Set (ι → ℝ)) :=
  connectedComponentIn (cutCube S) '' cutCube S

/-- The union of the cells with the label `j`. -/
def share (S : ι → Finset ℝ) (ω : cells S → κ) (j : κ) : Set (ι → ℝ) :=
  ⋃ C : cells S, ⋃ _ : ω C = j, C.1

variable {S : ι → Finset ℝ}

theorem mem_cutCube {x : ι → ℝ} : x ∈ cutCube S ↔ x ∈ Icc 0 1 ∧ ∀ i, x i ∉ S i := by
  simp [cutCube]

/-- Two points are in the same cell if and only if they are on the same sides of all
hyperplanes. -/
theorem connectedComponentIn_cutCube {x : ι → ℝ} (hx : x ∈ cutCube S) :
    connectedComponentIn (cutCube S) x =
      {y | y ∈ cutCube S ∧ ∀ i, ∀ s ∈ S i, x i < s ↔ y i < s} := by
  refine Subset.antisymm (fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun i s hs => ?_⟩) ?_
  · have hpre : IsPreconnected ((fun x : ι → ℝ => x i) '' connectedComponentIn (cutCube S) x) :=
      isPreconnected_connectedComponentIn.image _ (continuous_apply i).continuousOn
    have hne : s ∉ (fun x : ι → ℝ => x i) '' connectedComponentIn (cutCube S) x := by
      rintro ⟨z, hz, h⟩
      exact (mem_cutCube.1 (connectedComponentIn_subset _ _ hz)).2 i
        (show z i ∈ S i from (show z i = s from h).symm ▸ hs)
    have hxm := mem_image_of_mem (fun x : ι → ℝ => x i) (mem_connectedComponentIn hx)
    have hym := mem_image_of_mem (fun x : ι → ℝ => x i) hy
    constructor
    · intro h
      by_contra! h'
      exact hne (hpre.ordConnected.out hxm hym ⟨h.le, h'⟩)
    · intro h
      by_contra! h'
      exact hne (hpre.ordConnected.out hym hxm ⟨h.le, h'⟩)
  · refine IsPreconnected.subset_connectedComponentIn (Convex.isPreconnected ?_)
      ⟨hx, fun _ _ _ => Iff.rfl⟩ fun y hy => hy.1
    intro y hy z hz a b ha hb hab
    have hy1 := mem_cutCube.1 hy.1
    have hz1 := mem_cutCube.1 hz.1
    have hside (i : ι) (s : ℝ) (hs : s ∈ S i) :
        a * y i + b * z i ≠ s ∧ (x i < s ↔ a * y i + b * z i < s) := by
      have h1 : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
      have hpos : 0 < a ∨ 0 < b := by
        by_contra! h
        linarith
      by_cases h : x i < s
      · have h2 : a * y i + b * z i < s := by
          have h3 := (hy.2 i s hs).1 h
          have h4 := (hz.2 i s hs).1 h
          rcases hpos with h' | h' <;> nlinarith
        exact ⟨h2.ne, iff_of_true h h2⟩
      · have h2 : s < a * y i + b * z i := by
          have h3 : s < y i := (not_lt.1 fun h' => h ((hy.2 i s hs).2 h')).lt_of_ne
            fun h' => hy1.2 i (h' ▸ hs)
          have h4 : s < z i := (not_lt.1 fun h' => h ((hz.2 i s hs).2 h')).lt_of_ne
            fun h' => hz1.2 i (h' ▸ hs)
          rcases hpos with h' | h' <;> nlinarith
        exact ⟨h2.ne', iff_of_false h h2.not_gt⟩
    exact ⟨mem_cutCube.2 ⟨convex_Icc 0 1 hy1.1 hz1.1 ha hb hab, fun i hi => (hside i _ hi).1 rfl⟩,
      fun i s hs => (hside i s hs).2⟩

theorem mem_share_iff {ω : cells S → κ} {j : κ} {x : ι → ℝ} (hx : x ∈ cutCube S) :
    x ∈ share S ω j ↔ ω ⟨_, mem_image_of_mem _ hx⟩ = j := by
  simp only [share, mem_iUnion]
  constructor
  · rintro ⟨⟨_, y, hy, rfl⟩, h, hxy⟩
    have h1 : (⟨_, mem_image_of_mem _ hy⟩ : cells S) = ⟨_, mem_image_of_mem _ hx⟩ :=
      Subtype.ext (connectedComponentIn_eq hxy)
    rwa [← h1]
  · exact fun h => ⟨_, h, mem_connectedComponentIn hx⟩

/-- There are finitely many cells. -/
theorem finite_cells [Finite ι] (S : ι → Finset ℝ) : (cells S).Finite := by
  refine (finite_range fun P : (Σ i, S i) → Prop =>
    {y | y ∈ cutCube S ∧ ∀ i, ∀ s : S i, P ⟨i, s⟩ ↔ y i < s}).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun p => x p.1 < p.2, ?_⟩
  rw [connectedComponentIn_cutCube hx]
  simp only [Subtype.forall]

theorem measurableSet_cutCube [Finite ι] (S : ι → Finset ℝ) : MeasurableSet (cutCube S) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion fun i => (S i).measurableSet_biUnion fun _ _ =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const)

theorem measurableSet_of_mem_cells [Finite ι] {C : Set (ι → ℝ)} (hC : C ∈ cells S) :
    MeasurableSet C := by
  obtain ⟨x, hx, rfl⟩ := hC
  have h : connectedComponentIn (cutCube S) x =
      cutCube S ∩ ⋂ i, ⋂ s ∈ S i, {y | x i < s ↔ y i < s} := by
    rw [connectedComponentIn_cutCube hx]
    ext y
    simp
  rw [h]
  exact (measurableSet_cutCube S).inter (MeasurableSet.iInter fun i =>
    (S i).measurableSet_biInter fun _ _ => (MeasurableSet.const _).iff
      (measurableSet_lt (measurable_pi_apply i) measurable_const))

theorem measurableSet_share [Finite ι] (ω : cells S → κ) (j : κ) :
    MeasurableSet (share S ω j) := by
  have := (finite_cells S).to_subtype
  exact MeasurableSet.iUnion fun C => MeasurableSet.iUnion fun _ =>
    measurableSet_of_mem_cells C.2

/-- A function that is constant on the boxes is given by a labelling of the cells. -/
theorem exists_labelling_of_isBoxColoring [Nonempty κ] {c : (ι → ℝ) → κ}
    (hc : IsBoxColoring S c) :
    ∃ ω : cells S → κ, ∀ x ∈ openCube ι, x ∈ cutCube S → ∀ j, x ∈ share S ω j ↔ c x = j := by
  classical
  refine ⟨fun C => if h : (C.1 ∩ openCube ι).Nonempty then c h.some else Classical.arbitrary κ,
    fun x hx hxS j => ?_⟩
  have h : (connectedComponentIn (cutCube S) x ∩ openCube ι).Nonempty :=
    ⟨x, mem_connectedComponentIn hxS, hx⟩
  rw [mem_share_iff hxS, dite_eq_left h]
  have h1 := h.some_mem
  have h2 := (connectedComponentIn_cutCube hxS).subset h1.1
  rw [hc x hx _ h1.2 h2.2]

end TopComb.MultiNecklace
