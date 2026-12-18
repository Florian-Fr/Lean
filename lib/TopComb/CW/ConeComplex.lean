module

public import TopComb.CW.ConeCell
public import TopComb.CW.Cells

@[expose] public section

/-!
# The regular CW complex of a partition into cones

Let `C` be a finite partition of a finite-dimensional real normed space `E` into nonempty
relatively open polyhedral cones, with `{0} ∈ C` and the closure of each member a union of members
(`IsConePartition`), and let `T = {ν = 1}` for a radial function `ν` (`ConeCell.IsRadial`; the
unit sphere for `ν = ‖·‖`). Then the sets `c ∩ T`, `c ∈ C ∖ {{0}}`, are the open cells of a
finite regular CW complex on `T` (Mathlib's `CWComplex`), `ConeComplex.cw`:

* the cells of level `n` are the members `c` with `dim c = n + 1` (`ConeComplex.Cell`);
* the open cell of `c` is `c ∩ T` (`val_image_openCell`), its closed cell is the closure of
  `c ∩ T` (`val_image_closedCell`);
* the characteristic maps are embeddings of the closed cube (`isEmbedding_characteristic`): the
  closed cells are balls with the open cells as interiors;
* the complex is finite (`finite`).

The charts are those of `CW/ConeCell.lean`; the boundary of a cell lies in cells of smaller level
because a member in the closure of another member has smaller dimension
(`ConeCell.finrank_span_lt`). This is the regular CW model of Proposition 3.7 of arXiv:1509.02959.
-/

noncomputable section

open Set Metric Topology Filter Module TopComb.CW.ConeCell

universe u

namespace TopComb.CW.ConeComplex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite partition of `E` into nonempty relatively open polyhedral cones, with `{0}` a member
and the closure of each member a union of members. -/
structure IsConePartition (C : Set (Set E)) : Prop where
  finite : C.Finite
  polyCone : ∀ c ∈ C, ∃ F G : Set (E →L[ℝ] ℝ), G.Finite ∧ c = ConeCell.polyCone F G
  nonempty : ∀ c ∈ C, c.Nonempty
  sUnion_eq : ⋃₀ C = univ
  pairwiseDisjoint : C.PairwiseDisjoint id
  closure_subset : ∀ c ∈ C, ∀ c' ∈ C, (c' ∩ closure c).Nonempty → c' ⊆ closure c
  zero_mem : ({0} : Set E) ∈ C

/-- The cells of level `n`: the members of dimension `n + 1`. -/
def Cell (C : Set (Set E)) (n : ℕ) : Type u :=
  {c : Set E // c ∈ C ∧ c ≠ {0} ∧ finrank ℝ (Submodule.span ℝ c) = n + 1}

variable {C : Set (Set E)}

namespace IsConePartition

variable (hC : IsConePartition C)
include hC

theorem eq_of_mem {c c' : Set E} (hc : c ∈ C) (hc' : c' ∈ C) {x : E} (hx : x ∈ c)
    (hx' : x ∈ c') : c = c' := by
  by_contra hne
  exact (hC.pairwiseDisjoint hc hc' hne).le_bot ⟨hx, hx'⟩

theorem zero_notMem {c : Set E} (hc : c ∈ C) (h0 : c ≠ {0}) : (0 : E) ∉ c :=
  fun h => h0 (hC.eq_of_mem hc hC.zero_mem h rfl)

theorem exists_mem (x : E) : ∃ c ∈ C, x ∈ c := by
  have : x ∈ ⋃₀ C := hC.sUnion_eq ▸ mem_univ x
  simpa using this

variable [FiniteDimensional ℝ E]

theorem one_le_finrank {c : Set E} (hc : c ∈ C) (h0 : c ≠ {0}) :
    1 ≤ finrank ℝ (Submodule.span ℝ c) := by
  obtain ⟨x, hx⟩ := hC.nonempty c hc
  have hx0 : x ≠ 0 := fun h => hC.zero_notMem hc h0 (h ▸ hx)
  have : Submodule.span ℝ c ≠ ⊥ := fun h => hx0 ((Submodule.eq_bot_iff _).1 h x
    (Submodule.subset_span hx))
  rw [Nat.one_le_iff_ne_zero]
  intro h
  exact this (Submodule.finrank_eq_zero.1 h)

theorem exists_chart {c : Set E} (hc : c ∈ C) (h0 : c ≠ {0}) {n : ℕ}
    (hn : finrank ℝ (Submodule.span ℝ c) = n + 1) : ∃ A : Chart E n, A.cone = c := by
  obtain ⟨F, G, hG, rfl⟩ := hC.polyCone c hc
  obtain ⟨A, hA, -⟩ := ConeCell.exists_chart hG (hC.nonempty _ hc) (hC.zero_notMem hc h0) hn
  exact ⟨A, hA⟩

theorem finrank_lt {c c' : Set E} (hc : c ∈ C) (hc' : c' ∈ C) (hne : c ≠ c')
    (hsub : c' ⊆ closure c) :
    finrank ℝ (Submodule.span ℝ c') < finrank ℝ (Submodule.span ℝ c) := by
  obtain ⟨F, G, hG, rfl⟩ := hC.polyCone c hc
  obtain ⟨F', G', hG', rfl⟩ := hC.polyCone c' hc'
  exact ConeCell.finrank_span_lt hG hG' (hC.nonempty _ hc) (hC.nonempty _ hc') hsub
    (hC.pairwiseDisjoint hc hc' hne)

end IsConePartition

variable [FiniteDimensional ℝ E] (hC : IsConePartition C) {ν : E → ℝ} (hν : IsRadial ν)
  {T : Set E} (hT : ∀ x, x ∈ T ↔ ν x = 1)

/-- The chart of a cell. -/
def chartOf {n : ℕ} (i : Cell C n) : Chart E n :=
  Classical.choose (hC.exists_chart i.2.1 i.2.2.1 i.2.2.2)

theorem chartOf_cone {n : ℕ} (i : Cell C n) : (chartOf hC i).cone = i.1 :=
  Classical.choose_spec (hC.exists_chart i.2.1 i.2.2.1 i.2.2.2)

omit [FiniteDimensional ℝ E] in
include hν hT in
theorem ne_zero_of_mem {x : E} (hx : x ∈ T) : x ≠ 0 := fun h => by
  rw [hT, h, hν.zero] at hx
  norm_num at hx

/-- The characteristic map of a cell, as a partial equivalence from the open cube. -/
def cellMap (n : ℕ) (i : Cell C n) : PartialEquiv (Fin n → ℝ) T where
  toFun v := ⟨(chartOf hC i).chart ν v, (hT _).2 ((chartOf hC i).nu_chart hν v)⟩
  invFun x := (chartOf hC i).chartInv x.1
  source := ball 0 1
  target := {x | x.1 ∈ i.1}
  map_source' v hv := by
    change (chartOf hC i).chart ν v ∈ i.1
    rw [← chartOf_cone hC i, (chartOf hC i).chart_mem_cone_iff hν (ball_subset_closedBall hv)]
    exact mem_ball_zero_iff.1 hv
  map_target' x hx := by
    have hx' : x.1 ∈ (chartOf hC i).cone := (chartOf_cone hC i).symm ▸ hx
    exact ((chartOf hC i).chartInv_mem_ball_iff hν
      ((chartOf hC i).cone_subset_closedCone hx') ((hT _).1 x.2)).2 hx'
  left_inv' v hv := (chartOf hC i).chartInv_chart hν (ball_subset_closedBall hv)
  right_inv' x hx := by
    have hx' : x.1 ∈ (chartOf hC i).cone := (chartOf_cone hC i).symm ▸ hx
    exact Subtype.ext ((chartOf hC i).chart_chartInv hν
      ((chartOf hC i).cone_subset_closedCone hx') ((hT _).1 x.2))

theorem cellMap_apply (n : ℕ) (i : Cell C n) (v : Fin n → ℝ) :
    (cellMap hC hν hT n i v : E) = (chartOf hC i).chart ν v := rfl

theorem cellMap_image_ball (n : ℕ) (i : Cell C n) :
    cellMap hC hν hT n i '' ball 0 1 = {x | x.1 ∈ i.1} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (cellMap hC hν hT n i).map_source hv
  · intro hx
    exact ⟨_, (cellMap hC hν hT n i).map_target hx, (cellMap hC hν hT n i).right_inv hx⟩

theorem val_image_cellMap_ball (n : ℕ) (i : Cell C n) :
    Subtype.val '' (cellMap hC hν hT n i '' ball 0 1) = i.1 ∩ T := by
  rw [cellMap_image_ball]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hx, hxT⟩
    exact ⟨⟨x, hxT⟩, hx, rfl⟩

theorem val_image_cellMap_closedBall (n : ℕ) (i : Cell C n) :
    Subtype.val '' (cellMap hC hν hT n i '' closedBall 0 1) = closure (i.1 ∩ T) := by
  have hTeq : T = {x | ν x = 1} := Set.ext hT
  rw [image_image]
  change (chartOf hC i).chart ν '' closedBall 0 1 = _
  rw [(chartOf hC i).image_closedBall hν, ← (chartOf hC i).closure_cone_inter hν,
    chartOf_cone, hTeq]

theorem continuous_cellMap (n : ℕ) (i : Cell C n) : Continuous (cellMap hC hν hT n i) :=
  ((chartOf hC i).continuous_chart hν).subtype_mk _

theorem injOn_cellMap (n : ℕ) (i : Cell C n) :
    InjOn (cellMap hC hν hT n i) (closedBall 0 1) := fun _ hv _ hw h =>
  (chartOf hC i).injOn_chart hν hv hw (congrArg Subtype.val h)

/-- A point of `T` lies in the open cell of the member containing it. -/
theorem exists_cell (x : T) : ∃ n, ∃ i : Cell C n, x ∈ cellMap hC hν hT n i '' ball 0 1 := by
  obtain ⟨c, hc, hxc⟩ := hC.exists_mem x.1
  have h0 : c ≠ {0} := fun h => ne_zero_of_mem hν hT x.2 (by simpa [h] using hxc)
  have h1 := hC.one_le_finrank hc h0
  let j : Cell C (finrank ℝ (Submodule.span ℝ c) - 1) := ⟨c, hc, h0, by omega⟩
  refine ⟨_, j, ?_⟩
  rw [cellMap_image_ball]
  exact hxc

/-- **The regular CW complex** on `T = {ν = 1}` whose open cells are the sets `c ∩ T`. -/
@[instance_reducible]
def cw : CWComplex (univ : Set T) :=
  CWComplex.mkFinite _ (Cell C) (cellMap hC hν hT)
    (Filter.eventually_atTop.2 ⟨finrank ℝ E, fun n hn => ⟨fun i => by
      have := Submodule.finrank_le (Submodule.span ℝ i.1)
      have := i.2.2.2
      omega⟩⟩)
    (fun n => (hC.finite.subset (t := {c : Set E | c ∈ C ∧ c ≠ {0} ∧
      finrank ℝ (Submodule.span ℝ c) = n + 1}) fun c hc => hc.1).to_subtype)
    (fun _ _ => rfl) (fun n i => (continuous_cellMap hC hν hT n i).continuousOn)
    (fun n i => by
      refine ((chartOf hC i).continuousOn_chartInv.comp continuous_subtype_val.continuousOn
        fun x hx => ⟨?_, ne_zero_of_mem hν hT x.2⟩)
      exact (chartOf hC i).cone_subset_closedCone ((chartOf_cone hC i).symm ▸ hx))
    (by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      simp only [Function.onFun, cellMap_image_ball]
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      have heq : i.1 = j.1 := hC.eq_of_mem i.2.1 j.2.1 hx hx'
      have hnm : n = m := by
        have h1 := i.2.2.2
        have h2 := j.2.2.2
        rw [heq] at h1
        omega
      subst hnm
      exact congrArg _ (Subtype.ext heq))
    (by
      intro n i v hv
      set A := chartOf hC i
      have hx : A.chart ν v ∈ (A.closedCone \ A.cone) ∩ {x | ν x = 1} := by
        rw [← A.image_sphere hν]; exact mem_image_of_mem _ hv
      obtain ⟨c', hc', hxc'⟩ := hC.exists_mem (A.chart ν v)
      have hcl : A.chart ν v ∈ closure i.1 := by
        have h := A.closure_cone_inter hν
        rw [chartOf_cone] at h
        have : A.chart ν v ∈ closure (i.1 ∩ {x | ν x = 1}) := by
          rw [h]; exact ⟨hx.1.1, hx.2⟩
        exact closure_mono inter_subset_left this
      have hsub := hC.closure_subset i.1 i.2.1 c' hc' ⟨_, hxc', hcl⟩
      have hne : i.1 ≠ c' := fun h => hx.1.2 (by rw [chartOf_cone, h]; exact hxc')
      have h0 : c' ≠ {0} := fun h =>
        A.chart_ne_zero hν v (by simpa [h] using hxc')
      have hlt := hC.finrank_lt i.2.1 hc' hne hsub
      have h1 := hC.one_le_finrank hc' h0
      have h2 := i.2.2.2
      let j : Cell C (finrank ℝ (Submodule.span ℝ c') - 1) := ⟨c', hc', h0, by omega⟩
      refine mem_iUnion₂.2 ⟨finrank ℝ (Submodule.span ℝ c') - 1, by omega,
        mem_iUnion.2 ⟨j, ?_⟩⟩
      refine image_mono ball_subset_closedBall ?_
      rw [cellMap_image_ball]
      exact hxc')
    (by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, i, hx⟩ := exists_cell hC hν hT x
      exact mem_iUnion₂.2 ⟨n, i, image_mono ball_subset_closedBall hx⟩)

end TopComb.CW.ConeComplex

end

@[expose] public section

noncomputable section

open Set Metric Topology Filter Module TopComb.CW.ConeCell

universe u

namespace TopComb.CW.ConeComplex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : Set (Set E)} (hC : IsConePartition C) {ν : E → ℝ} (hν : IsRadial ν)
  {T : Set E} (hT : ∀ x, x ∈ T ↔ ν x = 1)

/-- The complex `cw` is finite. -/
theorem finite : letI := cw hC hν hT; RelCWComplex.Finite (univ : Set T) :=
  letI := cw hC hν hT
  { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨finrank ℝ E, fun n hn => ⟨fun i => by
      have := Submodule.finrank_le (Submodule.span ℝ (show Cell C n from i).1)
      have := (show Cell C n from i).2.2.2
      omega⟩⟩
    finite_cell := fun n =>
      (hC.finite.subset (t := {c : Set E | c ∈ C ∧ c ≠ {0} ∧
      finrank ℝ (Submodule.span ℝ c) = n + 1}) fun c hc => hc.1).to_subtype }

/-- The cells of `cw` of level `n` are the members of `C` of dimension `n + 1`. -/
theorem cell_eq (n : ℕ) : letI := cw hC hν hT; RelCWComplex.cell (univ : Set T) n = Cell C n :=
  rfl

/-- The open cell of a member `c` is `c ∩ T`. -/
theorem val_image_openCell (n : ℕ) (i : Cell C n) :
    letI := cw hC hν hT
    Subtype.val '' (RelCWComplex.openCell (C := (univ : Set T)) n i) = i.1 ∩ T :=
  val_image_cellMap_ball hC hν hT n i

/-- The closed cell of a member `c` is the closure of `c ∩ T`. -/
theorem val_image_closedCell (n : ℕ) (i : Cell C n) :
    letI := cw hC hν hT
    Subtype.val '' (RelCWComplex.closedCell (C := (univ : Set T)) n i) = closure (i.1 ∩ T) :=
  val_image_cellMap_closedBall hC hν hT n i

theorem openCell_eq (n : ℕ) (i : Cell C n) :
    letI := cw hC hν hT
    RelCWComplex.openCell (C := (univ : Set T)) n i = {x | x.1 ∈ i.1} :=
  cellMap_image_ball hC hν hT n i

/-- **Regularity**: the characteristic maps are embeddings of the closed cube, so every closed
cell is a ball whose interior is the open cell. -/
theorem isEmbedding_characteristic (n : ℕ) (i : Cell C n) :
    letI := cw hC hν hT
    IsEmbedding (CW.characteristic (X := T) (n := n) i) := by
  let _inst := cw hC hν hT
  have hinj : Function.Injective (CW.characteristic (X := T) (n := n) i) := fun v w h =>
    Subtype.ext (injOn_cellMap hC hν hT n i v.2 w.2 h)
  exact ((continuous_cellMap hC hν hT n i).comp continuous_subtype_val).isClosedEmbedding
    hinj |>.isEmbedding

/-- The open cells of `cw` are the sets `c ∩ T` for the members `c ≠ {0}` of `C`. -/
theorem openCells_eq :
    letI := cw hC hν hT
    {s : Set E | ∃ n, ∃ i : RelCWComplex.cell (univ : Set T) n,
      s = Subtype.val '' RelCWComplex.openCell (C := (univ : Set T)) n i} =
      {s | ∃ c ∈ C, c ≠ {0} ∧ s = c ∩ T} := by
  ext s
  constructor
  · rintro ⟨n, i, rfl⟩
    exact ⟨_, i.2.1, i.2.2.1, val_image_openCell hC hν hT n i⟩
  · rintro ⟨c, hc, h0, rfl⟩
    have h1 := hC.one_le_finrank hc h0
    let j : Cell C (finrank ℝ (Submodule.span ℝ c) - 1) := ⟨c, hc, h0, by omega⟩
    exact ⟨_, j, (val_image_openCell hC hν hT _ j).symm⟩

end TopComb.CW.ConeComplex
