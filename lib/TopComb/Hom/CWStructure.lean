module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import TopComb.CW.FacePoset
public import TopComb.CW.Regular
public import TopComb.Hom.CellBall
public import TopComb.Hom.CellChains

/-!
# The CW structure of a Hom complex

Let `V` and `W` be finite and let `K` be a complex of products of simplices with factors indexed by
`V` and vertices in `W`. Its space `K.pointSet`, a set of families of probability vectors, is a
finite regular CW complex whose cells of dimension `n` are the cells of `K` of dimension `n`. The
closed cell of `η` is the product of the simplices with vertex sets `η v`.

* `ProductComplex.cwComplex`: the CW structure on `K.pointSet`;
  `ProductComplex.cwComplexOfEmbedding`: the same structure for a space `Y` with an embedding
  `j : Y → (V → W → ℝ)` and a set `C` with image `K.pointSet`.
* `ProductComplex.closedCell_eq`, `ProductComplex.openCell_eq`: the closed and the open cells.
* `ProductComplex.isRegularCW`, `ProductComplex.finite_cwComplex`.
* `ProductComplex.toSubcomplex`: a smaller complex `L ≤ K` is a subcomplex, and this is compatible
  with unions and intersections; `ProductComplex.isEmpty_cell`: the dimension.
* `HomComplex.HomSp.cwComplex`: the CW structure on the space `HomSp r s`, whose cells are the cells
  of `Hom(r, s)` (`HomComplex.HomSp.closedCell_cellEquiv`,
  `HomComplex.HomSp.mem_openCell_cellEquiv_iff`).
* `HomComplex.HomSp.facePosetIso`: the face poset of this CW complex is the poset `HomCell r s`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 9.23 and the
  observations after it, pp. 140–141.
-/

@[expose] public section

noncomputable section

open Finset Metric Topology
open Topology.RelCWComplex (closedCell openCell cellFrontier)

namespace TopComb.ProductComplex

universe u

variable {V W : Type u} [Fintype V] [Fintype W] {K L : ProductComplex V W}

/-! ### The space as the union of its cells -/

omit [Fintype V] in
theorem cellSet_subset_pointSet {η : V → NonemptyFinset W} (hη : η ∈ K) :
    cellSet η ⊆ K.pointSet := fun _ hx => ⟨hx.1, hx.2.1, η, hη, hx.2.2⟩

omit [Fintype V] in
theorem mem_pointSet_iff_exists_cellSet {x : V → W → ℝ} :
    x ∈ K.pointSet ↔ ∃ η ∈ K, x ∈ cellSet η :=
  ⟨fun ⟨h₀, h₁, η, hη, h⟩ => ⟨η, hη, h₀, h₁, h⟩, fun ⟨_, hη, hx⟩ => cellSet_subset_pointSet hη hx⟩

omit [Fintype V] in
/-- A point lies in the space of `K` if and only if its support is a cell of `K`. -/
theorem mem_pointSet_iff_supportCell {x : V → W → ℝ} (h₀ : ∀ v w, 0 ≤ x v w)
    (h₁ : ∀ v, ∑ w, x v w = 1) : x ∈ K.pointSet ↔ supportCell x h₁ ∈ K := by
  rw [mem_pointSet_iff_exists_cellSet]
  exact ⟨fun ⟨_, hη, hx⟩ => K.lower (supportCell_le hx) hη,
    fun h => ⟨_, h, openCellSet_subset_cellSet _ (mem_openCellSet_supportCell h₀ h₁)⟩⟩

omit [Fintype V] in
theorem pointSet_mono (h : L ≤ K) : L.pointSet ⊆ K.pointSet :=
  fun _ ⟨h₀, h₁, η, hη, hx⟩ => ⟨h₀, h₁, η, h hη, hx⟩

omit [Fintype V] in
theorem pointSet_sup : (K ⊔ L).pointSet = K.pointSet ∪ L.pointSet := by
  ext x
  simp only [Set.mem_union, mem_pointSet_iff_exists_cellSet, LowerSet.mem_sup_iff, or_and_right,
    exists_or]

omit [Fintype V] in
theorem pointSet_inf : (K ⊓ L).pointSet = K.pointSet ∩ L.pointSet := by
  ext x
  refine ⟨fun h => ⟨pointSet_mono inf_le_left h, pointSet_mono inf_le_right h⟩, fun h => ?_⟩
  exact (mem_pointSet_iff_supportCell h.1.1 h.1.2.1).2
    ⟨(mem_pointSet_iff_supportCell h.1.1 h.1.2.1).1 h.1,
      (mem_pointSet_iff_supportCell h.1.1 h.1.2.1).1 h.2⟩

omit [Fintype V] in
/-- The space of the complex of all faces of `η` is the closed cell of `η`. -/
theorem pointSet_Iic (η : V → NonemptyFinset W) : pointSet (LowerSet.Iic η) = cellSet η := by
  refine Set.Subset.antisymm (fun x hx => ?_)
    (cellSet_subset_pointSet (LowerSet.mem_Iic_iff.2 le_rfl))
  obtain ⟨θ, hθ, hx⟩ := mem_pointSet_iff_exists_cellSet.1 hx
  exact cellSet_mono (LowerSet.mem_Iic_iff.1 hθ) hx

omit [Fintype V] in
@[simp] theorem pointSet_bot : (⊥ : ProductComplex V W).pointSet = ∅ := by
  ext x
  simp [mem_pointSet_iff_exists_cellSet]

/-! ### The characteristic maps -/

/-- The characteristic map of a cell: a homeomorphism of the closed unit ball onto the closed
cell. -/
def cellMap {n : ℕ} (η : K.Cell n) : PartialEquiv (Fin n → ℝ) (V → W → ℝ) :=
  (exists_partialEquiv_cellSet η.2.2).choose

theorem cellMap_spec {n : ℕ} (η : K.Cell n) :
    (cellMap η).source = ball 0 1 ∧ (cellMap η).target = openCellSet η.1 ∧
      Continuous (cellMap η) ∧ Function.Injective (cellMap η) ∧
      ContinuousOn (cellMap η).symm (cellMap η).target ∧
      cellMap η '' closedBall 0 1 = cellSet η.1 :=
  (exists_partialEquiv_cellSet η.2.2).choose_spec

theorem cellMap_image_ball {n : ℕ} (η : K.Cell n) : cellMap η '' ball 0 1 = openCellSet η.1 := by
  rw [← (cellMap_spec η).1, (cellMap η).image_source_eq_target, (cellMap_spec η).2.1]

/-- The boundary of a cell lies in the union of the proper faces. -/
theorem exists_mem_cellSet_of_mem_sphere {n : ℕ} (η : K.Cell n) {y : Fin n → ℝ}
    (hy : y ∈ sphere 0 1) : ∃ m < n, ∃ θ : K.Cell m, cellMap η y ∈ cellSet θ.1 := by
  have hx : cellMap η y ∈ cellSet η.1 := by
    rw [← (cellMap_spec η).2.2.2.2.2]
    exact Set.mem_image_of_mem _ (sphere_subset_closedBall hy)
  have hle := supportCell_le hx
  have hlt : supportCell _ hx.2.1 < η.1 := lt_of_le_of_ne hle fun h => by
    have hx' : cellMap η y ∈ openCellSet η.1 := by
      have := mem_openCellSet_supportCell hx.1 hx.2.1
      rwa [h] at this
    rw [← cellMap_image_ball] at hx'
    obtain ⟨z, hz, h'⟩ := hx'
    rw [(cellMap_spec η).2.2.2.1 h', mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hy] at hz
    exact lt_irrefl _ hz
  refine ⟨_, (dim_strictMono hlt).trans_eq η.2.2, ⟨_, K.lower hle η.2.1, rfl⟩, ?_⟩
  exact openCellSet_subset_cellSet _ (mem_openCellSet_supportCell hx.1 hx.2.1)

/-! ### The CW structure -/

section Embedding

variable {Y : Type u} [TopologicalSpace Y] {j : Y → V → W → ℝ} (hj : IsEmbedding j) {C : Set Y}
  (hC : j '' C = K.pointSet)

include hC in
omit [Fintype V] [TopologicalSpace Y] in
theorem subset_range_of_image_eq {η : V → NonemptyFinset W} (hη : η ∈ K) :
    cellSet η ⊆ Set.range j :=
  ((cellSet_subset_pointSet hη).trans hC.ge).trans (Set.image_subset_range _ _)

include hC in
omit [Fintype V] [TopologicalSpace Y] in
theorem nonempty_of_image_eq {η : V → NonemptyFinset W} (hη : η ∈ K) : Nonempty Y := by
  obtain ⟨x, hx⟩ := cellSet_nonempty η
  obtain ⟨y, -⟩ := subset_range_of_image_eq hC hη hx
  exact ⟨y⟩

/-- The characteristic map of a cell as a map to a space embedded in `V → W → ℝ`. -/
def cellMapOf {n : ℕ} (η : K.Cell n) : PartialEquiv (Fin n → ℝ) Y :=
  letI : Nonempty Y := nonempty_of_image_eq hC η.2.1
  have h : ∀ x ∈ openCellSet η.1, j (Function.invFun j x) = x := fun _ hx =>
    Function.invFun_eq (subset_range_of_image_eq hC η.2.1 (openCellSet_subset_cellSet _ hx))
  { toFun := Function.invFun j ∘ cellMap η
    invFun := (cellMap η).symm ∘ j
    source := ball 0 1
    target := j ⁻¹' openCellSet η.1
    map_source' := fun y hy => by
      have hy' : cellMap η y ∈ openCellSet η.1 := cellMap_image_ball η ▸ Set.mem_image_of_mem _ hy
      rw [Set.mem_preimage, Function.comp_apply, h _ hy']
      exact hy'
    map_target' := fun x hx => by
      rw [Set.mem_preimage, ← (cellMap_spec η).2.1] at hx
      rw [← (cellMap_spec η).1]
      exact (cellMap η).map_target hx
    left_inv' := fun y hy => by
      have hy' : cellMap η y ∈ openCellSet η.1 := cellMap_image_ball η ▸ Set.mem_image_of_mem _ hy
      rw [Function.comp_apply, Function.comp_apply, h _ hy']
      exact (cellMap η).left_inv ((cellMap_spec η).1 ▸ hy)
    right_inv' := fun x hx => by
      rw [Set.mem_preimage, ← (cellMap_spec η).2.1] at hx
      rw [Function.comp_apply, Function.comp_apply, (cellMap η).right_inv hx]
      exact Function.leftInverse_invFun hj.injective x }

theorem apply_cellMapOf {n : ℕ} (η : K.Cell n) {y : Fin n → ℝ} (hy : y ∈ closedBall 0 1) :
    j (cellMapOf hj hC η y) = cellMap η y := by
  have hy' : cellMap η y ∈ cellSet η.1 := by
    rw [← (cellMap_spec η).2.2.2.2.2]
    exact Set.mem_image_of_mem _ hy
  have : Nonempty Y := nonempty_of_image_eq hC η.2.1
  exact Function.invFun_eq (subset_range_of_image_eq hC η.2.1 hy')

private theorem image_cellMapOf {n : ℕ} (η : K.Cell n) {B : Set (Fin n → ℝ)}
    (hB : B ⊆ closedBall 0 1) {S : Set (V → W → ℝ)} (hS : cellMap η '' B = S) :
    cellMapOf hj hC η '' B = j ⁻¹' S := by
  subst hS
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (apply_cellMapOf hj hC η (hB hy)).symm⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, hj.injective ((apply_cellMapOf hj hC η (hB hy)).trans h)⟩

theorem cellMapOf_image_closedBall {n : ℕ} (η : K.Cell n) :
    cellMapOf hj hC η '' closedBall 0 1 = j ⁻¹' cellSet η.1 :=
  image_cellMapOf hj hC η Set.Subset.rfl (cellMap_spec η).2.2.2.2.2

theorem cellMapOf_image_ball {n : ℕ} (η : K.Cell n) :
    cellMapOf hj hC η '' ball 0 1 = j ⁻¹' openCellSet η.1 :=
  image_cellMapOf hj hC η ball_subset_closedBall (cellMap_image_ball η)

variable (K) in
omit [Fintype W] in
theorem isEmpty_cell [Finite W] {n : ℕ} (hn : Fintype.card V * Nat.card W < n) :
    IsEmpty (K.Cell n) := by
  have : Fintype W := Fintype.ofFinite W
  refine ⟨fun η => ?_⟩
  have h₁ := η.2.2
  have h₂ : dim η.1 ≤ ∑ _v : V, Nat.card W := sum_le_sum fun v _ => (Nat.sub_le _ _).trans
    ((card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm)
  rw [sum_const, card_univ, smul_eq_mul] at h₂
  omega

/-- **The CW structure of a complex of products of simplices**, for a space `Y` with an embedding
`j` into the families of vectors and a subset `C` with image `K.pointSet`. The cells of dimension
`n` are the cells of `K` of dimension `n`. -/
@[instance_reducible]
def cwComplexOfEmbedding : CWComplex C :=
  CWComplex.mkFinite C K.Cell (fun _ => cellMapOf hj hC)
    (Filter.eventually_atTop.2 ⟨Fintype.card V * Nat.card W + 1, fun _ hn => isEmpty_cell K hn⟩)
    (fun _ => inferInstance) (fun _ _ => rfl)
    (fun _ η => hj.continuousOn_iff.2 <| (cellMap_spec η).2.2.1.continuousOn.congr fun _ hy =>
      apply_cellMapOf hj hC η hy)
    (fun _ η => by
      have h := (cellMap_spec η).2.2.2.2.1
      rw [(cellMap_spec η).2.1] at h
      exact h.comp hj.continuous.continuousOn fun _ hx => hx)
    (by
      rintro ⟨m, η⟩ - ⟨n, θ⟩ - hne
      simp only [Function.onFun, cellMapOf_image_ball]
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      have h := eq_of_mem_openCellSet hx hx'
      obtain rfl : m = n := η.2.2.symm.trans ((congrArg dim h).trans θ.2.2)
      rw [Subtype.ext h])
    (fun n η y hy => by
      obtain ⟨m, hm, θ, h⟩ := exists_mem_cellSet_of_mem_sphere η hy
      refine Set.mem_iUnion₂.2 ⟨m, hm, Set.mem_iUnion.2 ⟨θ, ?_⟩⟩
      rw [cellMapOf_image_closedBall, Set.mem_preimage,
        apply_cellMapOf hj hC η (sphere_subset_closedBall hy)]
      exact h)
    (by
      ext x
      simp only [cellMapOf_image_closedBall, Set.mem_iUnion, Set.mem_preimage]
      rw [← hj.injective.mem_set_image, hC, mem_pointSet_iff_exists_cellSet]
      exact ⟨fun ⟨_, η, h⟩ => ⟨η.1, η.2.1, h⟩, fun ⟨η, hη, h⟩ => ⟨_, ⟨η, hη, rfl⟩, h⟩⟩)

/-- The closed cells of the CW structure are the products of simplices. -/
theorem closedCell_eq {n : ℕ} (η : K.Cell n) :
    letI := cwComplexOfEmbedding hj hC
    closedCell (C := C) n η = j ⁻¹' cellSet η.1 := cellMapOf_image_closedBall hj hC η

/-- The open cells of the CW structure are the interiors of the products of simplices. -/
theorem openCell_eq {n : ℕ} (η : K.Cell n) :
    letI := cwComplexOfEmbedding hj hC
    openCell (C := C) n η = j ⁻¹' openCellSet η.1 := cellMapOf_image_ball hj hC η

theorem finite_cwComplexOfEmbedding :
    letI := cwComplexOfEmbedding hj hC
    RelCWComplex.Finite C := CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The CW structure is regular. -/
theorem isRegularCW_cwComplexOfEmbedding :
    letI := cwComplexOfEmbedding hj hC
    CW.IsRegularCW C := by
  let _ := cwComplexOfEmbedding hj hC
  refine ⟨fun n η y hy z hz h => (cellMap_spec (K := K) η).2.2.2.1 ?_⟩
  rw [← apply_cellMapOf hj hC η hy, ← apply_cellMapOf hj hC η hz]
  exact congrArg j h

/-- **Subcomplexes**: a complex `L ≤ K` gives the subcomplex with the cells of `L`. -/
def subcomplexOfLE (h : L ≤ K) :
    letI := cwComplexOfEmbedding hj hC
    RelCWComplex.Subcomplex C :=
  letI := cwComplexOfEmbedding hj hC
  { carrier := j ⁻¹' L.pointSet
    I := fun _ => {η | η.1 ∈ L}
    closed' := by
      have : L.pointSet = ⋃ η ∈ {η | η ∈ L}, cellSet η := by
        ext x
        simp [mem_pointSet_iff_exists_cellSet]
      rw [this]
      exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun η _ => isClosed_cellSet η).preimage
        hj.continuous
    union' := by
      ext x
      simp only [Set.empty_union, Set.mem_iUnion]
      constructor
      · rintro ⟨n, η, hx⟩
        rw [openCell_eq hj hC] at hx
        exact cellSet_subset_pointSet η.2 (openCellSet_subset_cellSet _ hx)
      · intro hx
        have h' := (mem_pointSet_iff_supportCell hx.1 hx.2.1).1 hx
        refine ⟨_, ⟨⟨_, h h', rfl⟩, h'⟩, ?_⟩
        rw [openCell_eq hj hC]
        exact mem_openCellSet_supportCell hx.1 hx.2.1 }

@[simp] theorem coe_subcomplexOfLE (h : L ≤ K) :
    letI := cwComplexOfEmbedding hj hC
    (subcomplexOfLE hj hC h : Set Y) = j ⁻¹' L.pointSet := rfl

end Embedding

variable (K) in
/-- **The CW structure of a complex of products of simplices** on its space. -/
instance cwComplex : CWComplex K.pointSet :=
  cwComplexOfEmbedding (j := id) .id (Set.image_id _)

instance finite_cwComplex : RelCWComplex.Finite K.pointSet :=
  finite_cwComplexOfEmbedding (j := id) .id (Set.image_id _)

instance isRegularCW_cwComplex : CW.IsRegularCW K.pointSet :=
  isRegularCW_cwComplexOfEmbedding (j := id) .id (Set.image_id _)

/-- The subcomplex of the space of `K` given by a smaller complex `L`. -/
def toSubcomplex (h : L ≤ K) : RelCWComplex.Subcomplex K.pointSet :=
  subcomplexOfLE (j := id) .id (Set.image_id _) h

@[simp] theorem coe_toSubcomplex (h : L ≤ K) : (toSubcomplex h : Set (V → W → ℝ)) = L.pointSet :=
  rfl

end TopComb.ProductComplex

/-! ### Hom complexes -/

namespace TopComb.HomComplex.HomSp

open ProductComplex

variable {V W : Type} [Fintype V] [Fintype W] {r : V → V → Prop} {s : W → W → Prop}

omit [Fintype V] in
theorem isEmbedding_pt : IsEmbedding (pt : HomSp r s → V → W → ℝ) :=
  IsEmbedding.subtypeVal (p := (· ∈ homRelSet r s))

omit [Fintype V] in
theorem image_pt_univ : (pt : HomSp r s → V → W → ℝ) '' Set.univ = pointSet (homCells r s) := by
  rw [Set.image_univ, ← homRelSet_eq_pointSet r s]
  exact Subtype.range_coe (s := homRelSet r s)

/-- **The CW structure of a Hom complex**: the space `HomSp r s` is a CW complex whose cells of
dimension `n` are the cells of `Hom(r, s)` of dimension `n`. -/
instance cwComplex : CWComplex (Set.univ : Set (HomSp r s)) :=
  cwComplexOfEmbedding isEmbedding_pt image_pt_univ

instance finite_cwComplex : RelCWComplex.Finite (Set.univ : Set (HomSp r s)) :=
  finite_cwComplexOfEmbedding isEmbedding_pt image_pt_univ

/-- The CW structure of a Hom complex is regular. -/
instance isRegularCW : CW.IsRegularCW (Set.univ : Set (HomSp r s)) :=
  isRegularCW_cwComplexOfEmbedding isEmbedding_pt image_pt_univ

/-- The cells of dimension `n` of the space `HomSp r s` are the cells of `Hom(r, s)` of dimension
`n`. -/
def cellEquiv (n : ℕ) : (homCells r s).Cell n ≃ CW.Cell (HomSp r s) n := Equiv.refl _

/-- The closed cells of the CW structure are the closed cells `HomSp.closedCell η`: the points `x`
whose vector at `v` is a convex combination of the elements of `η v`, for all `v`. -/
theorem closedCell_cellEquiv {n : ℕ} (η : (homCells r s).Cell n) :
    RelCWComplex.closedCell n (cellEquiv n η) = (HomSp.closedCell η.1 : Set (HomSp r s)) := by
  refine (closedCell_eq isEmbedding_pt image_pt_univ η).trans (Set.ext fun x => ?_)
  exact ⟨fun hx => hx.2.2, fun hx => ⟨x.pt_nonneg, x.sum_pt, hx⟩⟩

/-- A point lies in the open cell of `η` if and only if `η` is its cell, the family of the supports
of its vectors. -/
theorem mem_openCell_cellEquiv_iff {n : ℕ} (η : (homCells r s).Cell n) {x : HomSp r s} :
    x ∈ RelCWComplex.openCell n (cellEquiv n η) ↔ x.cell.1 = η.1 := by
  rw [show RelCWComplex.openCell n (cellEquiv n η) = _ from
    openCell_eq isEmbedding_pt image_pt_univ η]
  constructor
  · exact fun hx => funext fun v => Subtype.ext <| Finset.ext fun w => mem_cell.trans (hx.2.2 v w)
  · exact fun h => ⟨x.pt_nonneg, x.sum_pt, fun v w => by rw [← h, mem_cell]⟩

omit [Fintype V] in
theorem closedCell_subset_iff {η θ : HomCell r s} :
    (HomSp.closedCell η.1 : Set (HomSp r s)) ⊆ HomSp.closedCell θ.1 ↔ η ≤ θ := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := cell_surjective η
    exact mem_closedCell_iff.1 (h x.mem_closedCell_cell)
  · exact fun h x hx => mem_closedCell_iff.2 ((mem_closedCell_iff.1 hx).trans h)

/-- **The face poset of the CW complex `HomSp r s` is the poset of cells `HomCell r s`.** -/
def facePosetIso : HomCell r s ≃o CW.FacePoset (HomSp r s) where
  toEquiv := Equiv.ofBijective
    (fun η => ⟨HomSp.closedCell η.1, _, cellEquiv _ ⟨η.1, η.2, rfl⟩, closedCell_cellEquiv _⟩)
    ⟨fun η θ h => le_antisymm (closedCell_subset_iff.1 (congrArg Subtype.val h).le)
      (closedCell_subset_iff.1 (congrArg Subtype.val h).ge), by
      rintro ⟨_, n, i, rfl⟩
      exact ⟨⟨_, ((cellEquiv n).symm i).2.1⟩, Subtype.ext (closedCell_cellEquiv _).symm⟩⟩
  map_rel_iff' := closedCell_subset_iff

@[simp] theorem coe_facePosetIso (η : HomCell r s) :
    (facePosetIso η).1 = HomSp.closedCell η.1 := rfl

end TopComb.HomComplex.HomSp
