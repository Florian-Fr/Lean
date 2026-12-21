module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Logic.Small.Basic
public import TopComb.GCW.Adjunction

/-!
# Attaching equivariant cells

Let a topological group `G` act on a space `X`, and let `A ⊆ B ⊆ X`. A `TopComb.GCellAttachment`
of dimension `n` from `A` to `B` presents `B` as obtained from `A` by attaching a family of
equivariant `n`-cells `G/H_j × Dⁿ` (T. tom Dieck, *Transformation Groups*, II(1.3)), inside the
ambient `G`-space `X`:

* the disk `Dⁿ` is modelled by the cube `[-1, 1]ⁿ = TopComb.CubeDisk n`, the closed unit ball of the
  sup norm (the domain of the characteristic maps of Mathlib's `Topology.RelCWComplex`), with
  boundary the points of norm `1`;
* each cell `j` has a closed subgroup `H_j` (`isotropy j`) and a continuous map
  `φ_j : Dⁿ → X` with values fixed by `H_j` (`charMap j`). By the adjunction of II(1.3) between
  `G`-maps `G/H × Dⁿ → X` and maps `Dⁿ → X^H`, this is the characteristic map
  `G/H_j × Dⁿ → X, (gH_j, x) ↦ g • φ_j x` of the equivariant cell (`cellMap j`, which we use on
  `G × Dⁿ`);
* the boundary of each cell goes to `A`, the interior misses `A`, the characteristic maps are
  jointly injective on `∐ G/H_j × int Dⁿ` with image `B ∖ A`;
* the square of II(1.3) is a pushout of spaces: a subset `S ⊆ B` is closed as soon as `S ∩ A` and
  all preimages `{(g, x) | g • φ_j x ∈ S}` are closed (`isClosed_of`). Closedness is that of the
  ambient space `X`; for closed `A` this is the pushout topology of `B` (`isQuotientMap_total`),
  since `B` is then closed (`isClosed`).

Since `G × Dⁿ → G/H × Dⁿ` is an open quotient map, closedness of preimages in `G × Dⁿ` is
closedness in `G/H × Dⁿ`. The predicate `TopComb.IsGCellAttachment` asks for such a presentation
with index type in the universe of `X`; any presentation gives one (`isGCellAttachment`).

The open cells `G • φ_j(int Dⁿ)` (`openCell`) and closed cells `G • φ_j(Dⁿ)` (`closedCell`) are
defined here, together with the constructions used for relative `G`-CW complexes: no cells
(`empty`), one fixed point (`point`), the union of two attachments to the same space (`union`),
and moving the base to a smaller space containing the attaching maps (`restrictBase`). Maps and
homotopies out of `B` are continuous when they are so on `A` and on all cells
(`continuousOn_of`, `continuousOn_prod_of`).
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace TopComb

universe u v w w'

/-- The closed cube `[-1, 1]ⁿ`, the closed unit ball of the sup norm on `ℝⁿ`: the model of the
`n`-disk `Dⁿ`, as in Mathlib's CW complexes. Its boundary sphere is the set of points of norm
`1`. -/
abbrev CubeDisk (n : ℕ) : Type := closedBall (0 : Fin n → ℝ) 1

theorem CubeDisk.norm_le_one {n : ℕ} (x : CubeDisk n) : ‖(x : Fin n → ℝ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2

theorem CubeDisk.norm_lt_one_or_eq_one {n : ℕ} (x : CubeDisk n) :
    ‖(x : Fin n → ℝ)‖ < 1 ∨ ‖(x : Fin n → ℝ)‖ = 1 :=
  x.norm_le_one.lt_or_eq

/-- The center of the cube. -/
def CubeDisk.center (n : ℕ) : CubeDisk n := ⟨0, mem_closedBall_self zero_le_one⟩

@[simp] theorem CubeDisk.norm_center (n : ℕ) :
    ‖((CubeDisk.center n : CubeDisk n) : Fin n → ℝ)‖ = 0 :=
  norm_zero

instance (n : ℕ) : CompactSpace (CubeDisk n) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

instance : Subsingleton (CubeDisk 0) :=
  ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩

theorem CubeDisk.norm_eq_zero (x : CubeDisk 0) : ‖(x : Fin 0 → ℝ)‖ = 0 := by
  rw [Subsingleton.elim (x : Fin 0 → ℝ) 0, norm_zero]

/-- A function on `W × B` for a subset `B` is continuous on `univ ×ˢ B` exactly when it is
continuous on the product `W × B` of `W` with the subspace `B`. -/
theorem continuousOn_univ_prod_iff {W Y Z : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : W × Y → Z} {B : Set Y} :
    ContinuousOn F (univ ×ˢ B) ↔ Continuous fun p : W × B ↦ F (p.1, p.2) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e : ↥(univ ×ˢ B) ≃ₜ W × B :=
    (Homeomorph.Set.prod univ B).trans ((Homeomorph.Set.univ W).prodCongr (Homeomorph.refl B))
  exact (e.symm.comp_continuous_iff' (f := (univ ×ˢ B).domRestrict F)).symm

/-- A function on `W × Σ i, Y i` is continuous when it is so on each `W × Y i`. -/
theorem continuous_prod_sigma_iff {W Z : Type*} {ι : Type*} {Y : ι → Type*}
    [TopologicalSpace W] [∀ i, TopologicalSpace (Y i)] [TopologicalSpace Z]
    {F : W × (Σ i, Y i) → Z} :
    Continuous F ↔ ∀ i, Continuous fun p : W × Y i ↦ F (p.1, ⟨i, p.2⟩) := by
  refine ⟨fun h i ↦ h.comp (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)),
    fun h ↦ ?_⟩
  let e : W × (Σ i, Y i) ≃ₜ Σ i, Y i × W :=
    (Homeomorph.prodComm W (Σ i, Y i)).trans (Homeomorph.sigmaProdDistrib)
  have : F = (fun q : Σ i, Y i × W ↦ F (q.2.2, ⟨q.1, q.2.1⟩)) ∘ e := by
    funext p
    rcases p with ⟨w, i, y⟩
    rfl
  rw [this]
  exact (continuous_sigma fun i ↦ (h i).comp continuous_swap).comp e.continuous

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

variable (G) in
/-- A presentation of `B` as obtained from `A` by attaching a family of equivariant `n`-cells
`G/H_j × Dⁿ` (tom Dieck II(1.3)), inside the ambient `G`-space `X`. See the module docstring. -/
structure GCellAttachment (A B : Set X) (n : ℕ) : Type (max u v (w + 1)) where
  /-- The index set of the cells. -/
  ι : Type w
  /-- The subgroup `H_j` of the cell `G/H_j × Dⁿ`. -/
  isotropy : ι → Subgroup G
  isClosed_isotropy : ∀ j, IsClosed (isotropy j : Set G)
  /-- The map `φ_j : Dⁿ → X^{H_j}`; the characteristic map is `(gH_j, x) ↦ g • φ_j x`. -/
  charMap : ι → C(CubeDisk n, X)
  smul_charMap : ∀ j, ∀ h ∈ isotropy j, ∀ x, h • charMap j x = charMap j x
  subset : A ⊆ B
  smul_mem_base : ∀ (g : G), ∀ a ∈ A, g • a ∈ A
  smul_charMap_mem : ∀ j (g : G) x, g • charMap j x ∈ B
  charMap_mem_base : ∀ j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → charMap j x ∈ A
  charMap_notMem_base : ∀ j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ < 1 → charMap j x ∉ A
  injective : ∀ {j j' : ι} {g g' : G} {x x' : CubeDisk n}, ‖(x : Fin n → ℝ)‖ < 1 →
    ‖(x' : Fin n → ℝ)‖ < 1 → g • charMap j x = g' • charMap j' x' →
      j = j' ∧ x = x' ∧ g⁻¹ * g' ∈ isotropy j
  exists_eq : ∀ y ∈ B, y ∉ A →
    ∃ j, ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ < 1 ∧ g • charMap j x = y
  isClosed_of : ∀ S ⊆ B, IsClosed (S ∩ A) →
    (∀ j, IsClosed {p : G × CubeDisk n | p.1 • charMap j p.2 ∈ S}) → IsClosed S

variable (G) in
/-- `B` is obtained from `A` by attaching equivariant `n`-cells (tom Dieck II(1.3)): some
`TopComb.GCellAttachment` exists, with index type in the universe of `X`. The cells are not part
of the data. -/
def IsGCellAttachment (A B : Set X) (n : ℕ) : Prop :=
  Nonempty (GCellAttachment.{u, v, u} G A B n)

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)

/-- The equivariant characteristic map `G × Dⁿ → X, (g, x) ↦ g • φ_j x` of the cell `j`. -/
def cellMap (j : c.ι) (p : G × CubeDisk n) : X := p.1 • c.charMap j p.2

theorem cellMap_apply (j : c.ι) (p : G × CubeDisk n) : c.cellMap j p = p.1 • c.charMap j p.2 := rfl

theorem continuous_cellMap [ContinuousSMul G X] (j : c.ι) : Continuous (c.cellMap j) :=
  continuous_fst.smul ((c.charMap j).continuous.comp continuous_snd)

/-- The open cell `G • φ_j(int Dⁿ)`. -/
def openCell (j : c.ι) : Set X :=
  {y | ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ < 1 ∧ g • c.charMap j x = y}

/-- The closed cell `G • φ_j(Dⁿ)`, the image of the characteristic map. -/
def closedCell (j : c.ι) : Set X := range (c.cellMap j)

theorem smul_charMap_mem_openCell (j : c.ι) (g : G) {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ < 1) : g • c.charMap j x ∈ c.openCell j :=
  ⟨g, x, hx, rfl⟩

theorem openCell_subset_closedCell (j : c.ι) : c.openCell j ⊆ c.closedCell j := by
  rintro _ ⟨g, x, -, rfl⟩
  exact ⟨(g, x), rfl⟩

theorem openCell_nonempty (j : c.ι) : (c.openCell j).Nonempty :=
  ⟨_, c.smul_charMap_mem_openCell j 1 (x := CubeDisk.center n) (by simp)⟩

include c in
theorem smul_mem_base_iff {g : G} {y : X} : g • y ∈ A ↔ y ∈ A :=
  ⟨fun h ↦ by simpa using c.smul_mem_base g⁻¹ _ h, c.smul_mem_base g y⟩

include c in
theorem smul_mem {g : G} {y : X} (hy : y ∈ B) : g • y ∈ B := by
  by_cases hyA : y ∈ A
  · exact c.subset (c.smul_mem_base g y hyA)
  · obtain ⟨j, g', x, -, rfl⟩ := c.exists_eq y hy hyA
    rw [smul_smul]
    exact c.smul_charMap_mem j _ x

theorem charMap_mem (j : c.ι) (x : CubeDisk n) : c.charMap j x ∈ B := by
  simpa using c.smul_charMap_mem j 1 x

theorem cellMap_mem (j : c.ι) (p : G × CubeDisk n) : c.cellMap j p ∈ B :=
  c.smul_charMap_mem j p.1 p.2

theorem closedCell_subset (j : c.ι) : c.closedCell j ⊆ B := by
  rintro _ ⟨p, rfl⟩
  exact c.cellMap_mem j p

theorem openCell_subset (j : c.ι) : c.openCell j ⊆ B :=
  (c.openCell_subset_closedCell j).trans (c.closedCell_subset j)

/-- A point of a characteristic map lies in `A` exactly when it comes from the boundary. -/
theorem smul_charMap_mem_base_iff (j : c.ι) (g : G) (x : CubeDisk n) :
    g • c.charMap j x ∈ A ↔ ‖(x : Fin n → ℝ)‖ = 1 := by
  rw [c.smul_mem_base_iff]
  refine ⟨fun h ↦ ?_, c.charMap_mem_base j x⟩
  by_contra hx
  exact c.charMap_notMem_base j x ((CubeDisk.norm_lt_one_or_eq_one x).resolve_right hx) h

theorem cellMap_mem_base_iff (j : c.ι) (p : G × CubeDisk n) :
    c.cellMap j p ∈ A ↔ ‖(p.2 : Fin n → ℝ)‖ = 1 :=
  c.smul_charMap_mem_base_iff j p.1 p.2

theorem openCell_disjoint_base (j : c.ι) : Disjoint (c.openCell j) A := by
  rw [disjoint_left]
  rintro _ ⟨g, x, hx, rfl⟩ h
  exact hx.ne ((c.smul_charMap_mem_base_iff j g x).1 h)

theorem mem_openCell_iff_of_norm_lt_one {j j' : c.ι} {g : G} {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ < 1) : g • c.charMap j x ∈ c.openCell j' ↔ j = j' := by
  refine ⟨fun ⟨g', x', hx', h⟩ ↦ (c.injective hx hx' h.symm).1, ?_⟩
  rintro rfl
  exact c.smul_charMap_mem_openCell j g hx

theorem disjoint_openCell {j j' : c.ι} (h : j ≠ j') : Disjoint (c.openCell j) (c.openCell j') := by
  rw [disjoint_left]
  rintro _ ⟨g, x, hx, rfl⟩ h'
  exact h ((c.mem_openCell_iff_of_norm_lt_one hx).1 h')

theorem openCell_injective : Function.Injective c.openCell := by
  intro j j' h
  by_contra hne
  obtain ⟨y, hy⟩ := c.openCell_nonempty j
  exact disjoint_left.1 (c.disjoint_openCell hne) hy (h ▸ hy)

theorem exists_mem_openCell {y : X} (hy : y ∈ B) (hyA : y ∉ A) : ∃ j, y ∈ c.openCell j := by
  obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy hyA
  exact ⟨j, c.smul_charMap_mem_openCell j g hx⟩

/-- `B` is the union of `A` and the open cells. -/
theorem eq_union_iUnion_openCell : B = A ∪ ⋃ j, c.openCell j := by
  refine Subset.antisymm (fun y hy ↦ ?_) (union_subset c.subset (iUnion_subset c.openCell_subset))
  by_cases hyA : y ∈ A
  · exact .inl hyA
  · obtain ⟨j, hj⟩ := c.exists_mem_openCell hy hyA
    exact .inr (mem_iUnion.2 ⟨j, hj⟩)

theorem smul_mem_openCell_iff {j : c.ι} {g : G} {y : X} :
    g • y ∈ c.openCell j ↔ y ∈ c.openCell j := by
  constructor
  · rintro ⟨g', x, hx, h⟩
    refine ⟨g⁻¹ * g', x, hx, ?_⟩
    rw [mul_smul, h, inv_smul_smul]
  · rintro ⟨g', x, hx, rfl⟩
    exact ⟨g * g', x, hx, (mul_smul _ _ _)⟩

/-- Points of the interiors of the cells determine the cell, the point of the disk, and the
group element up to the isotropy group. -/
theorem smul_charMap_eq_iff {j j' : c.ι} {g g' : G} {x x' : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ < 1) (hx' : ‖(x' : Fin n → ℝ)‖ < 1) :
    g • c.charMap j x = g' • c.charMap j' x' ↔ j = j' ∧ x = x' ∧ g⁻¹ * g' ∈ c.isotropy j := by
  refine ⟨c.injective hx hx', ?_⟩
  rintro ⟨rfl, rfl, h⟩
  conv_lhs => rw [← c.smul_charMap j _ h x]
  rw [smul_smul, mul_inv_cancel_left]

include c in
/-- `B` is closed when `A` is. -/
theorem isClosed (hA : IsClosed A) : IsClosed B :=
  c.isClosed_of B Subset.rfl (by rwa [inter_eq_right.2 c.subset])
    fun j ↦ by simp [c.smul_charMap_mem]

/-- A criterion for subsets of `B` with closed complement in `B`: their trace on `A` has closed
complement in `A`, and their preimages under the characteristic maps are open. -/
theorem isClosed_diff_of {U : Set X} (hUA : IsClosed (A \ U))
    (hU : ∀ j, IsOpen {p : G × CubeDisk n | c.cellMap j p ∈ U}) : IsClosed (B \ U) := by
  refine c.isClosed_of _ sdiff_subset ?_ fun j ↦ ?_
  · have : (B \ U) ∩ A = A \ U := by
      ext y
      exact ⟨fun ⟨⟨_, h⟩, h'⟩ ↦ ⟨h', h⟩, fun ⟨h, h'⟩ ↦ ⟨⟨c.subset h, h'⟩, h⟩⟩
    rwa [this]
  · have : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ B \ U} =
        {p | c.cellMap j p ∈ U}ᶜ := by
      ext p
      simp [cellMap, c.smul_charMap_mem]
    rw [this]
    exact (hU j).isClosed_compl

section Topology

/-- The map `A ⊔ ∐_j G × Dⁿ → B` of the pushout square II(1.3). -/
def total : A ⊕ (Σ _ : c.ι, G × CubeDisk n) → B
  | .inl a => ⟨a, c.subset a.2⟩
  | .inr p => ⟨c.cellMap p.1 p.2, c.cellMap_mem p.1 p.2⟩

theorem total_surjective : Function.Surjective c.total := by
  rintro ⟨y, hy⟩
  by_cases hyA : y ∈ A
  · exact ⟨.inl ⟨y, hyA⟩, rfl⟩
  · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq y hy hyA
    exact ⟨.inr ⟨j, g, x⟩, rfl⟩

variable [ContinuousSMul G X]

theorem continuous_total : Continuous c.total :=
  continuous_sum_dom.2 ⟨continuous_subtype_val.subtype_mk _,
    continuous_sigma fun j ↦ (c.continuous_cellMap j).subtype_mk _⟩

/-- For closed `A`, `B` carries the pushout topology of II(1.3): the map
`A ⊔ ∐_j G × Dⁿ → B` is a quotient map. -/
theorem isQuotientMap_total (hA : IsClosed A) : IsQuotientMap c.total := by
  refine isQuotientMap_iff_isClosed.2 ⟨c.total_surjective, fun S ↦
    ⟨fun h ↦ h.preimage c.continuous_total, fun h ↦ ?_⟩⟩
  have hT : IsClosed ((↑) '' S : Set X) := by
    refine c.isClosed_of _ (by rintro _ ⟨b, -, rfl⟩; exact b.2) ?_ fun j ↦ ?_
    · have : ((↑) '' S : Set X) ∩ A = (↑) '' (Sum.inl ⁻¹' (c.total ⁻¹' S) : Set A) := by
        ext y
        constructor
        · rintro ⟨⟨b, hb, rfl⟩, hy⟩
          exact ⟨⟨b, hy⟩, hb, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨_, ha, rfl⟩, a.2⟩
      rw [this]
      exact hA.isClosedMap_subtype_val _ (h.preimage continuous_inl)
    · have : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ ((↑) '' S : Set X)} =
          (fun p ↦ Sum.inr ⟨j, p⟩) ⁻¹' (c.total ⁻¹' S) := by
        ext p
        constructor
        · rintro ⟨b, hb, hbp⟩
          have : b = c.total (.inr ⟨j, p⟩) := Subtype.ext hbp
          simpa [← this] using hb
        · intro hp
          exact ⟨_, hp, rfl⟩
      rw [this]
      exact h.preimage (continuous_inr.comp continuous_sigmaMk)
  have : S = (↑) ⁻¹' ((↑) '' S : Set X) := (Subtype.val_injective.preimage_image S).symm
  rw [this]
  exact hT.preimage continuous_subtype_val

/-- A function continuous on `A` and on all cells is continuous on `B` (for closed `A`). -/
theorem continuousOn_of (hA : IsClosed A) {Z : Type*} [TopologicalSpace Z] {F : X → Z}
    (hFA : ContinuousOn F A) (hF : ∀ j, Continuous (F ∘ c.cellMap j)) : ContinuousOn F B := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (c.isQuotientMap_total hA).continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact hFA.domRestrict
  · exact continuous_sigma fun j ↦ hF j

/-- A homotopy (or a function on `W × B` for a locally compact `W`) continuous on `W × A` and on
`W × (G × Dⁿ)` through each cell is continuous on `W × B` (for closed `A`): the cylinder on the
pushout square II(1.3) is a pushout square. -/
theorem continuousOn_prod_of (hA : IsClosed A) {W Z : Type*} [TopologicalSpace W]
    [LocallyCompactSpace W] [TopologicalSpace Z] {F : W × X → Z}
    (hFA : ContinuousOn F (univ ×ˢ A))
    (hF : ∀ j, Continuous fun q : W × (G × CubeDisk n) ↦ F (q.1, c.cellMap j q.2)) :
    ContinuousOn F (univ ×ˢ B) := by
  rw [continuousOn_univ_prod_iff]
  refine (c.isQuotientMap_total hA).continuous_lift_prod_right
    (continuous_prod_sum_iff.2 ⟨?_, ?_⟩)
  · exact continuousOn_univ_prod_iff.1 hFA
  · exact continuous_prod_sigma_iff.2 fun j ↦ hF j

end Topology

/-- The same cells, indexed by another type. -/
@[simps]
def reindex {ι' : Type w'} (e : ι' ≃ c.ι) : GCellAttachment.{u, v, w'} G A B n where
  ι := ι'
  isotropy j := c.isotropy (e j)
  isClosed_isotropy j := c.isClosed_isotropy (e j)
  charMap j := c.charMap (e j)
  smul_charMap j := c.smul_charMap (e j)
  subset := c.subset
  smul_mem_base := c.smul_mem_base
  smul_charMap_mem j := c.smul_charMap_mem (e j)
  charMap_mem_base j := c.charMap_mem_base (e j)
  charMap_notMem_base j := c.charMap_notMem_base (e j)
  injective hx hx' h := by
    obtain ⟨h1, h2, h3⟩ := c.injective hx hx' h
    exact ⟨e.injective h1, h2, h3⟩
  exists_eq y hy hyA := by
    obtain ⟨j, g, x, hx, h⟩ := c.exists_eq y hy hyA
    exact ⟨e.symm j, g, x, hx, by simpa using h⟩
  isClosed_of S hS hSA hS' := c.isClosed_of S hS hSA fun j ↦ by simpa using hS' (e.symm j)

include c in
/-- Any presentation by attaching cells gives `IsGCellAttachment`: the cells are indexed by the
open cells, a set of subsets of `X`. -/
theorem isGCellAttachment : IsGCellAttachment G A B n := by
  have : Small.{u} c.ι := small_of_injective c.openCell_injective
  exact ⟨c.reindex (equivShrink c.ι).symm⟩

variable (G) in
/-- Attaching no cells. -/
@[simps]
def empty (A : Set X) (hA : ∀ (g : G), ∀ a ∈ A, g • a ∈ A) (n : ℕ) :
    GCellAttachment.{u, v, w} G A A n where
  ι := PEmpty
  isotropy j := j.elim
  isClosed_isotropy j := j.elim
  charMap j := j.elim
  smul_charMap j := j.elim
  subset := Subset.rfl
  smul_mem_base := hA
  smul_charMap_mem j := j.elim
  charMap_mem_base j := j.elim
  charMap_notMem_base j := j.elim
  injective {j} := j.elim
  exists_eq _ hy hyA := absurd hy hyA
  isClosed_of S hS hSA _ := by rwa [inter_eq_left.2 hS] at hSA

variable (G) in
/-- A `G`-fixed point with closed singleton is obtained from `∅` by attaching one `0`-cell of
type `G/G`. -/
@[simps]
def point (x₀ : X) (hfix : ∀ g : G, g • x₀ = x₀) (hx₀ : IsClosed ({x₀} : Set X)) :
    GCellAttachment.{u, v, w} G ∅ {x₀} 0 where
  ι := PUnit
  isotropy _ := ⊤
  isClosed_isotropy _ := by simp
  charMap _ := ContinuousMap.const _ x₀
  smul_charMap _ h _ _ := hfix h
  subset := empty_subset _
  smul_mem_base _ _ h := h.elim
  smul_charMap_mem _ g _ := hfix g
  charMap_mem_base _ x hx := by simp [CubeDisk.norm_eq_zero x] at hx
  charMap_notMem_base _ _ _ := notMem_empty _
  injective _ _ _ := ⟨rfl, Subsingleton.elim _ _, Subgroup.mem_top _⟩
  exists_eq y hy _ := ⟨PUnit.unit, 1, CubeDisk.center 0, by simp, by simpa using hy.symm⟩
  isClosed_of S hS _ _ := by
    rcases subset_singleton_iff_eq.1 hS with rfl | rfl
    · exact isClosed_empty
    · exact hx₀

/-- Two attachments of cells to the same space with disjoint new parts give an attachment of the
union of the two families of cells. -/
@[simps]
def union {B₁ B₂ : Set X} (c₁ : GCellAttachment.{u, v, w} G A B₁ n)
    (c₂ : GCellAttachment.{u, v, w'} G A B₂ n) (h : B₁ ∩ B₂ ⊆ A) :
    GCellAttachment.{u, v, max w w'} G A (B₁ ∪ B₂) n where
  ι := c₁.ι ⊕ c₂.ι
  isotropy := Sum.elim c₁.isotropy c₂.isotropy
  isClosed_isotropy j := by cases j <;> simp [c₁.isClosed_isotropy, c₂.isClosed_isotropy]
  charMap := Sum.elim c₁.charMap c₂.charMap
  smul_charMap j := by
    cases j with
    | inl j => exact c₁.smul_charMap j
    | inr j => exact c₂.smul_charMap j
  subset := c₁.subset.trans subset_union_left
  smul_mem_base := c₁.smul_mem_base
  smul_charMap_mem j g x := by
    cases j with
    | inl j => exact .inl (c₁.smul_charMap_mem j g x)
    | inr j => exact .inr (c₂.smul_charMap_mem j g x)
  charMap_mem_base j x hx := by
    cases j with
    | inl j => exact c₁.charMap_mem_base j x hx
    | inr j => exact c₂.charMap_mem_base j x hx
  charMap_notMem_base j x hx := by
    cases j with
    | inl j => exact c₁.charMap_notMem_base j x hx
    | inr j => exact c₂.charMap_notMem_base j x hx
  injective {j j' g g' x x'} hx hx' hxx' := by
    cases j with
    | inl j =>
      cases j' with
      | inl j' =>
        obtain ⟨rfl, h2, h3⟩ := c₁.injective hx hx' hxx'
        exact ⟨rfl, h2, h3⟩
      | inr j' =>
        refine absurd (h ⟨c₁.smul_charMap_mem j g x, ?_⟩)
          ((c₁.smul_charMap_mem_base_iff j g x).not.2 hx.ne)
        exact hxx' ▸ c₂.smul_charMap_mem j' g' x'
    | inr j =>
      cases j' with
      | inl j' =>
        refine absurd (h ⟨?_, c₂.smul_charMap_mem j g x⟩)
          ((c₂.smul_charMap_mem_base_iff j g x).not.2 hx.ne)
        exact hxx' ▸ c₁.smul_charMap_mem j' g' x'
      | inr j' =>
        obtain ⟨rfl, h2, h3⟩ := c₂.injective hx hx' hxx'
        exact ⟨rfl, h2, h3⟩
  exists_eq y hy hyA := by
    rcases hy with hy | hy
    · obtain ⟨j, g, x, hx, h⟩ := c₁.exists_eq y hy hyA
      exact ⟨.inl j, g, x, hx, h⟩
    · obtain ⟨j, g, x, hx, h⟩ := c₂.exists_eq y hy hyA
      exact ⟨.inr j, g, x, hx, h⟩
  isClosed_of S hS hSA hS' := by
    have h₁ : IsClosed (S ∩ B₁) := by
      refine c₁.isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
      · rwa [inter_assoc, inter_eq_right.2 c₁.subset]
      · simpa [c₁.smul_charMap_mem] using hS' (.inl j)
    have h₂ : IsClosed (S ∩ B₂) := by
      refine c₂.isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
      · rwa [inter_assoc, inter_eq_right.2 c₂.subset]
      · simpa [c₂.smul_charMap_mem] using hS' (.inr j)
    rw [← inter_eq_left.2 hS, inter_union_distrib_left]
    exact h₁.union h₂

/-- If the attaching maps land in a smaller invariant subspace `A' ⊆ A`, then `A' ∪ (B ∖ A)` is
obtained from `A'` by attaching the same cells. -/
@[simps]
def restrictBase {A' : Set X} (hA' : A' ⊆ A) (hA'G : ∀ (g : G), ∀ a ∈ A', g • a ∈ A')
    (hsph : ∀ j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → c.charMap j x ∈ A') :
    GCellAttachment.{u, v, w} G A' (A' ∪ (B \ A)) n where
  ι := c.ι
  isotropy := c.isotropy
  isClosed_isotropy := c.isClosed_isotropy
  charMap := c.charMap
  smul_charMap := c.smul_charMap
  subset := subset_union_left
  smul_mem_base := hA'G
  smul_charMap_mem j g x := by
    rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
    · exact .inr ⟨c.smul_charMap_mem j g x, (c.smul_charMap_mem_base_iff j g x).not.2 hx.ne⟩
    · exact .inl (hA'G g _ (hsph j x hx))
  charMap_mem_base := hsph
  charMap_notMem_base j x hx h := c.charMap_notMem_base j x hx (hA' h)
  injective := c.injective
  exists_eq y hy hyA' := by
    rcases hy with hy | hy
    · exact absurd hy hyA'
    · exact c.exists_eq y hy.1 hy.2
  isClosed_of S hS hSA' hS' := by
    refine c.isClosed_of S (hS.trans (union_subset (hA'.trans c.subset) sdiff_subset)) ?_ hS'
    have : S ∩ A = S ∩ A' := by
      ext y
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hA' h2⟩⟩
      rcases hS h1 with h | h
      exacts [h, absurd h2 h.2]
    rwa [this]

end GCellAttachment

/-! ### Equivariant maps out of `G/H × Z` -/

section OrbitMaps

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- tom Dieck, p. 97: `G`-maps `G/H × Z → X` (with `G` acting on `G/H`) correspond to maps
`Z → X^H`, by `Φ ↦ (z ↦ Φ (H, z))` and `φ ↦ ((gH, z) ↦ g • φ z)`. -/
def orbitProdEquiv (H : Subgroup G) (Z : Type*) [TopologicalSpace Z] :
    {Φ : C((G ⧸ H) × Z, X) // ∀ (g : G) (q : G ⧸ H) (z : Z), Φ (g • q, z) = g • Φ (q, z)} ≃
      {φ : C(Z, X) // ∀ h ∈ H, ∀ z, h • φ z = φ z} where
  toFun Φ := ⟨⟨fun z ↦ Φ.1 (((1 : G) : G ⧸ H), z), by fun_prop⟩, fun h hh z ↦ by
    change h • Φ.1 (((1 : G) : G ⧸ H), z) = Φ.1 (((1 : G) : G ⧸ H), z)
    rw [← Φ.2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    congr 2
    exact QuotientGroup.eq.2 (by simpa using hh)⟩
  invFun φ := ⟨⟨fun p ↦ Quotient.liftOn' p.1 (fun g ↦ g • φ.1 p.2) fun g g' hgg' ↦ by
      have : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hgg'
      change g • φ.1 p.2 = g' • φ.1 p.2
      conv_lhs => rw [← φ.2 _ this p.2, smul_smul, mul_inv_cancel_left],
    (QuotientGroup.isOpenQuotientMap_mk.prodMap
      (IsOpenQuotientMap.id (X := Z))).continuous_comp_iff.1
      (continuous_fst.smul (φ.1.continuous.comp continuous_snd))⟩, fun g q z ↦ by
    induction q using QuotientGroup.induction_on with
    | H g' =>
      change (g * g') • φ.1 z = g • g' • φ.1 z
      rw [mul_smul]⟩
  left_inv Φ := by
    refine Subtype.ext (ContinuousMap.ext fun ⟨q, z⟩ ↦ ?_)
    induction q using QuotientGroup.induction_on with
    | H g =>
      change g • Φ.1 (((1 : G) : G ⧸ H), z) = Φ.1 ((g : G ⧸ H), z)
      rw [← Φ.2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  right_inv φ := Subtype.ext (ContinuousMap.ext fun z ↦ one_smul G (φ.1 z))

end OrbitMaps

end TopComb
