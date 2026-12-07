module

public import TopologicalFLM.Carrier
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Order.Preorder.Finite
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

@[expose] public section

/-!
# Closed cells and strong regularity

Cells are the actual mathlib CW cells. A facet is an inclusion-maximal
closed cell, even in a nonpure complex. A vertex is a zero-cell.
-/

noncomputable section
open Set Topology Metric
namespace TopologicalFLM.CW

variable (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev Cell (n : ℕ) := RelCWComplex.cell (univ : Set X) n
abbrev Vertex := Cell X 0
def closedCells : Set (Set X) := {S | ∃ n, ∃ i : Cell X n, RelCWComplex.closedCell n i = S}
abbrev Facet := {S // Maximal (· ∈ closedCells X) S}
abbrev Disk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)

variable {X}

def characteristic {n : ℕ} (i : Cell X n) (t : Disk n) : X := RelCWComplex.map n i t
def point (v : Vertex X) : X := RelCWComplex.map 0 v ![]

theorem singleton_vertex (v : Vertex X) : RelCWComplex.closedCell 0 v = {point v} :=
  RelCWComplex.closedCell_zero_eq_singleton

theorem point_inj : Function.Injective (point (X := X)) := by
  intro v w h
  apply RelCWComplex.closedCell_zero_injective (univ : Set X)
  rw [singleton_vertex, singleton_vertex, h]

/-- The strong intersection condition, together with embedded characteristic disks. -/
structure StrongRegular (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] : Prop where
  embedded : ∀ n (i : Cell X n), IsEmbedding (characteristic i)
  inter_cell : ∀ S ∈ closedCells X, ∀ T ∈ closedCells X, (S ∩ T).Nonempty → S ∩ T ∈ closedCells X

variable {τ : C(X, X)}

theorem StrongRegular.has_fixed_point (h : StrongRegular X) {S : Set X}
    (hs : S ∈ closedCells X) (hm : MapsTo τ S S) : ∃ x, τ x = x := by
  obtain ⟨n, i, rfl⟩ := hs
  have he : range (characteristic i) = RelCWComplex.closedCell n i := by
    ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.property, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
  rw [← he] at hm
  let e := (h.embedded n i).toHomeomorph
  let f : C(range (characteristic i), range (characteristic i)) :=
    ⟨fun x => ⟨τ x, hm x.property⟩, (τ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(Disk n, Disk n) := ⟨fun t => e.symm (f (e t)), by fun_prop⟩
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall _ zero_le_one g
  exact ⟨e y, congrArg Subtype.val (e.symm_apply_eq.mp hy)⟩

/-- The permutation can be given without a choice of enumeration or an
assumption that it preserves dimensions. -/
def PermutesCells (τ : C(X, X)) := ∀ S ∈ closedCells X, τ ⁻¹' S ∈ closedCells X

theorem StrongRegular.no_pair (h : StrongRegular X) (hi : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (hperm : PermutesCells τ) {S : Set X} (hs : S ∈ closedCells X)
    {x : X} (hx : x ∈ S) : τ x ∉ S := by
  intro hx'
  have hc := h.inter_cell S hs _ (hperm S hs) ⟨x, hx, hx'⟩
  have hm : MapsTo τ (S ∩ τ ⁻¹' S) (S ∩ τ ⁻¹' S) := by
    intro y hy
    exact ⟨hy.2, show τ (τ y) ∈ S from (hi y).symm ▸ hy.1⟩
  obtain ⟨z, hz⟩ := h.has_fixed_point hc hm
  exact hf z hz

variable [T2Space X]

private theorem dim_le {n m : ℕ} {i : Cell X n} {j : Cell X m}
    (h : RelCWComplex.closedCell n i ⊆ RelCWComplex.closedCell m j) : n ≤ m := by
  by_contra! hn
  have hn' : (m : ℕ∞) + 1 ≤ n := by exact_mod_cast hn
  exact disjoint_left.mp (RelCWComplex.disjoint_skeletonLT_openCell (j := i) hn')
    (RelCWComplex.closedCell_subset_skeletonLT m j (h (RelCWComplex.map_zero_mem_closedCell n i)))
    (RelCWComplex.map_zero_mem_openCell n i)

theorem StrongRegular.has_vertex (h : StrongRegular X) {S : Set X} (hs : S ∈ closedCells X) :
    ∃ v : Vertex X, point v ∈ S := by
  obtain ⟨n, i, rfl⟩ := hs
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨i, by simp [singleton_vertex]⟩
    | succ n =>
      obtain ⟨t, ht⟩ : (sphere (0 : Fin (n+1) → ℝ) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      let x := RelCWComplex.map (n+1) i t
      have hx : x ∈ RelCWComplex.cellFrontier (n+1) i := ⟨t, ht, rfl⟩
      have hx' : x ∈ RelCWComplex.closedCell (n+1) i := ⟨t, sphere_subset_closedBall ht, rfl⟩
      obtain ⟨B, hB⟩ := CWComplex.cellFrontier_subset_finite_closedCell (n+1) i
      obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (hB hx)
      obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hxm
      obtain ⟨k, l, hl⟩ := h.inter_cell _ ⟨_, i, rfl⟩ _ ⟨_, j, rfl⟩ ⟨x, hx', hxj⟩
      have hkm : k ≤ m := dim_le (i := l) (j := j) (by rw [hl]; exact inter_subset_right)
      obtain ⟨v, hv⟩ := ih k (hkm.trans_lt hm) l
      rw [hl] at hv
      exact ⟨v, hv.1⟩

theorem StrongRegular.vertex_perm (h : StrongRegular X) (hi : Function.Involutive τ)
    (hperm : PermutesCells τ) :
    ∃ s : Equiv.Perm (Vertex X), Function.Involutive s ∧ ∀ v, point (s v) = τ (point v) := by
  have he (v : Vertex X) : ∃ w : Vertex X, point w = τ (point v) := by
    have hx := hperm _ ⟨0, v, rfl⟩
    rw [singleton_vertex] at hx
    obtain ⟨w, hw⟩ := h.has_vertex hx
    change τ (point w) = point v at hw
    exact ⟨w, (hi _).symm.trans (congrArg τ hw)⟩
  choose s hs using he
  have hh : Function.Involutive s := fun v => point_inj (by rw [hs, hs, hi])
  exact ⟨Function.Involutive.toPerm s hh, hh, hs⟩

omit [T2Space X] in
theorem facet_perm (hi : Function.Involutive τ) (hperm : PermutesCells τ) :
    ∃ r : Equiv.Perm (Facet X), Function.Involutive r ∧ ∀ i, (r i).val = τ ⁻¹' i.val := by
  have h2 (S : Set X) : τ ⁻¹' (τ ⁻¹' S) = S := by ext x; simp only [mem_preimage, hi x]
  have he (i : Facet X) : Maximal (· ∈ closedCells X) (τ ⁻¹' i.val) := by
    refine ⟨hperm _ i.property.1, fun S hs hsub => ?_⟩
    have ht : i.val ⊆ τ ⁻¹' S := by rw [← h2 i.val]; exact preimage_mono hsub
    rw [← h2 S]
    exact preimage_mono (i.property.2 (hperm _ hs) ht)
  let r : Facet X → Facet X := fun i => ⟨τ ⁻¹' i.val, he i⟩
  have hh : Function.Involutive r := fun i => Subtype.ext (h2 i.val)
  exact ⟨Function.Involutive.toPerm r hh, hh, fun _ => rfl⟩

variable [RelCWComplex.Finite (univ : Set X)]

omit [T2Space X] in
theorem finite_cells : (closedCells X).Finite := by
  have : Finite (Σ n, Cell X n) := RelCWComplex.finite_iff_finite_cells.mp inferInstance
  apply (finite_range fun k : Σ n, Cell X n => RelCWComplex.closedCell k.1 k.2).subset
  rintro _ ⟨n,i,rfl⟩
  exact ⟨⟨n,i⟩, rfl⟩

instance finiteFacet : Finite (Facet X) :=
  (show {S | Maximal (· ∈ closedCells X) S}.Finite from finite_cells.subset (fun _ hs => hs.1)).to_subtype

instance finiteVertex : Finite (Vertex X) := RelCWComplex.FiniteType.finite_cell 0

omit [T2Space X] in
theorem facet_cover (x : X) : ∃ i : Facet X, x ∈ i.val := by
  have hx : x ∈ ⋃ (n : ℕ) (i : Cell X n), RelCWComplex.openCell n i := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ x
  obtain ⟨n, i, hi⟩ := mem_iUnion₂.mp hx
  obtain ⟨S, hS, hm⟩ := finite_cells.exists_le_maximal (show RelCWComplex.closedCell n i ∈ closedCells X from ⟨_, i, rfl⟩)
  exact ⟨⟨S, hm⟩, hS (RelCWComplex.openCell_subset_closedCell n i hi)⟩

omit [RelCWComplex.Finite (univ : Set X)] [T2Space X] in
theorem compact_facet (i : Facet X) : IsCompact i.val := by
  obtain ⟨n, j, hj⟩ := i.property.1
  rw [← hj]
  exact RelCWComplex.isCompact_closedCell

omit [T2Space X] in
theorem compact : CompactSpace X := by
  apply isCompact_univ_iff.mp
  have he : ⋃ i : Facet X, i.val = univ := iUnion_eq_univ_iff.mpr facet_cover
  rw [← he]
  exact isCompact_iUnion compact_facet

theorem StrongRegular.common_vertex (h : StrongRegular X) (x : X) :
    ∃ v : Vertex X, ∀ i : Facet X, x ∈ i.val → point v ∈ i.val := by
  let A := {S ∈ closedCells X | x ∈ S}
  have hfin : A.Finite := finite_cells.subset (fun _ hs => hs.1)
  obtain ⟨i, hi⟩ := facet_cover x
  obtain ⟨S, hmin⟩ := hfin.exists_minimal ⟨i.val, i.property.1, hi⟩
  obtain ⟨v, hv⟩ := h.has_vertex hmin.1.1
  refine ⟨v, fun j hj => ?_⟩
  have he : S ∩ j.val ∈ A := ⟨h.inter_cell _ hmin.1.1 _ j.property.1 ⟨x, hmin.1.2, hj⟩, hmin.1.2, hj⟩
  exact (hmin.2 he inter_subset_left hv).2

end TopologicalFLM.CW
