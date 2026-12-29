module

public import TopComb.TernaryGraphs.Triangle

/-! # Sections of independence complexes -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {W X Y : Finset V} {v : V}

/-- Faces of the independence complex induced on `W`, including the empty set. -/
def indep (G : SimpleGraph V) (W : Finset V) : Set (Finset V) :=
  {s | s ⊆ W ∧ G.IsIndepSet s}

/-- Independent extensions of `X` avoiding `Y`, with the prescribed set removed. -/
def minor (G : SimpleGraph V) (W X Y : Finset V) : Set (Finset V) :=
  {s | Disjoint X s ∧ Disjoint Y s ∧ X ∪ s ∈ indep G W}

omit [LinearOrder V] in
theorem lower_indep (G : SimpleGraph V) (W : Finset V) : IsLowerSet (indep G W) := by
  intro s t ht hs
  exact ⟨ht.trans hs.1, fun _ hx _ hy => hs.2 (ht hx) (ht hy)⟩

theorem lower_minor (G : SimpleGraph V) (W X Y : Finset V) :
    IsLowerSet (minor G W X Y) := by
  intro s t ht hs
  exact ⟨hs.1.mono_right ht, hs.2.1.mono_right ht,
    lower_indep _ _ (union_subset_union (Subset.refl _) ht) hs.2.2⟩

theorem minor_base (G : SimpleGraph V) (W) : minor G W ∅ ∅ = indep G W := by
  ext s
  simp [minor]

theorem minor_link (G : SimpleGraph V) (W) (hx : v ∉ X) (hy : v ∉ Y) :
    vertexLink (minor G W X Y) v = minor G W (insert v X) Y := by
  ext s
  simp [minor, mem_vertexLink, disjoint_insert_right, disjoint_insert_left, hx, hy,
    insert_union, union_insert, and_assoc]

theorem minor_delete (G : SimpleGraph V) (W X Y) (v) :
    vertexDeletion (minor G W X Y) v = minor G W X (insert v Y) := by
  ext s
  simp [minor, mem_vertexDeletion, disjoint_insert_left, and_comm, and_left_comm, and_assoc]

theorem minor_empty (Y) (h : X ∉ indep G W) : minor G W X Y = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hs =>
    h (lower_indep _ _ subset_union_left hs.2.2)

theorem minor_edge (W X Y) {u v} (h : G.Adj u v) :
    minor G W (insert u (insert v X)) Y = ∅ := by
  apply minor_empty
  intro he
  exact he.2 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) h.ne h

/-- Except for an impossible prescription, a section is an induced subcomplex. -/
theorem minor_induced (Y) (h : X ∈ indep G W) :
    ∃ T ⊆ W, Disjoint X T ∧ Disjoint Y T ∧ minor G W X Y = indep G T := by
  classical
  let T := W.filter (fun v => v ∉ X ∧ v ∉ Y ∧ ∀ u ∈ X, ¬ G.Adj u v)
  have hx : Disjoint X T := disjoint_left.mpr fun _ hu hv => (mem_filter.mp hv).2.1 hu
  have hy : Disjoint Y T := disjoint_left.mpr fun _ hu hv => (mem_filter.mp hv).2.2.1 hu
  refine ⟨T, filter_subset _ _, hx, hy, ?_⟩
  ext s
  constructor
  · rintro ⟨hx', hy', hs⟩
    refine ⟨fun v hv => mem_filter.mpr ⟨hs.1 (mem_union_right _ hv),
      fun he => disjoint_left.mp hx' he hv, fun he => disjoint_left.mp hy' he hv, ?_⟩,
      (lower_indep _ _ subset_union_right hs).2⟩
    exact fun u hu he => hs.2 (mem_union_left _ hu) (mem_union_right _ hv) he.ne he
  · rintro ⟨hs, hi⟩
    refine ⟨hx.mono_right hs, hy.mono_right hs, union_subset h.1 (hs.trans (filter_subset _ _)), ?_⟩
    intro a ha b hb hne he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact h.2 ha hb hne he
    · exact (mem_filter.mp (hs hb)).2.2.2 a ha he
    · exact (mem_filter.mp (hs ha)).2.2.2 b hb he.symm
    · exact hi ha hb hne he

theorem cone_indep (hv : v ∈ W) (hn : ∀ u ∈ W, ¬ G.Adj v u) (s) (hs : s ∈ indep G W) :
    insert v s ∈ indep G W := by
  refine ⟨insert_subset hv hs.1, ?_⟩
  intro a ha b hb hne he
  rcases mem_insert.mp ha with rfl | ha'
  · exact hn _ (insert_subset hv hs.1 hb) he
  rcases mem_insert.mp hb with rfl | hb'
  · exact hn _ (hs.1 ha') he.symm
  exact hs.2 ha' hb' hne he

theorem minor_deleting (G : SimpleGraph V) (W Y) : minor G W ∅ Y = indep G (W \ Y) := by
  ext s
  simp only [minor, indep, Set.mem_ofPred_eq, empty_union, disjoint_empty_left, true_and]
  constructor
  · rintro ⟨hd, hs, hi⟩
    exact ⟨fun v hv => mem_sdiff.mpr ⟨hs hv, fun h => disjoint_left.mp hd h hv⟩, hi⟩
  · rintro ⟨hs, hi⟩
    exact ⟨disjoint_left.mpr fun _ hy hv => (mem_sdiff.mp (hs hv)).2 hy, hs.trans sdiff_subset, hi⟩

end TopComb.TernaryGraphs
