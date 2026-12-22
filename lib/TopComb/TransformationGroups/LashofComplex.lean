module

public import TopComb.TransformationGroups.LashofNormal
public import TopComb.TransformationGroups.LashofLayers

/-!
# Paracompactness of equivariant CW complexes

For the step to the next skeleton, the closed set left uncovered is
disjoint from the previous skeleton, so its intersection with each cell
is compact. Use the pairwise disjoint radial thickenings of open cells
and normality to get a locally finite refinement covering this closed set.
-/

@[expose] public section

open Set Topology

namespace TopComb.Lashof

universe u

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X))

omit [CompactSpace G] in
private theorem open_extend (n : ℕ) (j : K.cell n) :
    IsOpen (K.extend (n + 1) (K.openCell n j)) := by
  have hd : K.skeletonLT n \ K.openCell n j = K.skeletonLT n :=
    Subset.antisymm sdiff_subset fun _ hx => ⟨hx, fun h =>
      disjoint_left.mp ((K.cells n).openCell_disjoint_base j) h hx⟩
  have hc : IsClosed (K.skeletonLT (n + 1) \ K.openCell n j) := by
    refine (K.cells n).isClosed_diff_of (hd.symm ▸ K.isClosed_skeletonLT n) (fun k => ?_)
    have he : {p : G × CubeDisk n | (K.cells n).cellMap k p ∈ K.openCell n j} =
        {p | ‖(p.2 : Fin n → ℝ)‖ < 1 ∧ k = j} := by
      ext p
      rcases CubeDisk.norm_lt_one_or_eq_one p.2 with h | h
      · exact ((K.cells n).mem_openCell_iff_of_norm_lt_one h).trans
          ⟨fun he => ⟨h, he⟩, And.right⟩
      · refine iff_of_false (fun hm => disjoint_left.mp ((K.cells n).openCell_disjoint_base j)
          hm (((K.cells n).cellMap_mem_base_iff k p).mpr h)) (fun hm => hm.1.ne h)
    rw [he]
    by_cases hk : k = j
    · simp only [hk, and_true]
      exact isOpen_lt (continuous_norm.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    · simp [hk]
  simpa only [Set.sdiff_eq, univ_inter, isClosed_compl_iff] using
    (RelGCWComplex.isClosed_diff_extend (K.openCell_subset_skeletonLT n j) hc)

private theorem cover_cells [T2Space X] [NormalSpace X] {α : Type u}
    (s : α → Set X) (ho : ∀ a, IsOpen (s a)) (hu : ⋃ a, s a = univ)
    (n : ℕ) (V : {v : Set X // IsOpen v ∧ K.skeletonLT n ⊆ v}) :
    ∃ (β : Type u) (R : β → Set X) (W : Set X),
      (∀ i, IsOpen (R i)) ∧ LocallyFinite R ∧ (∀ i, ∃ a, R i ⊆ s a) ∧
      IsOpen W ∧ closure W ⊆ ⋃ i, R i ∧ K.skeletonLT (n + 1) ⊆ V.val ∪ W := by
  let S := K.skeletonLT (n + 1) \ V.val
  have hc : IsClosed S := (K.isClosed_skeletonLT _).sdiff V.2.1
  let U (j : K.cell n) := K.extend (n + 1) (K.openCell n j)
  have hU (j) : IsOpen (U j) := open_extend K n j
  have hd {j k : K.cell n} (h : j ≠ k) : Disjoint (U j) (U k) :=
    RelGCWComplex.disjoint_extend (K.openCell_subset_skeletonLT n j)
      (K.openCell_subset_skeletonLT n k) ((K.cells n).disjoint_openCell h)
  have hm {x : X} (hx : x ∈ S) : ∃ j : K.cell n, x ∈ K.openCell n j :=
    (K.cells n).exists_mem_openCell hx.1 (fun h => hx.2 (V.2.2 h))
  have hv : S ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, hj⟩ := hm hx
    exact mem_iUnion.mpr ⟨j, RelGCWComplex.subset_extend _ _ hj⟩
  obtain ⟨O, hO, hso, hcl⟩ := normal_exists_closure_subset hc (isOpen_iUnion hU) hv
  choose T hT using fun j => ((compact_cell K n j).inter_right hc).elim_finite_subcover s ho
    (fun x _ => hu.symm.subset (mem_univ x))
  let R (i : Σ j, ↥(T j)) := (O ∩ U i.1) ∩ s i.2
  have hr : S ⊆ ⋃ i, R i := by
    intro x hx
    obtain ⟨j, hj⟩ := hm hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp
      (hT j ⟨(K.cells n).openCell_subset_closedCell j hj, hx⟩)
    exact mem_iUnion.mpr ⟨⟨j, a, ha⟩, ⟨hso hx, RelGCWComplex.subset_extend _ _ hj⟩, hxa⟩
  have hR (i) : IsOpen (R i) := (hO.inter (hU _)).inter (ho _)
  obtain ⟨W, hw, hsw, hwr⟩ := normal_exists_closure_subset hc (isOpen_iUnion hR) hr
  refine ⟨_, R, W, hR, fun x => ?_, fun i => ⟨_, inter_subset_right⟩, hw, hwr,
    fun x hx => or_iff_not_imp_left.mpr fun h => hsw ⟨hx, h⟩⟩
  by_cases hx : x ∈ closure O
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcl hx)
    refine ⟨U j, (hU j).mem_nhds hj, (finite_range (Sigma.mk j)).subset ?_⟩
    rintro ⟨k, a⟩ ⟨y, ⟨⟨-, hy⟩, -⟩, hyj⟩
    have he : j = k := by_contra fun h => disjoint_left.mp (hd h) hyj hy
    subst k
    exact mem_range_self a
  · refine ⟨(closure O)ᶜ, isClosed_closure.compl_mem_nhds hx, finite_empty.subset ?_⟩
    rintro i ⟨y, ⟨⟨hy, -⟩, -⟩, hyo⟩
    exact (hyo (subset_closure hy)).elim

include K in
/-- Every equivariant CW complex for a compact topological group is paracompact. -/
theorem paracompact_of_complex [IsTopologicalGroup G] : ParacompactSpace X := by
  have := t2_of_complex K
  have := normal_of_complex K
  refine ⟨fun α s ho hu => layers s ?_⟩
  let F (n : ℕ) := {v : Set X // IsOpen v ∧ K.skeletonLT n ⊆ v}
  choose ι R W hR hl hr hW hc hw using cover_cells K s ho hu
  let V : ∀ n, F n := Nat.rec ⟨∅, isOpen_empty, K.skeletonLT_zero.subset⟩
    (fun n v => ⟨v.val ∪ W n v, v.2.1.union (hW n v), hw n v⟩)
  refine ⟨fun n => ι n (V n), fun n => R n (V n), fun n => W n (V n),
    fun n => hR n _, fun n => hl n _, fun n => hr n _, fun n => hW n _, fun n => hc n _,
    iUnion_eq_univ_iff.mpr fun x => ?_⟩
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp K.iUnion_skeletonLT x
  have hx : x ∈ (V n).val := (V n).2.2 hn
  clear hn
  induction n with
  | zero => exact (show x ∈ (∅ : Set X) from hx).elim
  | succ n ih => exact hx.elim ih (fun h => ⟨n, h⟩)

end TopComb.Lashof
