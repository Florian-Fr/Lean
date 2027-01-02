module

public import TopComb.TreePartitions.OrientedTrees
public import Mathlib.Tactic.FieldSimp

/-!
# Connected partitions of trees

Let `T` be a finite tree with a root `r`.

* `eq_of_connected_induce`: a function that has the same value on adjacent vertices of a connected
  set is constant on this set.
* `exists_edgePartition`: the partitions into connected sets are the partitions `edgePartition hT
  r F` given by a set `F` of edges, represented by their lower ends.
* `exists_connected_refinement`: a partition into at most `n` connected sets has a refinement into
  exactly `n` connected sets if there are at least `n` vertices.
* `exists_additive_cost`: for a partition `P` into `k` connected sets there are nonnegative
  weights of the vertices such that all sets of `P` have the weight at most `1 - 1 / (4 k)`, and
  every connected set with at most this weight is contained in a set of `P`.

## References

* M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
  theorem for trees and connected maximin share allocations of chores*, arXiv:2609.38628,
  Lemmas 6.1 and 6.3.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*}

/-- **Functions on connected sets.** A function that has the same value on adjacent vertices of a
connected set is constant on this set. -/
theorem eq_of_connected_induce {α : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {g : V → α}
    (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → g u = g v) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    g u = g v := by
  have key : ∀ z : S, g u = g z.1 := by
    intro z
    have hz := (reachable_iff_reflTransGen _ _).1 (hS.preconnected ⟨u, hu⟩ z)
    induction hz with
    | refl => rfl
    | @tail z w _ hzw ih => exact ih.trans (h _ z.2 _ w.2 (by simpa using hzw))
  exact key ⟨v, hv⟩

/-- A connected set that is not contained in a set of a partition contains two adjacent vertices of
different sets of the partition. -/
theorem exists_subset_of_forall_adj [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) (P : Finpartition (univ : Finset V))
    (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P.part u = P.part v) : ∃ Z ∈ P.parts, S ⊆ Z := by
  obtain ⟨⟨u, hu⟩⟩ := hS.nonempty
  refine ⟨P.part u, P.part_mem.2 (mem_univ u), fun v hv => ?_⟩
  rw [eq_of_connected_induce hS (g := P.part) h hu hv]
  exact P.mem_part (mem_univ v)

variable [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)

theorem card_erase_root_add_one : #(univ.erase r : Finset V) + 1 = Fintype.card V := by
  rw [card_erase_add_one (mem_univ r), card_univ]

omit [Fintype V] in
/-- If an edge of a tree joins different parts for the edge set `F`, then its lower end belongs
to `F`. -/
theorem mem_of_partTop_ne {u v : V} {F : Finset V} (huv : T.Adj u v) : letI := treeOrder hT r
    u < v → partTop F r u ≠ partTop F r v → u ∈ F := by
  let _ := treeOrder hT r
  intro h hne
  by_contra huF
  exact hne ((isTreeOrder_treeOrder hT r).partTop_congr fun f hf => ⟨fun hf' =>
    le_of_adj_of_lt hT r huv h (lt_of_le_of_ne hf' fun h' => huF (h' ▸ hf)), h.le.trans⟩)

omit [Fintype V] in
/-- The two ends of an edge that belongs to `F` belong to different parts. -/
theorem partTop_ne_of_mem {u v : V} {F : Finset V} : letI := treeOrder hT r
    u < v → u ∈ F → partTop F r u ≠ partTop F r v := by
  let _ := treeOrder hT r
  intro h hu hne
  have hV := isTreeOrder_treeOrder hT r
  have hr := le_root_treeOrder hT r
  rw [hV.partTop_self (fun f _ => hr f) (mem_insert_of_mem hu)] at hne
  exact (hne ▸ h).not_ge (hV.le_partTop (hr v))

theorem connected_edgePartition (F : Finset V) :
    ∀ S ∈ (edgePartition hT r F).parts, (T.induce (S : Set V)).Connected := by
  intro S hS
  obtain ⟨s, hs, rfl⟩ := (mem_parts_edgePartition hT r F).1 hS
  exact (isSubtree_edgePart hT r F hs).connected_induce hT r

theorem part_edgePartition (F : Finset V) (x : V) : letI := treeOrder hT r
    (edgePartition hT r F).part x = univ.filter fun y => partTop F r y = partTop F r x := by
  let _ := treeOrder hT r
  refine Finpartition.part_eq_of_mem _ ?_ (mem_filter.2 ⟨mem_univ x, rfl⟩)
  exact (mem_parts_edgePartition hT r F).2
    ⟨_, (isTreeOrder_treeOrder hT r).partTop_mem_insert, rfl⟩

theorem part_edgePartition_eq_iff (F : Finset V) (x y : V) : letI := treeOrder hT r
    (edgePartition hT r F).part x = (edgePartition hT r F).part y ↔
      partTop F r x = partTop F r y := by
  let _ := treeOrder hT r
  rw [part_edgePartition, part_edgePartition]
  constructor
  · intro h
    have : x ∈ univ.filter fun z => partTop F r z = partTop F r x := mem_filter.2 ⟨mem_univ x, rfl⟩
    rw [h] at this
    exact (mem_filter.1 this).2
  · intro h
    rw [h]

/-- **Connected partitions of trees are given by sets of edges.** -/
theorem exists_edgePartition (P : Finpartition (univ : Finset V))
    (hP : ∀ S ∈ P.parts, (T.induce (S : Set V)).Connected) :
    ∃ F : Finset V, r ∉ F ∧ #F + 1 = #P.parts ∧ edgePartition hT r F = P := by
  let _ := treeOrder hT r
  obtain ⟨F, hr, hF, h⟩ := exists_partTop_of_connected_parts hT r P hP
  refine ⟨F, hr, hF, ?_⟩
  have h1 : P.parts ⊆ (edgePartition hT r F).parts := fun S hS => by
    obtain ⟨s, hs, -, hmem⟩ := h S hS
    exact (mem_parts_edgePartition hT r F).2 ⟨s, hs, by ext x; simp [hmem x]⟩
  exact Finpartition.ext (eq_of_subset_of_card_le h1
    (by rw [card_parts_edgePartition hT r F hr, hF])).symm

/-- More edges give a finer partition. -/
theorem exists_subset_edgePartition {F F' : Finset V} (h : F ⊆ F') {S : Finset V}
    (hS : S ∈ (edgePartition hT r F').parts) : ∃ S' ∈ (edgePartition hT r F).parts, S ⊆ S' := by
  let _ := treeOrder hT r
  have hV := isTreeOrder_treeOrder hT r
  obtain ⟨s, hs, rfl⟩ := (mem_parts_edgePartition hT r F').1 hS
  refine ⟨_, (mem_parts_edgePartition hT r F).2 ⟨partTop F r s, hV.partTop_mem_insert, rfl⟩,
    fun x hx => mem_filter.2 ⟨mem_univ x, hV.partTop_congr fun f hf => ?_⟩⟩
  rw [← (mem_filter.1 hx).2, hV.partTop_le_iff (le_root_treeOrder hT r x) (h hf)]

include hT in
/-- **Refinements with a given number of sets.** -/
theorem exists_connected_refinement (P : Finpartition (univ : Finset V))
    (hP : ∀ S ∈ P.parts, (T.induce (S : Set V)).Connected) {n : ℕ} (h1 : #P.parts ≤ n)
    (h2 : n ≤ Fintype.card V) : ∃ P' : Finpartition (univ : Finset V),
      (∀ S ∈ P'.parts, (T.induce (S : Set V)).Connected) ∧ #P'.parts = n ∧
      ∀ S ∈ P'.parts, ∃ S' ∈ P.parts, S ⊆ S' := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨F, hr, hF, rfl⟩ := exists_edgePartition hT r P hP
  have h3 := card_erase_root_add_one r
  obtain ⟨F', h4, h5, h6⟩ := exists_subsuperset_card_eq (n := n - 1)
    (show F ⊆ univ.erase r from fun x hx => mem_erase.2 ⟨fun h => hr (h ▸ hx), mem_univ x⟩)
    (by omega) (by omega)
  refine ⟨edgePartition hT r F', connected_edgePartition hT r F', ?_,
    fun S hS => exists_subset_edgePartition hT r h4 hS⟩
  rw [card_parts_edgePartition hT r F' fun h => notMem_erase r _ (h5 h), h6]
  omega

/-! ### Weights that determine a partition -/

/-- The sets of the edges of `F` below the branches of a part are disjoint. -/
theorem IsTreeOrder.sum_card_branches_le {W : Type*} [PartialOrder W] (hV : IsTreeOrder W)
    (F : Finset W) (s : W) :
    ∑ f ∈ branches F s, #{g ∈ F | g ≤ f} ≤ #{g ∈ F | g < s} := by
  rw [← card_biUnion fun f hf g hg hfg => ?_]
  · refine card_le_card fun x hx => ?_
    obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_lt (mem_branches.1 hf).2.1⟩
  · rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [mem_filter] at hx hx'
    obtain ⟨hf1, hf2, hf3⟩ := mem_branches.1 hf
    obtain ⟨hg1, hg2, hg3⟩ := mem_branches.1 hg
    rcases hV hx.2 hx'.2 with h | h
    · exact hg2.not_ge (hf3 g hg1 (lt_of_le_of_ne h hfg))
    · exact hf2.not_ge (hg3 f hf1 (lt_of_le_of_ne h hfg.symm))

omit [Fintype V] in
/-- The vertices whose parent belongs to the part with the top `s`, among the elements of `F`, are
the branches of this part. -/
theorem mem_branches_of_parent {F : Finset V} {f s : V} (hr : r ∉ F) (hf : f ∈ F) :
    letI := treeOrder hT r
    partTop F r (parent hT r f) = s → f ∈ branches F s := by
  let _ := treeOrder hT r
  intro h
  have hV := isTreeOrder_treeOrder hT r
  obtain ⟨-, h1, h2⟩ := parent_spec hT r (x := f) fun h' => hr (h' ▸ hf)
  have h3 := le_root_treeOrder hT r (parent hT r f)
  refine mem_branches.2 ⟨hf, h1.trans_le (h ▸ hV.le_partTop h3), fun g hg hfg => ?_⟩
  exact h ▸ (hV.partTop_le_iff h3 hg).2 (h2 g hfg)

include hT in
/-- **Weights that determine a partition.** For a partition of a tree into `k` connected sets
there are nonnegative weights of the vertices for which the sets of the partition have weight at
most `1 - 1 / (4 k)`, and every connected set of at most this weight is contained in a set of the
partition. -/
theorem exists_additive_cost (P : Finpartition (univ : Finset V))
    (hP : ∀ S ∈ P.parts, (T.induce (S : Set V)).Connected) {k : ℕ} (hk : #P.parts = k) :
    ∃ a : V → ℝ, (∀ v, 0 ≤ a v) ∧ (∀ S ∈ P.parts, ∑ v ∈ S, a v ≤ 1 - 1 / (4 * k)) ∧
      ∀ S : Finset V, (T.induce (S : Set V)).Connected → ∑ v ∈ S, a v ≤ 1 - 1 / (4 * k) →
        ∃ S' ∈ P.parts, S ⊆ S' := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  have hV := isTreeOrder_treeOrder hT r
  have hr := le_root_treeOrder hT r
  obtain ⟨F, hrF, hF, rfl⟩ := exists_edgePartition hT r P hP
  have hk1 : (#F : ℝ) + 1 = k := by exact_mod_cast hF.trans hk
  have hk0 : (0 : ℝ) < k := by rw [← hk1]; positivity
  set η : ℝ := 1 / (4 * k) with hη
  have hη0 : 0 < η := by positivity
  have hηk : 4 * (η * k) = 1 := by rw [hη]; field_simp
  let m : V → ℕ := fun f => #{g ∈ F | g ≤ f}
  have hm1 : ∀ f ∈ F, 1 ≤ m f := fun f hf => card_pos.2 ⟨f, mem_filter.2 ⟨hf, le_rfl⟩⟩
  have hm2 : ∀ f, (m f : ℝ) ≤ k - 1 := fun f => by
    have : (m f : ℝ) ≤ #F := by exact_mod_cast card_filter_le _ _
    linarith
  let a₁ : V → ℝ := fun f => 1 - η * (2 * m f - 1)
  let a₂ : V → ℝ := fun f => 2 * η * m f
  have ha₁ : ∀ f, 0 ≤ a₁ f := fun f => by
    have := mul_le_mul_of_nonneg_left (hm2 f) hη0.le
    change 0 ≤ 1 - η * (2 * m f - 1)
    nlinarith
  have ha₂ : ∀ f, 0 ≤ a₂ f := fun f => by positivity
  let a : V → ℝ := fun v => ∑ f ∈ F, ((if v = f then a₁ f else 0) +
    if v = parent hT r f then a₂ f else 0)
  have hterm : ∀ v f, 0 ≤ (if v = f then a₁ f else 0) + if v = parent hT r f then a₂ f else 0 :=
    fun v f => add_nonneg (by split_ifs; exacts [ha₁ f, le_rfl])
      (by split_ifs; exacts [ha₂ f, le_rfl])
  have ha : ∀ v, 0 ≤ a v := fun v => sum_nonneg fun f _ => hterm v f
  have hsum : ∀ S : Finset V, ∑ v ∈ S, a v =
      ∑ f ∈ F with f ∈ S, a₁ f + ∑ f ∈ F with parent hT r f ∈ S, a₂ f := fun S => by
    rw [sum_comm, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  refine ⟨a, ha, fun S hS => ?_, fun S hS hle => exists_subset_of_forall_adj hS _ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (mem_parts_edgePartition hT r F).1 hS
    have h1 : ∑ f ∈ F with parent hT r f ∈ univ.filter fun x => partTop F r x = s, a₂ f ≤
        2 * η * #{g ∈ F | g < s} := by
      have h2 : (F.filter fun f => parent hT r f ∈ univ.filter fun x => partTop F r x = s) ⊆
          branches F s := fun f hf => by
        rw [mem_filter, mem_filter] at hf
        exact mem_branches_of_parent hT r hrF hf.1 hf.2.2
      refine (sum_le_sum_of_subset_of_nonneg h2 fun f _ _ => ha₂ f).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast hV.sum_card_branches_le F s
    have h3 : (F.filter fun f => f ∈ univ.filter fun x => partTop F r x = s) =
        F.filter (· = s) := by
      refine filter_congr fun f hf => ?_
      rw [mem_filter, hV.partTop_self (fun g _ => hr g) (mem_insert_of_mem hf)]
      simp
    rw [hsum, h3, sum_filter, sum_ite_eq']
    by_cases hsF : s ∈ F
    · have h4 : (#{g ∈ F | g < s} : ℝ) + 1 = m s := by
        have : insert s {g ∈ F | g < s} = {g ∈ F | g ≤ s} := by
          ext g
          simp only [mem_insert, mem_filter, le_iff_lt_or_eq]
          constructor
          · rintro (rfl | h)
            exacts [⟨hsF, .inr rfl⟩, ⟨h.1, .inl h.2⟩]
          · rintro ⟨h, h' | h'⟩
            exacts [.inr ⟨h, h'⟩, .inl h']
        have h5 := card_insert_of_notMem (s := {g ∈ F | g < s}) (a := s) (by simp)
        rw [this] at h5
        exact_mod_cast h5.symm
      rw [ite_eq_left hsF]
      change 1 - η * (2 * m s - 1) + _ ≤ _
      nlinarith
    · rw [ite_eq_right hsF, zero_add]
      have h4 : (#{g ∈ F | g < s} : ℝ) ≤ k - 1 := by
        have : (#{g ∈ F | g < s} : ℝ) ≤ #F := by exact_mod_cast card_filter_le _ _
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hη0.le
      have h6 : 1 ≤ (k : ℝ) := by rw [← hk1]; linarith [(#F).cast_nonneg (α := ℝ)]
      have h7 := mul_le_mul_of_nonneg_left h6 hη0.le
      nlinarith
  · -- an edge of `S` between different parts is too expensive
    have key : ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → u < v →
        (edgePartition hT r F).part u = (edgePartition hT r F).part v := by
      intro u hu v hv huv h
      by_contra hne
      have huF := mem_of_partTop_ne hT r huv h fun h' =>
        hne ((part_edgePartition_eq_iff hT r F u v).2 h')
      have hpar := eq_parent hT r huv h
      have h1 : a₁ u ≤ a u := by
        refine le_trans ?_ (single_le_sum (fun f _ => hterm u f) huF)
        rw [ite_eq_left rfl, ite_eq_right (hpar ▸ h.ne), add_zero]
      have h2 : a₂ u ≤ a v := by
        refine le_trans ?_ (single_le_sum (fun f _ => hterm v f) huF)
        rw [ite_eq_right h.ne', ite_eq_left hpar, zero_add]
      have h3 : a u + a v ≤ ∑ x ∈ S, a x := by
        rw [← sum_pair h.ne]
        exact sum_le_sum_of_subset_of_nonneg
          (insert_subset hu (singleton_subset_iff.2 hv)) fun x _ _ => ha x
      have h4 : a₁ u + a₂ u = 1 + η := by
        change 1 - η * (2 * m u - 1) + 2 * η * m u = 1 + η
        ring
      linarith
    intro u hu v hv huv
    rcases lt_or_lt_of_adj hT r huv with h | h
    exacts [key u hu v hv huv h, (key v hv u hu huv.symm h).symm]

end TopComb.TreePartitions
