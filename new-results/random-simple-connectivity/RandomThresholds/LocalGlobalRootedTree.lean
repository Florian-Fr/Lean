import RandomThresholds.LocalGlobalDualTree

/-! Finite rooted-tree subtree identities from a parent map that decreases
nonnegative integer depth exactly once per nonroot edge. No ancestor,
child partition, or disjointness is assumed. -/

namespace RandomThresholds.LocalGlobal
open Finset Function

variable {F : Type*} [DecidableEq F]

structure ParentTree (F : Type*) [DecidableEq F] where
  nodes : Finset F
  root : F
  root_mem : root ∈ nodes
  level : F → ℕ
  parent : F → F
  parent_mem : ∀ v ∈ nodes, parent v ∈ nodes
  parent_root : parent root = root
  level_root : level root = 0
  level_step : ∀ v ∈ nodes, v ≠ root → level (parent v)+1 = level v

namespace ParentTree
variable (T : ParentTree F)

theorem root_of_level_zero {v : F} (hv : v ∈ T.nodes) (h : T.level v = 0) : v = T.root := by
  by_contra hne
  have := T.level_step v hv hne
  omega

theorem iterate_mem {v : F} (hv : v ∈ T.nodes) (n : ℕ) : T.parent^[n] v ∈ T.nodes := by
  induction n with
  | zero => simpa using hv
  | succ n ih => rw [iterate_succ_apply']; exact T.parent_mem _ ih

theorem level_parent {v : F} (hv : v ∈ T.nodes) : T.level (T.parent v) = T.level v - 1 := by
  by_cases h : v = T.root
  · rw [h,T.parent_root,T.level_root]
  · have := T.level_step v hv h
    omega

theorem level_iterate {v : F} (hv : v ∈ T.nodes) (n : ℕ) :
    T.level (T.parent^[n] v) = T.level v - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',T.level_parent (T.iterate_mem hv n),ih]; omega

def subtree (f : F) : Finset F := T.nodes.filter fun v => ∃ n ≤ T.level v, T.parent^[n] v = f

def children (f : F) : Finset F := T.nodes.filter fun v => v ≠ T.root ∧ T.parent v = f

theorem mem_subtree {f v : F} : v ∈ T.subtree f ↔
    v ∈ T.nodes ∧ ∃ n ≤ T.level v, T.parent^[n] v = f := mem_filter

theorem mem_children {f v : F} : v ∈ T.children f ↔
    v ∈ T.nodes ∧ v ≠ T.root ∧ T.parent v = f := mem_filter

theorem subtree_subset (f : F) : T.subtree f ⊆ T.nodes := filter_subset _ _

theorem children_subset (f : F) : T.children f ⊆ T.nodes := filter_subset _ _

theorem root_subtree : T.subtree T.root = T.nodes := by
  ext v
  rw [mem_subtree]
  constructor
  · exact And.left
  · intro hv
    have hm := T.iterate_mem hv (T.level v)
    have hl := T.level_iterate hv (T.level v)
    exact ⟨hv,T.level v,le_rfl,T.root_of_level_zero hm (by omega)⟩

theorem child_level {f g : F} (hg : g ∈ T.children f) : T.level g = T.level f + 1 := by
  obtain ⟨hg,hne,hp⟩ := T.mem_children.mp hg
  have h := T.level_step g hg hne
  rw [hp] at h
  exact h.symm

theorem child_subtree_subset {f g : F} (hg : g ∈ T.children f) : T.subtree g ⊆ T.subtree f := by
  intro v hv
  obtain ⟨hm,n,hn,he⟩ := T.mem_subtree.mp hv
  have hl := T.level_iterate hm n
  rw [he] at hl
  have hstep := T.child_level hg
  refine T.mem_subtree.mpr ⟨hm,n+1,by omega,?_⟩
  rw [iterate_succ_apply',he,(T.mem_children.mp hg).2.2]

theorem subtree_children {f : F} (hf : f ∈ T.nodes) :
    T.subtree f = {f} ∪ (T.children f).biUnion T.subtree := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hm,n,hn,he⟩ := T.mem_subtree.mp hv
    by_cases hvf : v = f
    · exact mem_union_left _ (mem_singleton.mpr hvf)
    · cases n with
      | zero => exact False.elim (hvf he)
      | succ n =>
        let g := T.parent^[n] v
        have hgn := T.iterate_mem hm n
        have hgp : T.parent g = f := by simpa only [g,← iterate_succ_apply'] using he
        have hgl := T.level_iterate hm n
        have hgne : g ≠ T.root := by
          intro h
          change T.level g = T.level v - n at hgl
          rw [h,T.level_root] at hgl
          omega
        have hg : g ∈ T.children f := T.mem_children.mpr ⟨hgn,hgne,hgp⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,T.mem_subtree.mpr ⟨hm,n,by omega,rfl⟩⟩)
  · intro hv
    rcases mem_union.mp hv with hv | hv
    · obtain rfl := mem_singleton.mp hv
      exact T.mem_subtree.mpr ⟨hf,0,by omega,rfl⟩
    · obtain ⟨g,hg,hvg⟩ := mem_biUnion.mp hv
      exact T.child_subtree_subset hg hvg

theorem disjoint_child_subtrees {f g h : F} (hg : g ∈ T.children f) (hh : h ∈ T.children f)
    (hne : g ≠ h) : Disjoint (T.subtree g) (T.subtree h) := by
  rw [disjoint_left]
  intro v hvg hvh
  obtain ⟨hv,n,hn,hng⟩ := T.mem_subtree.mp hvg
  obtain ⟨_,m,hm,hmh⟩ := T.mem_subtree.mp hvh
  have hgℓ := T.child_level hg
  have hhℓ := T.child_level hh
  have hℓn := T.level_iterate hv n
  have hℓm := T.level_iterate hv m
  rw [hng] at hℓn
  rw [hmh] at hℓm
  have hnm : n = m := by omega
  exact hne (hng.symm.trans (hnm.symm ▸ hmh))

/-- A parent-child edge crosses the subtree of f exactly when the child is
f (unless f is the entire root subtree). -/
theorem parent_crosses_subtree {f v : F} (hv : v ∈ T.nodes) (hvroot : v ≠ T.root)
    (hcross : (v ∈ T.subtree f ∧ T.parent v ∉ T.subtree f) ∨
      (v ∉ T.subtree f ∧ T.parent v ∈ T.subtree f)) : v = f := by
  rcases hcross with ⟨hvin,hpout⟩ | ⟨hvout,hpin⟩
  · obtain ⟨_,n,hn,he⟩ := T.mem_subtree.mp hvin
    cases n with
    | zero => exact he
    | succ n =>
      exfalso
      apply hpout
      have hlevel := T.level_step v hv hvroot
      exact T.mem_subtree.mpr ⟨T.parent_mem v hv,n,by omega,by simpa only [iterate_succ_apply] using he⟩
  · exfalso
    apply hvout
    obtain ⟨_,n,hn,he⟩ := T.mem_subtree.mp hpin
    have hlevel := T.level_step v hv hvroot
    exact T.mem_subtree.mpr ⟨hv,n+1,by omega,by simpa only [iterate_succ_apply] using he⟩

/-- The parent of a nonroot vertex lies outside its own subtree. -/
theorem parent_not_mem_own_subtree {v : F} (hv : v ∈ T.nodes) (hvroot : v ≠ T.root) :
    T.parent v ∉ T.subtree v := by
  intro hp
  obtain ⟨hm,n,hn,he⟩ := T.mem_subtree.mp hp
  have hlevel := T.level_step v hv hvroot
  have hℓ := T.level_iterate hm n
  rw [he] at hℓ
  omega

end ParentTree
end RandomThresholds.LocalGlobal
