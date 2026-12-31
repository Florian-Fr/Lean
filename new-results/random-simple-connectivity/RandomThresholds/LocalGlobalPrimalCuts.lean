import RandomThresholds.LocalGlobalCentroid
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Mod-two primal tree/cotree cut argument. The primal tree is represented
by one parent edge per nonroot vertex and increasing depth away from the
root. The key fact is that a nonempty subset of tree edges is not even;
we prove it by choosing its deepest child. Thus a mod-two cycle supported
on a tree plus one extra edge must be the corresponding fundamental cycle.
This gives the concrete boundary containment needed for the band separator.
-/

namespace RandomThresholds.LocalGlobal

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Parity of vertex incidences of a finite edge set. -/
def parity (ends : E → Finset V) (S : Finset E) (v : V) : ZMod 2 :=
  ∑ e ∈ S, if v ∈ ends e then 1 else 0

def EvenEdges (ends : E → Finset V) (S : Finset E) : Prop := ∀ v, parity ends S v = 0

def edgeXor (A B : Finset E) := A \ B ∪ B \ A

theorem edgeXor_subset_union (A B : Finset E) : edgeXor A B ⊆ A ∪ B := by
  intro e he
  simp only [edgeXor,mem_union,mem_sdiff] at he ⊢
  exact he.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)

theorem mem_edgeXor (A B : Finset E) (e : E) :
    e ∈ edgeXor A B ↔ (e ∈ A ∧ e ∉ B) ∨ (e ∈ B ∧ e ∉ A) := by
  simp [edgeXor]

theorem parity_edgeXor (ends : E → Finset V) (A B : Finset E) (v : V) :
    parity ends (edgeXor A B) v = parity ends A v + parity ends B v := by
  classical
  let w : E → ZMod 2 := fun e => if v ∈ ends e then 1 else 0
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [disjoint_left]
    exact fun e he h'e => (mem_sdiff.mp he).2 (mem_sdiff.mp h'e).1
  have hAB : A ∩ B ⊆ A := inter_subset_left
  have hBA : A ∩ B ⊆ B := inter_subset_right
  have heA : A \ (A ∩ B) = A \ B := by ext e; simp
  have heB : B \ (A ∩ B) = B \ A := by ext e; simp
  have hA := sum_sdiff hAB (f:=w)
  have hB := sum_sdiff hBA (f:=w)
  rw [heA] at hA
  rw [heB] at hB
  change (∑ e ∈ edgeXor A B, w e) = ∑ e ∈ A, w e + ∑ e ∈ B, w e
  rw [edgeXor,sum_union hd,← hA,← hB]
  have hz : (2 : ZMod 2) = 0 := by decide
  have hz' : (∑ e ∈ A ∩ B, w e) + (∑ e ∈ A ∩ B, w e) = 0 := by
    rw [← two_mul,hz,zero_mul]
  calc
    (∑ e ∈ A \ B, w e) + (∑ e ∈ B \ A, w e) =
      (∑ e ∈ A \ B, w e) + (∑ e ∈ B \ A, w e) +
        ((∑ e ∈ A ∩ B, w e)+(∑ e ∈ A ∩ B, w e)) := by rw [hz',add_zero]
    _ = _ := by ring

theorem EvenEdges.xor {ends : E → Finset V} {A B : Finset E}
    (hA : EvenEdges ends A) (hB : EvenEdges ends B) : EvenEdges ends (edgeXor A B) := by
  intro v
  rw [parity_edgeXor,hA v,hB v,add_zero]

theorem xor_empty_eq {A B : Finset E} (h : edgeXor A B = ∅) : A = B := by
  ext e
  have hn : e ∉ edgeXor A B := by simp [h]
  rw [mem_edgeXor] at hn
  tauto

/-- Rooted primal edges with strict parent depth and a unique parent edge
per child. These are the elementary edge-data of a breadth-first tree. -/
structure PrimalTree (ends : E → Finset V) where
  edges : Finset E
  parentVertex : E → V
  childVertex : E → V
  depth : V → ℕ
  endpoints : ∀ e ∈ edges, ends e = {parentVertex e,childVertex e}
  child_deeper : ∀ e ∈ edges, depth (parentVertex e) + 1 = depth (childVertex e)
  unique_child : Set.InjOn childVertex edges

namespace PrimalTree

variable {ends : E → Finset V} (T : PrimalTree ends)

/-- Every nonempty finite subset of the tree has a vertex incident to
exactly one of its edges. In fact a deepest child of such an edge works. -/
theorem exists_leaf_of_nonempty_subset {S : Finset E} (hS : S ⊆ T.edges) (hs : S.Nonempty) :
    ∃ v : V, (S.filter fun e => v ∈ ends e).card = 1 := by
  classical
  obtain ⟨e,he,hmax⟩ := exists_max_image S (fun e => T.depth (T.childVertex e)) hs
  let v := T.childVertex e
  have hf : S.filter (fun d => v ∈ ends d) = {e} := by
    ext d
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hd,hdv⟩
      rw [T.endpoints d (hS hd),mem_insert,mem_singleton] at hdv
      rcases hdv with hdv | hdv
      · have hm := hmax d hd
        have hdep := T.child_deeper d (hS hd)
        change T.childVertex e = T.parentVertex d at hdv
        rw [← hdv] at hdep
        omega
      · exact T.unique_child (hS hd) (hS he) hdv.symm
    · intro de
      subst d
      refine ⟨he,?_⟩
      rw [T.endpoints e (hS he)]
      exact mem_insert_of_mem (mem_singleton_self _)
  exact ⟨v,by rw [hf,card_singleton]⟩

/-- A tree has no nonempty mod-two cycle. -/
theorem even_subset_empty {S : Finset E} (hS : S ⊆ T.edges) (heven : EvenEdges ends S) : S = ∅ := by
  classical
  by_contra h
  obtain ⟨v,hv⟩ := T.exists_leaf_of_nonempty_subset hS (nonempty_iff_ne_empty.mpr h)
  have hp := heven v
  unfold parity at hp
  rw [sum_boole, hv] at hp
  simp at hp

/-- A mod-two cycle C supported on the tree plus one non-tree edge equals
any other mod-two cycle P with the same support restriction and containing
that edge. -/
theorem unique_fundamental_cycle {A B : Finset E} {e : E}
    (hA : A ⊆ insert e T.edges) (hB : B ⊆ insert e T.edges)
    (heA : e ∈ A) (heB : e ∈ B) (hEvenA : EvenEdges ends A) (hEvenB : EvenEdges ends B) : A = B := by
  have hsub : edgeXor A B ⊆ T.edges := by
    intro x hx
    rcases (mem_edgeXor A B x).mp hx with ⟨hxA,hxB⟩ | ⟨hxB,hxA⟩
    · rcases mem_insert.mp (hA hxA) with rfl | h
      · exact False.elim (hxB heB)
      · exact h
    · rcases mem_insert.mp (hB hxB) with rfl | h
      · exact False.elim (hxA heA)
      · exact h
  exact xor_empty_eq (T.even_subset_empty hsub (hEvenA.xor hEvenB))

end PrimalTree

variable {F : Type*} [DecidableEq F]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- The boundary of a union of triangles is mod-two even if each triangle's
own three-edge boundary is even. This uses actual side incidences, and not
independence or injectivity of the image drawing. -/
theorem boundary_even (ends : E → Finset V)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    {S : Finset F} (hS : S ⊆ D.faces) : EvenEdges ends (D.boundary S) := by
  classical
  intro v
  let w : E → ZMod 2 := fun e => if v ∈ ends e then 1 else 0
  have hs : ∑ f ∈ S, ∑ e ∈ D.sides f, w e = 0 := by
    apply sum_eq_zero
    intro f hf
    exact hfaces f (hS hf) v
  have heq : ∑ f ∈ S, ∑ e ∈ D.sides f, w e =
      ∑ e ∈ D.edges, (D.degree S e : ZMod 2) * w e := by
    calc
      ∑ f ∈ S, ∑ e ∈ D.sides f, w e = ∑ f ∈ S, ∑ e ∈ D.edges, if e ∈ D.sides f then w e else 0 := by
        apply sum_congr rfl
        intro f hf
        rw [← sum_filter (p := fun e => e ∈ D.sides f) (f := w)]
        apply congrArg (fun s => ∑ e ∈ s, w e)
        ext e
        simp only [mem_filter]
        exact ⟨fun he => ⟨D.sides_subset f (hS hf) he,he⟩, And.right⟩
      _ = ∑ e ∈ D.edges, ∑ f ∈ S, if e ∈ D.sides f then w e else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro e he
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        rfl
  unfold parity
  rw [boundary,sum_filter]
  have hpar : ∑ e ∈ D.edges, (D.degree S e : ZMod 2) * w e =
      ∑ e ∈ D.edges, if D.degree S e = 1 then w e else 0 := by
    apply sum_congr rfl
    intro e he
    have hdeg := D.degree_le_two_of_subset hS he
    have hd : D.degree S e = 0 ∨ D.degree S e = 1 ∨ D.degree S e = 2 := by omega
    rcases hd with hd | hd | hd
    · simp [hd]
    · simp [hd]
    · rw [hd]
      have hz : (2:ZMod 2) = 0 := by decide
      norm_num
      rw [hz,zero_mul]
  change (∑ e ∈ D.edges, if D.degree S e = 1 then w e else 0) = 0
  rw [← hpar,← heq,hs]


end TriangleIncidence

/-- A vertex delta function with values in Z/2. -/
def vertexDelta (v x : V) : ZMod 2 := if x = v then 1 else 0

theorem vertexDelta_add_self (v x : V) : vertexDelta v x + vertexDelta v x = 0 := by
  by_cases h : x = v <;> simp [vertexDelta,h]
  decide

omit [DecidableEq E] in
theorem parity_single_edge (ends : E → Finset V) {e : E} {a b : V} (hab : a ≠ b)
    (he : ends e = {a,b}) (x : V) :
    parity ends {e} x = vertexDelta a x + vertexDelta b x := by
  simp only [parity,sum_singleton,he,mem_insert,mem_singleton,vertexDelta]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact False.elim (hab (hxa.symm.trans hxb))
  · simp [hxa,hab]
  · simp [hxb,hab.symm]
  · simp [hxa,hxb]

namespace PrimalTree
variable {ends : E → Finset V} (T : PrimalTree ends)

/-- A finite root path with the actual tree-edge labels, distinct edge
depths, and its exact mod-two endpoint boundary. -/
structure RootPath (edgeDepth : E → ℕ) (root v : V) where
  path : Finset E
  subset_tree : path ⊆ T.edges
  depth_inj : Set.InjOn edgeDepth path
  depth_bound : ∀ e ∈ path, edgeDepth e ≤ T.depth v
  endpoint_parity : ∀ x, parity ends path x = vertexDelta root x + vertexDelta v x

/-- Parent-tree data on the actual finite vertex set. A parent edge exists
for every vertex other than the root. -/
structure RootSystem where
  vertices : Finset V
  root : V
  root_mem : root ∈ vertices
  depth_root : T.depth root = 0
  parent_exists : ∀ v ∈ vertices, v ≠ root → ∃ e ∈ T.edges,
    T.childVertex e = v ∧ T.parentVertex e ∈ vertices

/-- Appending parent edges recursively constructs an actual root path and
proves its endpoint parity and injectivity in the BFS edge depths. -/
theorem RootSystem.exists_rootPath (R : T.RootSystem) (edgeDepth : E → ℕ)
    (hDepth : ∀ e ∈ T.edges, edgeDepth e = T.depth (T.childVertex e))
    (v : V) (hv : v ∈ R.vertices) : Nonempty (T.RootPath edgeDepth R.root v) := by
  classical
  induction n : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : v = R.root
    · subst v
      refine ⟨⟨∅,by simp,by simp [Set.InjOn],by simp,?_⟩⟩
      intro x
      simp [parity,vertexDelta_add_self]
    · obtain ⟨e,he,hchild,hparent⟩ := R.parent_exists v hv h
      have hdep := T.child_deeper e he
      rw [hchild,n] at hdep
      obtain ⟨p⟩ := ih (T.depth (T.parentVertex e)) (by omega)
        (T.parentVertex e) hparent rfl
      have hed := hDepth e he
      rw [hchild,n] at hed
      have hnot : e ∉ p.path := by
        intro hmem
        have := p.depth_bound e hmem
        omega
      have hne : T.parentVertex e ≠ T.childVertex e := by
        intro heq
        have := T.child_deeper e he
        rw [heq] at this
        omega
      refine ⟨⟨insert e p.path,insert_subset_iff.mpr ⟨he,p.subset_tree⟩,?_,?_,?_⟩⟩
      · intro e₁ he₁ e₂ he₂ heq
        rcases mem_insert.mp he₁ with rfl | he₁ <;> rcases mem_insert.mp he₂ with rfl | he₂
        · rfl
        · exfalso; have := p.depth_bound e₂ he₂; omega
        · exfalso; have := p.depth_bound e₁ he₁; omega
        · exact p.depth_inj he₁ he₂ heq
      · intro e' he'
        rcases mem_insert.mp he' with rfl | he'
        · omega
        · have := p.depth_bound e' he'
          omega
      · intro x
        unfold parity
        rw [sum_insert hnot]
        change (if x ∈ ends e then 1 else 0) + parity ends p.path x = _
        have hs := parity_single_edge ends hne (T.endpoints e he) x
        simp only [parity,sum_singleton] at hs
        rw [hs,p.endpoint_parity,hchild]
        have hz := vertexDelta_add_self (T.parentVertex e) x
        calc
          _ = vertexDelta R.root x + vertexDelta v x +
            (vertexDelta (T.parentVertex e) x + vertexDelta (T.parentVertex e) x) := by ring
          _ = _ := by rw [hz,add_zero]

end PrimalTree

namespace TriangleIncidence
variable {D : TriangleIncidence F E}

/-- If the dual branch interface uses only primal tree edges and one
non-tree edge, it is contained in the two BFS root paths to the endpoints
of that edge and the edge itself. This constructs the concrete
`FundamentalCut` required by the short-band separator proof. -/
noncomputable def fundamentalCut_of_treeSupport (d : D.DepthData) (ends : E → Finset V)
    (T : PrimalTree ends) (R : T.RootSystem)
    (hDepth : ∀ e ∈ T.edges, d.edgeDepth e = T.depth (T.childVertex e))
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    {S : Finset F} (hS : S ⊆ D.faces) {e : E} (he : e ∉ T.edges)
    (hboundary : D.boundary S ⊆ insert e T.edges) (heB : e ∈ D.boundary S)
    {a b : V} (ha : a ∈ R.vertices) (hb : b ∈ R.vertices) (hab : a ≠ b)
    (hends : ends e = {a,b}) : D.FundamentalCut d S := by
  classical
  let l := Classical.choice (R.exists_rootPath T d.edgeDepth hDepth a ha)
  let r := Classical.choice (R.exists_rootPath T d.edgeDepth hDepth b hb)
  let cycle := edgeXor (edgeXor l.path r.path) {e}
  have hsub : cycle ⊆ insert e T.edges := by
    intro z hz
    have h := edgeXor_subset_union (edgeXor l.path r.path) {e} hz
    rcases mem_union.mp h with hh | hh
    · rcases mem_union.mp (edgeXor_subset_union l.path r.path hh) with hl | hr
      · exact mem_insert_of_mem (l.subset_tree hl)
      · exact mem_insert_of_mem (r.subset_tree hr)
    · simp [mem_singleton.mp hh]
  have heCycle : e ∈ cycle := by
    apply (mem_edgeXor _ _ _).mpr
    refine Or.inr ⟨mem_singleton_self _,?_⟩
    intro h
    rcases mem_union.mp (edgeXor_subset_union l.path r.path h) with hl | hr
    · exact he (l.subset_tree hl)
    · exact he (r.subset_tree hr)
  have hEven : EvenEdges ends cycle := by
    intro v
    change parity ends (edgeXor (edgeXor l.path r.path) {e}) v = 0
    rw [parity_edgeXor,parity_edgeXor,l.endpoint_parity,r.endpoint_parity,
      parity_single_edge ends hab hends]
    have h₁ := vertexDelta_add_self R.root v
    have h₂ := vertexDelta_add_self a v
    have h₃ := vertexDelta_add_self b v
    calc
      _ = (vertexDelta R.root v + vertexDelta R.root v) +
        (vertexDelta a v + vertexDelta a v) + (vertexDelta b v + vertexDelta b v) := by ring
      _ = 0 := by rw [h₁,h₂,h₃,zero_add,add_zero]
  have hbEven := D.boundary_even ends hfaces hS
  have heq := T.unique_fundamental_cycle hboundary hsub heB heCycle hbEven hEven
  refine ⟨l.path,r.path,{e},l.depth_inj,r.depth_inj,by simp,?_⟩
  rw [heq]
  exact (edgeXor_subset_union _ _).trans (union_subset_union (edgeXor_subset_union _ _) subset_rfl)

end TriangleIncidence
end RandomThresholds.LocalGlobal
