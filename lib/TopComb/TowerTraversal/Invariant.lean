module

public import TopComb.TowerTraversal.Stack

/-!
# The frontier and forest invariants

Each crossing from a visited to an unvisited vertex is represented
on the pending stack. Its visited endpoint lies in the current
component. Consequently a new seed starts a different component.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {V E : Type u} (B : Buckets V E)

/-- Every new vertex is a seed or a child of an earlier vertex. -/
inductive Grew : Set V → (V → V) → Set E → Prop
  | empty : Grew ∅ id ∅
  | root {S c K} (h : Grew S c K) (x) (hx : x ∉ S) :
      Grew (insert x S) (Function.update c x x) K
  | child {S c K} (h : Grew S c K) (x y e) (hx : x ∉ S) (hy : y ∈ S)
      (he : (e,x) ∈ B y) :
      Grew (insert x S) (Function.update c x (c y)) (insert e K)

/-- Undirected adjacency with paired records, allowing loops. -/
def Paired := ∀ ⦃x y e⦄, (e,y) ∈ B x → (e,x) ∈ B y

theorem paired_buckets (a b : E → V) (l : List E) : Paired (buckets a b l) := by
  intro x y e he
  rw [mem_buckets] at he ⊢
  tauto

namespace State

variable (q : State V E)

/-- Coverage, component identifiers, frontier and selected-edge invariants. -/
structure Valid : Prop where
  covered : ∀ x, x ∉ q.seen → x ∈ q.seeds
  grew : Grew B q.seen q.label q.kept
  closed : ∀ x ∈ q.seen, ∀ y ∈ q.seen, ∀ e, (e,y) ∈ B x → q.label x = q.label y
  border : ∀ x ∈ q.seen, ∀ y ∉ q.seen, ∀ e, (e,y) ∈ B x →
    q.label x = q.root ∧ (e,y) ∈ q.stack
  source : ∀ e x, (e,x) ∈ q.stack →
    ∃ y ∈ q.seen, q.label y = q.root ∧ (e,x) ∈ B y

variable {B q}

/-- Replacing a pair of lists after a pop of a vertex already seen. -/
theorem Valid.skip (h : Valid B q) {s : List V} {t : List (E × V)}
    (hs : ∀ y, y ∉ q.seen → y ∈ s)
    (ht : ∀ e y, y ∉ q.seen → (e,y) ∈ q.stack → (e,y) ∈ t)
    (hm : ∀ e y, (e,y) ∈ t → (e,y) ∈ q.stack) :
    Valid B (q.rest s t) := by
  refine ⟨hs,h.grew,h.closed,?_,fun e y he => h.source e y (hm e y he)⟩
  intro u hu v hv e he
  obtain ⟨h₁,h₂⟩ := h.border u hu v hv e he
  exact ⟨h₁,ht e v hv h₂⟩

/-- The new vertex receives the unique possible identifier. -/
theorem Valid.visit (h : Valid B q) (p : Paired B)
    {s : List V} {t : List (E × V)} {x r : V} {K : Set E} (hx : x ∉ q.seen)
    (hg : Grew B (insert x q.seen) (Function.update q.label x r) K)
    (hs : ∀ y, y ∉ q.seen → y ≠ x → y ∈ s)
    (ht : ∀ e y, y ∉ q.seen → y ≠ x → (e,y) ∈ q.stack → (e,y) ∈ t)
    (hm : ∀ e y, (e,y) ∈ t → (e,y) ∈ q.stack)
    (hr : q.root = r ∨ q.stack = []) :
    Valid B ((q.rest s t).visit B x r K) := by
  have key (v) (hv : v ∈ q.seen) (y) (hy : y ∉ q.seen) (e) (he : (e,y) ∈ B v) :
      q.label v = r ∧ (e,y) ∈ q.stack := by
    obtain ⟨hl,ht⟩ := h.border v hv y hy e he
    rcases hr with eq | eq
    · exact ⟨hl.trans eq,ht⟩
    simp [eq] at ht
  have off (v) (hv : v ∈ q.seen) :
      Function.update q.label x r v = q.label v :=
    Function.update_of_ne (show v ≠ x by rintro rfl; contradiction) _ _
  refine ⟨?_,hg,?_,?_,?_⟩
  · intro y hy
    exact hs y (fun h' => hy (.inr h')) (fun he => hy (.inl he))
  · intro u hu v hv e he
    change Function.update q.label x r u = Function.update q.label x r v
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · rfl
    · rw [Function.update_self,off v hv]
      exact (key v hv _ hx _ (p he)).1.symm
    · rw [off u hu,Function.update_self]
      exact (key u hu _ hx _ he).1
    · rw [off u hu,off v hv,h.closed _ hu _ hv _ he]
  · intro u hu v hv e he
    change Function.update q.label x r u = r ∧ (e,v) ∈ B x ++ t
    rcases hu with rfl | hu
    · exact ⟨Function.update_self _ _ _,List.mem_append_left _ he⟩
    have hv' : v ∉ q.seen := fun h' => hv (.inr h')
    have hn : v ≠ x := fun h' => hv (.inl h')
    obtain ⟨h₁,h₂⟩ := key u hu v hv' e he
    exact ⟨(off _ hu).trans h₁,List.mem_append_right _ (ht _ v hv' hn h₂)⟩
  · intro e y he
    rcases List.mem_append.mp he with hn | ho
    · exact ⟨x,.inl rfl,Function.update_self _ _ _,hn⟩
    obtain ⟨u,hu,hl,he⟩ := h.source _ _ (hm e y ho)
    rcases hr with eq | eq
    · exact ⟨u,.inr hu,(off _ hu).trans (hl.trans eq),he⟩
    have ht' := hm e y ho
    simp [eq] at ht'

end State

end TopComb.TowerTraversal
