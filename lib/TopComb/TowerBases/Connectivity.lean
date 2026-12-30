module

public import TopComb.TowerBases.Greedy
public import TopComb.TowerBases.Graph

/-!
# Connectivity and the cycle test

A difference of vertex rows belongs to the incidence span exactly when
there is a walk joining the vertices. The proof uses a potential constant
on one connected component, normalized to vanish on the graveyard vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

section Local

variable {I V : Type u} [AddCommGroup V] [Module k V] (B : Basis I k V)

/-- The vertex `none` designates the deleted graveyard row. -/
def vertex : Option I → V
  | none => 0
  | some i => B i

/-- Walks in an undirected graph given by its oriented incidence columns. -/
def Joined (S : Set V) := Relation.EqvGen (fun i j => vertex B i - vertex B j ∈ S)

theorem joined_span {S : Set V} {a b : Option I} (h : Joined B S a b) :
    vertex B a - vertex B b ∈ Submodule.span k S := by
  induction h with
  | rel _ _ h => exact Submodule.subset_span h
  | refl _ => rw [sub_self]; exact Submodule.zero_mem _
  | symm _ _ _ ih => simpa only [neg_sub] using Submodule.neg_mem _ ih
  | trans _ _ _ _ _ h g => simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h g

theorem span_joined {S : Set V} (hs : ∀ x ∈ S, Edge B x) {a b : Option I}
    (hx : vertex B a - vertex B b ∈ Submodule.span k S) : Joined B S a b := by
  let color (i : Option I) : k := if Joined B S a i then 1 else 0
  let L := B.constr k (fun i => color (some i) - color none)
  have he (i : Option I) : L (vertex B i) = color i - color none := by
    cases i
    · rw [vertex,map_zero,sub_self]
    · exact Basis.constr_basis _ _ _ _
  have hdiff (i j) : L (vertex B i - vertex B j) = color i - color j := by
    rw [map_sub, he, he, sub_sub_sub_cancel_right]
  have hzero (i j) (h : vertex B i - vertex B j ∈ S) :
      L (vertex B i - vertex B j) = 0 := by
    have hij : Joined B S i j := .rel i j h
    have hiff : Joined B S a i ↔ Joined B S a j :=
      ⟨fun hi => .trans _ _ _ hi hij,fun hj => .trans _ _ _ hj (.symm _ _ hij)⟩
    rw [hdiff,show color i = color j by simp only [color,hiff],sub_self]
  have hker : Submodule.span k S ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr fun x h => LinearMap.mem_ker.mpr ?_
    rcases hs x h with ⟨i,rfl⟩ | ⟨i,j,_,rfl⟩
    · simpa only [vertex,sub_zero] using hzero (some i) none (by simpa only [vertex,sub_zero])
    · exact hzero (some i) (some j) h
  have hc := LinearMap.mem_ker.mp (hker hx)
  by_contra hn
  have haa : Joined B S a a := .refl _
  rw [hdiff,show color a = 1 from ite_eq_left haa,show color b = 0 from ite_eq_right hn,
    sub_zero] at hc
  exact one_ne_zero hc

end Local

section Relative

variable {I V : Type u} [AddCommGroup V] [Module k V] (B : Basis I k V)
    (K : Submodule k V) (M : Submodule k K) (old accepted : Set K)

/-- Membership in the span test used by `greedy` is equivalent to joining
two vertices already connected by older edges or edges accepted at this grade. -/
theorem cycle_test (hm : Submodule.span k old = M)
    (he : ∀ x ∈ old ∪ accepted, Edge B x.val) (x : K) (i j : Option I)
    (hx : x.val = vertex B i - vertex B j) :
    M.mkQ x ∈ Submodule.span k (M.mkQ '' accepted) ↔
      Joined B (K.subtype '' (old ∪ accepted)) i j := by
  rw [greedy_test, ← hm, ← Submodule.span_union]
  constructor
  · intro h
    apply span_joined
    · rintro _ ⟨y,hy,rfl⟩
      exact he y hy
    rw [← hx, ← Submodule.map_span]
    exact ⟨x,h,rfl⟩
  · intro h
    have h' := joined_span B h
    rw [← hx, ← Submodule.map_span] at h'
    obtain ⟨y,hy,hyx⟩ := h'
    exact (show y = x from Subtype.ext hyx) ▸ hy

end Relative

end TopComb.TowerBases
