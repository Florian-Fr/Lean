module

public import TopComb.Simplicial.EdgePathPresentation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the generators of the edge presentation

In a connected complex one edge belongs to the breadth-first tree
for each vertex except the root. The increasing orientation indexes
each undirected edge exactly once.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open AbstractSimplicialComplex

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (v : V)

/-- Each edge is listed with its smaller endpoint first. -/
abbrev Arcs := {p : V × V // p.1 < p.2 ∧ K.IsEdge p.1 p.2}

/-- The pair of endpoints in increasing order. -/
def arrange {V : Type u} [LinearOrder V] (a b : V) := if a < b then (a,b) else (b,a)

theorem arranged {a b c d : V} (h : arrange a b = arrange c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  unfold arrange at h
  split_ifs at h <;> simp_all

variable (hK : ∀ x, EdgeReachable K v x)

/-- The tree edge ending at each non-root vertex. -/
def parentArc (x : {x // x ≠ v}) : Arcs K :=
  ⟨arrange (bfsParent K v x) x.val,by
    have h := (bfsParent_spec (hK x) x.property).2.1
    unfold arrange
    split
    · exact ⟨by assumption,h⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt (by assumption))
        (bfsParent_ne (hK x) x.property).symm,h.symm⟩⟩

theorem parent_tree (x : {x // x ≠ v}) :
    IsBfsTreeEdge K v (parentArc K v hK x).val.1 (parentArc K v hK x).val.2 := by
  dsimp only [parentArc,arrange]
  split
  · exact Or.inl ⟨hK x,x.property,rfl⟩
  exact Or.inr ⟨hK x,x.property,rfl⟩

theorem parent_inj : Function.Injective (parentArc K v hK) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  have he : arrange (bfsParent K v x) x = arrange (bfsParent K v y) y := congrArg Subtype.val h
  rcases arranged he with h|⟨e,f⟩
  · exact Subtype.ext h.2
  have a := (bfsParent_spec (hK x) hx).2.2
  have b := (bfsParent_spec (hK y) hy).2.2
  rw [e] at a
  rw [← f] at b
  omega

/-- Index each arc by a non-root vertex or an edge generator. -/
def listArcs : {x // x ≠ v} ⊕ EdgeGen K v → Arcs K :=
  Sum.elim (parentArc K v hK) (fun p => ⟨p.val,p.property.1,p.property.2.1⟩)

theorem listArcs_bijective : Function.Bijective (listArcs K v hK) := by
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (parent_inj K v hK h)
    · have e : (parentArc K v hK x).val = y.val := congrArg Subtype.val h
      have g := parent_tree K v hK x
      rw [e] at g
      exact (y.property.2.2.2 g).elim
    · have e : (parentArc K v hK y).val = x.val := congrArg Subtype.val h.symm
      have g := parent_tree K v hK y
      rw [e] at g
      exact (x.property.2.2.2 g).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : Arcs K => a.val) h))
  rintro ⟨⟨a,b⟩,hab,he⟩
  by_cases ht : IsBfsTreeEdge K v a b
  · rcases ht with ⟨_,hne,h⟩|⟨_,hne,h⟩
    · refine ⟨Sum.inl ⟨b,hne⟩,Subtype.ext ?_⟩
      change arrange (bfsParent K v b) b = _
      rw [h,arrange,ite_eq_left hab]
    refine ⟨Sum.inl ⟨a,hne⟩,Subtype.ext ?_⟩
    change arrange (bfsParent K v a) a = _
    rw [h,arrange,ite_eq_right hab.not_gt]
  exact ⟨Sum.inr ⟨(a,b),hab,he,hK a,ht⟩,rfl⟩

include hK in
theorem arc_count [Fintype V] :
    Nat.card (Arcs K) = Fintype.card V - 1 + Nat.card (EdgeGen K v) := by
  have he := Nat.card_congr (Equiv.ofBijective _ (listArcs_bijective K v hK))
  rw [← he,Nat.card_sum,Nat.card_eq_fintype_card (α := {x // x ≠ v}),
    Fintype.card_subtype_compl (fun x => x = v)]
  simp

end TopComb.SquareBraids
