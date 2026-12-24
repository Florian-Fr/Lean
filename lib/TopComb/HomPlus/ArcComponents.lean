module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TopComb.HomPlus.ArcComplex

/-!
# Arcs as connected components

Let `S` be a proper subset of the vertices of the cycle `C_m`. An arc of `S` is a connected
component of the induced subgraph `C_m[S]` with at least two vertices.

* `JoinComplex.reachable_iff_arcRoot`: two vertices of `S` are in the same connected component of
  `C_m[S]` if and only if their paths have the same first vertex.
* `JoinComplex.arcOf S r`: the set of the vertices of the arc of `S` with the first vertex `r`.
* `JoinComplex.arcs S`, `JoinComplex.mem_arcs_iff`: the set of the arcs of `S`, and its description
  by the connected components of `C_m[S]`.
* `JoinComplex.markedArcEquiv`: the pairs of a proper subset `S` of the vertices and a set of `t`
  arcs of `S` correspond to the arc pictures with `t` arcs, for `t > 0`.
* `JoinComplex.markedHull_eq_biUnion`: the set `Â` is the union of the sets `â`, `a ∈ A`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.1 with
  Definition 20.11, p. 356.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {S : Finset (Fin m)} {x y r : Fin m} {t : ℕ}

/-- **The connected components of `C_m[S]`** for `S ≠ V(C_m)`: two vertices are connected if and
only if their paths have the same first vertex. -/
theorem reachable_iff_arcRoot (hm : 2 ≤ m) (hS : S ≠ univ) (x y : S) :
    ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).Reachable x y ↔
      arcRoot S x = arcRoot S y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u v w h _ ih =>
      refine Eq.trans ?_ ih
      have hstep : ∀ {u v : S}, v.1 = u.1 + 1 → arcRoot S u = arcRoot S v := fun {u v} h => by
        rw [h, arcRoot_of_mem hS (x := u.1 + 1) (by rw [add_sub_cancel_right]; exact u.2),
          add_sub_cancel_right]
      rcases (cycleGraph_adj_iff hm).1 (show (SimpleGraph.cycleGraph m).Adj u.1 v.1 from h)
        with h | h
      · exact hstep h
      · exact (hstep h).symm
  · have key : ∀ z ∈ S, ∃ (hz : z ∈ S) (hr : arcRoot S z ∈ S),
        ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).Reachable ⟨z, hz⟩ ⟨_, hr⟩ := by
      refine fun z hz => arc_induction hS (P := fun z => ∃ (hz : z ∈ S) (hr : arcRoot S z ∈ S),
        ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).Reachable ⟨z, hz⟩ ⟨_, hr⟩)
        (fun z hz h => ⟨hz, arcRoot_mem hS hz, ?_⟩) (fun z hz h ih => ⟨hz, arcRoot_mem hS hz, ?_⟩)
            hz
      · have : (⟨arcRoot S z, arcRoot_mem hS hz⟩ : (S : Set (Fin m))) = ⟨z, hz⟩ :=
          Subtype.ext (arcRoot_of_notMem h)
        rw [this]
      · obtain ⟨hz', hr, ih⟩ := ih
        have : (⟨arcRoot S z, arcRoot_mem hS hz⟩ : (S : Set (Fin m))) = ⟨arcRoot S (z - 1), hr⟩ :=
          Subtype.ext (arcRoot_of_mem hS h)
        rw [this]
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
        change (SimpleGraph.cycleGraph m).Adj z (z - 1)
        exact (cycleGraph_adj_iff hm).2 (Or.inr (sub_add_cancel _ _).symm)
    intro h
    obtain ⟨_, _, h₁⟩ := key x x.2
    obtain ⟨_, _, h₂⟩ := key y y.2
    simp only [h] at h₁
    exact h₁.trans h₂.symm

/-- The set of the vertices of the arc of `S` with the first vertex `r`. -/
def arcOf (S : Finset (Fin m)) (r : Fin m) : Finset (Fin m) := {x ∈ S | arcRoot S x = r}

theorem mem_arcOf : x ∈ arcOf S r ↔ x ∈ S ∧ arcRoot S x = r := mem_filter

theorem mem_arcOf_self (h : r ∈ leftEnds S) : r ∈ arcOf S r :=
  mem_arcOf.2 ⟨leftEnds_subset _ h, arcRoot_of_mem_leftEnds h⟩

theorem arcOf_injOn (S : Finset (Fin m)) : Set.InjOn (arcOf S) (leftEnds S) := fun r hr r' _ h => by
  have h₁ : r ∈ arcOf S r' := h ▸ mem_arcOf_self (mem_coe.1 hr)
  rw [← (mem_arcOf.1 h₁).2, arcRoot_of_mem_leftEnds (mem_coe.1 hr)]

/-- The set of the arcs of `S`, given by their sets of vertices. -/
def arcs (S : Finset (Fin m)) : Finset (Finset (Fin m)) := (leftEnds S).image (arcOf S)

/-- **Arcs as connected components.** For `S ≠ V(C_m)` the arcs of `S` are the sets of the vertices
of the connected components of `C_m[S]` with at least two vertices. -/
theorem mem_arcs_iff (hm : 2 ≤ m) (hS : S ≠ univ) (a : Finset (Fin m)) : a ∈ arcs S ↔
    2 ≤ #a ∧ ∃ c : ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).ConnectedComponent,
      (a : Set (Fin m)) = Subtype.val '' c.supp := by
  have hsupp : ∀ z : S, Subtype.val '' (((SimpleGraph.cycleGraph m).induce
      (S : Set (Fin m))).connectedComponentMk z).supp = (arcOf S (arcRoot S z) : Set (Fin m)) := by
    intro z
    ext x
    rw [mem_coe, mem_arcOf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hy
      exact ⟨y.2, (reachable_iff_arcRoot hm hS y z).1 hy⟩
    · rintro ⟨hx, h⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact (reachable_iff_arcRoot hm hS ⟨x, hx⟩ z).2 h
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h
    obtain ⟨h₁, h₂, h₃⟩ := mem_leftEnds.1 hr
    refine ⟨?_, ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).connectedComponentMk ⟨r, h₁⟩,
      ?_⟩
    · have h₄ : r + 1 ∈ arcOf S r := mem_arcOf.2 ⟨h₃, by
        rw [arcRoot_of_mem hS (by rwa [add_sub_cancel_right]), add_sub_cancel_right,
          arcRoot_of_mem_leftEnds hr]⟩
      have h₅ : r + 1 ≠ r := fun h => fin_one_ne_zero hm (add_eq_left.1 h)
      exact one_lt_card.2 ⟨_, h₄, _, mem_arcOf_self hr, h₅⟩
    · rw [hsupp ⟨r, h₁⟩, arcRoot_of_mem_leftEnds hr]
  · rintro ⟨h2, c, hc⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h z =>
      rw [hsupp z, coe_inj] at hc
      subst hc
      refine mem_image.2 ⟨_, ?_, rfl⟩
      obtain ⟨y, hy, hne⟩ := exists_mem_ne h2 (arcRoot S z)
      obtain ⟨hyS, hy⟩ := mem_arcOf.1 hy
      rw [← hy]
      refine arcRoot_mem_leftEnds hS hyS (Or.inl ?_)
      by_contra h
      exact hne (by rw [← hy, arcRoot_of_notMem h])

/-- **Arc pictures as sets of arcs.** The pairs of a proper subset `S` of the vertices of `C_m` and
a set of `t > 0` arcs of `S` correspond to the arc pictures with `t` arcs: a set of arcs is replaced
by the set of the first vertices. -/
def markedArcEquiv (ht : 0 < t) :
    {P : Finset (Fin m) × Finset (Finset (Fin m)) // P.1 ≠ univ ∧ P.2 ⊆ arcs P.1 ∧ #P.2 = t} ≃
      {i : ArcPicture m // #i.reps = t} where
  toFun P := ⟨⟨(P.1.1, {r ∈ leftEnds P.1.1 | arcOf P.1.1 r ∈ P.1.2}), by
      obtain ⟨a, ha⟩ := card_pos.1 (P.2.2.2 ▸ ht)
      obtain ⟨r, hr, -⟩ := mem_image.1 (P.2.2.1 ha)
      exact ⟨r, leftEnds_subset _ hr⟩, P.2.1, filter_subset _ _⟩, by
    refine Eq.trans ?_ P.2.2.2
    refine card_bij (fun r _ => arcOf P.1.1 r) (fun r hr => (mem_filter.1 hr).2)
      (fun r hr r' hr' h => arcOf_injOn _ (mem_coe.2 (mem_filter.1 hr).1)
        (mem_coe.2 (mem_filter.1 hr').1) h) fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := mem_image.1 (P.2.2.1 ha)
    exact ⟨r, mem_filter.2 ⟨hr, ha⟩, rfl⟩⟩
  invFun i := ⟨(i.1.verts, i.1.reps.image (arcOf i.1.verts)), i.1.ne_univ,
    image_subset_image i.1.reps_subset, by
      rw [card_image_of_injOn ((arcOf_injOn _).mono (coe_subset.2 i.1.reps_subset))]
      exact i.2⟩
  left_inv P := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change image (arcOf P.1.1) {r ∈ leftEnds P.1.1 | arcOf P.1.1 r ∈ P.1.2} = P.1.2
    ext a
    rw [mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (mem_filter.1 hr).2
    · intro ha
      obtain ⟨r, hr, rfl⟩ := mem_image.1 (P.2.2.1 ha)
      exact ⟨r, mem_filter.2 ⟨hr, ha⟩, rfl⟩
  right_inv i := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change {r ∈ leftEnds i.1.verts | arcOf i.1.verts r ∈ image (arcOf i.1.verts) i.1.reps} =
        i.1.reps
    ext r
    rw [mem_filter]
    constructor
    · rintro ⟨hr, h⟩
      obtain ⟨r', hr', h⟩ := mem_image.1 h
      rwa [← arcOf_injOn _ (mem_coe.2 (i.1.reps_subset hr')) (mem_coe.2 hr) h]
    · exact fun hr => ⟨i.1.reps_subset hr, mem_image_of_mem _ hr⟩

theorem markedArcEquiv_verts (ht : 0 < t)
    (P : {P : Finset (Fin m) × Finset (Finset (Fin m)) //
      P.1 ≠ univ ∧ P.2 ⊆ arcs P.1 ∧ #P.2 = t}) : (markedArcEquiv ht P).1.verts = P.1.1 := rfl

theorem image_arcOf_markedArcEquiv (ht : 0 < t)
    (P : {P : Finset (Fin m) × Finset (Finset (Fin m)) //
      P.1 ≠ univ ∧ P.2 ⊆ arcs P.1 ∧ #P.2 = t}) :
    (markedArcEquiv ht P).1.reps.image (arcOf P.1.1) = P.1.2 :=
  congrArg (fun P => P.1.2) ((markedArcEquiv ht).symm_apply_apply P)

/-- The set `â`: the vertices of `a` and their neighbours. -/
def arcHull (a : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun x => x ∈ a ∨ x - 1 ∈ a ∨ x + 1 ∈ a

theorem mem_arcHull {a : Finset (Fin m)} : x ∈ arcHull a ↔ x ∈ a ∨ x - 1 ∈ a ∨ x + 1 ∈ a := by
  rw [arcHull, mem_filter, and_iff_right (mem_univ x)]

/-- The set `Â` is the union of the sets `â` for the marked arcs. -/
theorem markedHull_eq_biUnion (S V : Finset (Fin m)) :
    markedHull S V = V.biUnion fun r => arcHull (arcOf S r) := by
  ext x
  have h : ∀ y, y ∈ markedSet S V ↔ ∃ r ∈ V, y ∈ arcOf S r := fun y => by
    rw [mem_markedSet]
    simp only [mem_arcOf]
    exact ⟨fun h => ⟨_, h.2, h.1, rfl⟩, fun ⟨r, hr, hy, h⟩ => ⟨hy, h ▸ hr⟩⟩
  rw [mem_markedHull, h, h, h, mem_biUnion]
  simp only [mem_arcHull]
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    exacts [⟨r, hr, Or.inl h⟩, ⟨r, hr, Or.inr (Or.inl h)⟩, ⟨r, hr, Or.inr (Or.inr h)⟩]
  · rintro ⟨r, hr, h | h | h⟩
    exacts [Or.inl ⟨r, hr, h⟩, Or.inr (Or.inl ⟨r, hr, h⟩), Or.inr (Or.inr ⟨r, hr, h⟩)]

end TopComb.JoinComplex
