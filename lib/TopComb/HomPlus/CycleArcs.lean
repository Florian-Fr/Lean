module

public import TopComb.HomPlus.PathCohomology

/-!
# Arcs of proper subsets of a cycle

Let `S` be a proper subset of the vertices of the cycle `C_m`, with the vertices in `Fin m` and
addition modulo `m`. The arcs of `S` are the paths of `C_m[S]` with at least two vertices.

* `JoinComplex.arc_induction`: induction along the arcs, from the left ends to the right.
* `JoinComplex.arcRoot S v`: the first vertex of the path of `C_m[S]` that contains `v ∈ S`.
* `JoinComplex.markedSet S V`, `JoinComplex.markedHull S V`: the union of the arcs that begin in a
  vertex of `V`, and the union of these arcs with the two neighbouring vertices of each.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.1, p. 356.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {S S' V V' : Finset (Fin m)} {v w x : Fin m}

/-! ### Induction along arcs -/

/-- A nonempty set of vertices that contains with `v` the vertex `v - 1` is the set of all vertices.
-/
theorem eq_univ_of_sub_one_mem (hS : S.Nonempty) (h : ∀ v ∈ S, v - 1 ∈ S) : S = univ := by
  by_contra hne
  have hc : Sᶜ = univ := eq_univ_of_add_one_mem
    (by rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]) fun v hv => by
      rw [mem_compl] at hv ⊢
      intro h'
      have := h _ h'
      rw [add_sub_cancel_right] at this
      exact hv this
  rw [compl_eq_univ_iff] at hc
  exact hS.ne_empty hc

/-- Induction along the arcs of a proper subset of the cycle, from the left ends to the right. -/
theorem arc_induction (hS : S ≠ univ) {P : Fin m → Prop} (h₀ : ∀ x ∈ S, x - 1 ∉ S → P x)
    (h₁ : ∀ x ∈ S, x - 1 ∈ S → P (x - 1) → P x) (hx : x ∈ S) : P x := by
  classical
  by_contra hPx
  have : ({y ∈ S | ¬ P y} : Finset (Fin m)) = univ :=
    eq_univ_of_sub_one_mem ⟨x, mem_filter.2 ⟨hx, hPx⟩⟩ fun y hy => by
      obtain ⟨hy, hPy⟩ := mem_filter.1 hy
      by_cases h : y - 1 ∈ S
      · exact mem_filter.2 ⟨h, fun h' => hPy (h₁ y hy h h')⟩
      · exact absurd (h₀ y hy h) hPy
  exact hS (univ_subset_iff.1 (this ▸ filter_subset _ _))

/-! ### The first vertex of an arc -/

open scoped Classical in
/-- The first vertex of the arc of `S` that contains `x`: the first vertex `r` in the sequence
`x, x - 1, …` with `r - 1 ∉ S`. The value is `x` if there is no such vertex. -/
def arcRoot (S : Finset (Fin m)) (x : Fin m) : Fin m :=
  if h : ∃ k : ℕ, (fun y : Fin m => y - 1)^[k + 1] x ∉ S then
    (fun y : Fin m => y - 1)^[Nat.find h] x else x

theorem exists_iterate_notMem (hS : S ≠ univ) (x : Fin m) :
    ∃ k : ℕ, (fun y : Fin m => y - 1)^[k + 1] x ∉ S := by
  classical
  by_cases hx : x ∈ S
  · refine arc_induction hS (P := fun x => ∃ k : ℕ, (fun y : Fin m => y - 1)^[k + 1] x ∉ S)
      (fun x _ h => ⟨0, h⟩) (fun x _ _ ⟨k, hk⟩ => ⟨k + 1, ?_⟩) hx
    rwa [Function.iterate_succ_apply]
  · by_contra h
    push Not at h
    refine hx ?_
    let T : Finset (Fin m) := univ.filter fun y => ∃ k : ℕ, y = (fun y : Fin m => y - 1)^[k + 1] x
    have hT : T = univ := eq_univ_of_sub_one_mem ⟨x - 1, mem_filter.2 ⟨mem_univ _, 0, rfl⟩⟩
      fun y hy => by
        obtain ⟨-, k, rfl⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨mem_univ _, k + 1,
          by rw [Function.iterate_succ_apply' _ (k + 1)]⟩
    obtain ⟨-, k, hk⟩ := mem_filter.1 (hT ▸ mem_univ x : x ∈ T)
    rw [hk]
    exact h k

theorem arcRoot_of_notMem (h : x - 1 ∉ S) : arcRoot S x = x := by
  classical
  have h' : ∃ k : ℕ, (fun y : Fin m => y - 1)^[k + 1] x ∉ S := ⟨0, h⟩
  rw [arcRoot, dite_eq_left h', (Nat.find_eq_zero h').2 h, Function.iterate_zero, id]

theorem arcRoot_of_mem (hS : S ≠ univ) (h : x - 1 ∈ S) : arcRoot S x = arcRoot S (x - 1) := by
  classical
  have h₁ := exists_iterate_notMem hS x
  have h₂ := exists_iterate_notMem hS (x - 1)
  rw [arcRoot, arcRoot, dite_eq_left h₁, dite_eq_left h₂,
    Nat.find_comp_succ h₁ h₂ (not_not.2 h), Function.iterate_succ_apply]
  rfl

theorem arcRoot_mem (hS : S ≠ univ) (hx : x ∈ S) : arcRoot S x ∈ S :=
  arc_induction hS (P := fun x => arcRoot S x ∈ S) (fun x hx h => by rwa [arcRoot_of_notMem h])
    (fun x _ h ih => by rwa [arcRoot_of_mem hS h]) hx

theorem arcRoot_sub_one_notMem (hS : S ≠ univ) (hx : x ∈ S) : arcRoot S x - 1 ∉ S :=
  arc_induction hS (P := fun x => arcRoot S x - 1 ∉ S)
    (fun x _ h => by rwa [arcRoot_of_notMem h]) (fun x _ h ih => by rwa [arcRoot_of_mem hS h]) hx

theorem arcRoot_of_mem_leftEnds (h : v ∈ leftEnds S) : arcRoot S v = v :=
  arcRoot_of_notMem (mem_leftEnds.1 h).2.1

/-- The first vertex of an arc with at least two vertices is a left end. -/
theorem arcRoot_mem_leftEnds (hS : S ≠ univ) (hx : x ∈ S) (h : x - 1 ∈ S ∨ x + 1 ∈ S) :
    arcRoot S x ∈ leftEnds S := by
  have key : ∀ x ∈ S, x - 1 ∈ S → arcRoot S x + 1 ∈ S := fun x hx =>
    arc_induction hS (P := fun x => x - 1 ∈ S → arcRoot S x + 1 ∈ S)
      (fun x _ h h' => absurd h' h) (fun x hx h ih _ => by
        rw [arcRoot_of_mem hS h]
        by_cases h' : x - 1 - 1 ∈ S
        · exact ih h'
        · rwa [arcRoot_of_notMem h', sub_add_cancel]) hx
  refine mem_leftEnds.2 ⟨arcRoot_mem hS hx, arcRoot_sub_one_notMem hS hx, ?_⟩
  by_cases h' : x - 1 ∈ S
  · exact key x hx h'
  · rw [arcRoot_of_notMem h']
    exact h.resolve_left h'

/-- The first vertex of an arc in a larger set. -/
theorem arcRoot_arcRoot (hS' : S' ≠ univ) (h : S ⊆ S') (hx : x ∈ S) :
    arcRoot S' (arcRoot S x) = arcRoot S' x := by
  have hS : S ≠ univ := fun h' => hS' (univ_subset_iff.1 (h' ▸ h))
  refine arc_induction hS (P := fun x => arcRoot S' (arcRoot S x) = arcRoot S' x)
    (fun x _ h => by rw [arcRoot_of_notMem h]) (fun x _ h' ih => ?_) hx
  rw [arcRoot_of_mem hS h', ih, arcRoot_of_mem hS' (h h')]

/-! ### Marked arcs -/

/-- The union of the arcs of `S` with the first vertex in `V`. -/
def markedSet (S V : Finset (Fin m)) : Finset (Fin m) := {x ∈ S | arcRoot S x ∈ V}

theorem mem_markedSet : x ∈ markedSet S V ↔ x ∈ S ∧ arcRoot S x ∈ V := mem_filter

theorem markedSet_subset (S V : Finset (Fin m)) : markedSet S V ⊆ S := filter_subset _ _

theorem sub_one_mem_markedSet (hS : S ≠ univ) (h : x - 1 ∈ S) (hx : x ∈ S) :
    x - 1 ∈ markedSet S V ↔ x ∈ markedSet S V := by
  rw [mem_markedSet, mem_markedSet, arcRoot_of_mem hS h, and_iff_right h, and_iff_right hx]

theorem subset_markedSet (hV : V ⊆ leftEnds S) : V ⊆ markedSet S V := fun v hv =>
  mem_markedSet.2 ⟨leftEnds_subset S (hV hv), by rwa [arcRoot_of_mem_leftEnds (hV hv)]⟩

/-- The union of the marked arcs and of the vertices adjacent to them. -/
def markedHull (S V : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun x => x ∈ markedSet S V ∨ x - 1 ∈ markedSet S V ∨ x + 1 ∈ markedSet S V

theorem mem_markedHull : x ∈ markedHull S V ↔
    x ∈ markedSet S V ∨ x - 1 ∈ markedSet S V ∨ x + 1 ∈ markedSet S V := by
  rw [markedHull, mem_filter, and_iff_right (mem_univ x)]

/-! ### Adding a vertex -/

/-- The arcs marked after the addition of a vertex `w` contain the arcs marked before. -/
theorem markedSet_subset_of_image (hS' : S' ≠ univ) (h : S ⊆ S') :
    markedSet S V ⊆ markedSet S' (V.image (arcRoot S')) := fun x hx => by
  obtain ⟨hxS, hxV⟩ := mem_markedSet.1 hx
  exact mem_markedSet.2 ⟨h hxS, mem_image.2 ⟨_, hxV, arcRoot_arcRoot hS' h hxS⟩⟩

/-- If the added vertex `w` does not lie in a marked arc, then the marked left ends do not change.
-/
theorem image_arcRoot_eq (hS : insert w S ≠ univ) (hV : V ⊆ leftEnds S)
    (hw : w ∉ markedSet (insert w S) (V.image (arcRoot (insert w S)))) {v : Fin m} (hv : v ∈ V) :
    arcRoot (insert w S) v = v := by
  refine arcRoot_of_notMem fun h => ?_
  obtain ⟨hvS, hv1, -⟩ := mem_leftEnds.1 (hV hv)
  have hvw : v - 1 = w := (mem_insert.1 h).resolve_right hv1
  refine hw (mem_markedSet.2 ⟨mem_insert_self _ _, mem_image.2 ⟨v, hv, ?_⟩⟩)
  rw [arcRoot_of_mem hS h, hvw]

theorem image_arcRoot_eq_self (hS : insert w S ≠ univ) (hV : V ⊆ leftEnds S)
    (hw : w ∉ markedSet (insert w S) (V.image (arcRoot (insert w S)))) :
    V.image (arcRoot (insert w S)) = V :=
  (image_congr fun _ hv => image_arcRoot_eq hS hV hw hv).trans image_id'

/-- If the added vertex `w` does not lie in a marked arc, then the marked arcs do not change. -/
theorem markedSet_eq_of_notMem (hS : insert w S ≠ univ) (hV : V ⊆ leftEnds S)
    (hw : w ∉ markedSet (insert w S) (V.image (arcRoot (insert w S)))) :
    markedSet (insert w S) V = markedSet S V := by
  have hV' := image_arcRoot_eq_self hS hV hw
  rw [hV'] at hw
  refine subset_antisymm (fun x hx => ?_) ?_
  · have hS₀ : S ≠ univ := fun h => hS (univ_subset_iff.1 (h ▸ subset_insert _ _))
    have key : x ∈ insert w S → x ∈ markedSet (insert w S) V → x ∈ markedSet S V := fun hx' =>
      arc_induction hS (P := fun x => x ∈ markedSet (insert w S) V → x ∈ markedSet S V)
        (fun x hx h h' => by
          have hxw : x ≠ w := fun h => hw (h ▸ h')
          refine mem_markedSet.2 ⟨(mem_insert.1 hx).resolve_left hxw, ?_⟩
          rw [arcRoot_of_notMem fun h' => h (mem_insert_of_mem h')]
          rw [mem_markedSet, arcRoot_of_notMem h] at h'
          exact h'.2)
        (fun x hx h ih h' => by
          have hxw : x ≠ w := fun h => hw (h ▸ h')
          have h₁ := ih ((sub_one_mem_markedSet hS h hx).2 h')
          exact (sub_one_mem_markedSet hS₀ (markedSet_subset _ _ h₁)
            ((mem_insert.1 hx).resolve_left hxw)).1 h₁) hx'
    exact key (markedSet_subset _ _ hx) hx
  · have := markedSet_subset_of_image (V := V) hS (subset_insert w S)
    rwa [hV'] at this

end TopComb.JoinComplex
