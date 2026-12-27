module

public import TopComb.KSets.HalvingIdentity
public import TopComb.KSets.MutationPaths

/-!
# Chapter 11: Mutations and an identity for halving edges

J. Matoušek, *Lectures on Discrete Geometry*, Section 11.4, Theorem 11.4.2, pp. 283–285.

The `n` points in the plane are given as a family `p`, in general position. The graph of halving
edges is `halvingGraph p`, the degree of the point `p i` is the number of elements of its
`neighborSet i`, and `halvingDrawing hp` is the drawing of the graph with segments. Its set
`crossingPairs` consists of the unordered pairs of different halving edges whose interiors have a
common point, so its number of elements is `cr(X)`.

The family `q` arises from `p` by a mutation at the set `T` of three indices, `IsMutation p q T`,
if exactly the orientation of the points of `T` is different for `p` and `q`.
-/

public section

open Finset EuclideanSpace TopComb.Incidences TopComb.KSets TopComb.OrderTypes

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → EuclideanSpace ℝ (Fin 2)}
  {x y z : ι}

/-- **Theorem 11.4.2** with the identity (11.2) (p. 283). For an even number `n` of points in
general position in the plane, the number of pairs of halving edges that cross and the numbers
`C((deg x + 1) / 2, 2)` for all points `x` have the sum `C(n / 2, 2)`. By `page_284_odd_degrees` the
numbers `deg x + 1` are even. -/
theorem theorem_11_4_2 (hp : InGeneralPosition p) (hn : Even (Fintype.card ι)) :
    (halvingDrawing hp).crossingPairs.ncard +
        ∑ i, ((((halvingGraph p).neighborSet i).ncard + 1) / 2).choose 2 =
      (Fintype.card ι / 2).choose 2 := by
  obtain ⟨m, hm⟩ := hn
  rw [ncard_crossingPairs_add_sum_choose hp (m := m) (by omega),
    show Fintype.card ι / 2 = m by omega]

omit [Fintype ι] [DecidableEq ι] in
/-- **The motion** (p. 284). Any two families of `n` points in general position in the plane are
connected by a finite sequence of families in general position, such that in each step the order
type does not change or there is a mutation: exactly one triple of points changes its
orientation. -/
theorem page_284_motion [Finite ι] (hp : InGeneralPosition p) (hq : InGeneralPosition q) :
    Relation.ReflTransGen (fun p q : ι → EuclideanSpace ℝ (Fin 2) =>
      InGeneralPosition p ∧ InGeneralPosition q ∧
        (orderType p = orderType q ∨ ∃ T, IsMutation p q T)) p q :=
  reflTransGen_mutationStep hp hq

/-- **The effect of a mutation is local** (p. 284). In a mutation at the set `T` a halving edge that
is not contained in `T` remains a halving edge, and no such edge appears. Two different halving
edges that are not contained in `T` cross before the mutation if and only if they cross after it. -/
theorem page_284_mutation {T : Finset ι} (h : IsMutation p q T) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) :
    (∀ i j, ¬ (i ∈ T ∧ j ∈ T) → ((halvingGraph p).Adj i j ↔ (halvingGraph q).Adj i j)) ∧
      ∀ i j k l, ¬ (i ∈ T ∧ j ∈ T) → ¬ (k ∈ T ∧ l ∈ T) → (halvingGraph p).Adj i j →
        (halvingGraph p).Adj k l → s(i, j) ≠ s(k, l) →
          ((openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty ↔
            (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty) := by
  obtain ⟨x, y, z, rfl, h'⟩ := h.exists_passesSegment hp hq
  simp only [mem_insert, mem_singleton]
  have key : ∀ {i j}, ¬ ((i = x ∨ i = y ∨ i = z) ∧ (j = x ∨ j = y ∨ j = z)) →
      (i ≠ x ∧ i ≠ y ∧ i ≠ z) ∨ j ≠ x ∧ j ≠ y ∧ j ≠ z := fun _ => by tauto
  refine ⟨fun i j hij => ?_, fun i j k l hij hkl h1 h2 hne => ?_⟩
  · rcases key hij with hi | hj
    · exact h'.halvingGraph_adj_iff hp hq hi.1 hi.2.1 hi.2.2 j
    · rw [(halvingGraph p).adj_comm, (halvingGraph q).adj_comm]
      exact h'.halvingGraph_adj_iff hp hq hj.1 hj.2.1 hj.2.2 i
  · -- the ends of the two edges can be interchanged
    rcases key hij with hi | hj <;> rcases key hkl with hk | hl
    · exact h'.openSegment_inter_nonempty_iff hp hq h1.ne h2.ne hne hi hk
    · rw [openSegment_symm ℝ (p k), openSegment_symm ℝ (q k)]
      exact h'.openSegment_inter_nonempty_iff hp hq h1.ne h2.ne'
        (by rwa [Sym2.eq_swap (a := l)]) hi hl
    · rw [openSegment_symm ℝ (p i), openSegment_symm ℝ (q i)]
      exact h'.openSegment_inter_nonempty_iff hp hq h1.ne' h2.ne
        (by rwa [Sym2.eq_swap (a := j)]) hj hk
    · rw [openSegment_symm ℝ (p i), openSegment_symm ℝ (q i), openSegment_symm ℝ (p k),
        openSegment_symm ℝ (q k)]
      exact h'.openSegment_inter_nonempty_iff hp hq h1.ne' h2.ne'
        (by rwa [Sym2.eq_swap (a := j), Sym2.eq_swap (a := l)]) hj hl

omit [Fintype ι] in
/-- **The point that passes over a segment** (pp. 284–285). In every mutation in the plane one of
the three points, called `z`, passes over the segment between the other two points `x` and `y`. If
the three points are collinear for a family `r` at the moment of the mutation, with the other
orientations as before, and `r z` lies between `r x` and `r y`, then this holds for this point `z`.
-/
theorem page_284_passing_point (hp : InGeneralPosition p) (hq : InGeneralPosition q) :
    (∀ T, IsMutation p q T → ∃ x y z, T = {x, y, z} ∧ PassesSegment p q x y z) ∧
      ∀ (x y z : ι) (r : ι → EuclideanSpace ℝ (Fin 2)), IsMutation p q {x, y, z} →
        (∀ i j w, w ≠ x → w ≠ y → w ≠ z → SignType.sign (signedArea (p i) (p j) (p w)) =
          SignType.sign (signedArea (r i) (r j) (r w))) →
        r z ∈ openSegment ℝ (r x) (r y) → PassesSegment p q x y z :=
  ⟨fun _ h => h.exists_passesSegment hp hq, fun _ _ _ _ h hr hz =>
    h.passesSegment_of_mem_openSegment hp hq hr hz⟩

/-- **The types of mutations** (pp. 284–285). Let the point `z` pass over the segment between `x`
and `y`. Either `{x, y}` is a halving edge and `{x, z}` and `{y, z}` are not, and after the mutation
the converse holds, or this holds with the times before and after the mutation interchanged, or
there is no halving edge between the three points at both times, and then the graph of halving
edges and the number of crossings do not change. -/
theorem page_285_types (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) :
    (((halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      ¬ (halvingGraph q).Adj x y ∧ (halvingGraph q).Adj x z ∧ (halvingGraph q).Adj y z) ∨
    ((¬ (halvingGraph p).Adj x y ∧ (halvingGraph p).Adj x z ∧ (halvingGraph p).Adj y z) ∧
      (halvingGraph q).Adj x y ∧ ¬ (halvingGraph q).Adj x z ∧ ¬ (halvingGraph q).Adj y z) ∨
    ((¬ (halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      halvingGraph p = halvingGraph q ∧
      (halvingDrawing hp).crossingPairs.ncard = (halvingDrawing hq).crossingPairs.ncard) := by
  rcases h.halvingGraph_adj hp hq with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨h1.1, h.halvingGraph_eq_and_ncard_crossingPairs_eq hp hq h1.1.1 h1.1.2.1⟩)

/-- **The changes in a mutation** (p. 285). For an even number of points let the point `z` pass over
the halving edge `{x, y}`, and let `deg z = 2 r + 1` before the mutation. Then `deg z` increases by
`2`, the other degrees do not change, and the number of crossings decreases by `r + 1`. -/
theorem page_285_changes (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hn : Even (Fintype.card ι)) (hxy : (halvingGraph p).Adj x y) {r : ℕ}
    (hr : ((halvingGraph p).neighborSet z).ncard = 2 * r + 1) :
    ((halvingGraph q).neighborSet z).ncard = 2 * r + 1 + 2 ∧
      (∀ i ≠ z, ((halvingGraph q).neighborSet i).ncard = ((halvingGraph p).neighborSet i).ncard) ∧
      (halvingDrawing hp).crossingPairs.ncard =
        (halvingDrawing hq).crossingPairs.ncard + (r + 1) := by
  have h1 := h.two_mul_ncard_crossingPairs hp hq hn hxy
  exact ⟨hr ▸ h.ncard_neighborSet_eq_add_two hp hq hxy, fun i hi => h.ncard_neighborSet_eq hp hq hi,
    by omega⟩

end LecturesOnDiscreteGeometry
