module

public import TopComb.KSets.MutationCrossings
import TopComb.KSets.ConvexPositionHalving
import TopComb.KSets.MutationPaths

/-!
# An identity for the crossings of halving edges

Let `n = 2 m` points in general position in the plane be given, and let `cr` be the number of pairs
of halving edges that cross. If `deg x` is the number of halving edges at the point `x`, then
`cr + ∑ C((deg x + 1) / 2, 2) = C(m, 2)`, where the sum is over all points. All degrees are odd.

Mutations do not change the left side: if the point `z` of degree `2 r + 1` passes over a halving
edge, then the number of crossings decreases by `r + 1`, and `C(r + 1, 2)` increases to
`C(r + 2, 2)`. The points are connected by mutations with points in convex position, for which all
degrees are `1` and any two of the `m` halving edges cross.

## Main results

* `TopComb.KSets.ncard_crossingPairs_eq_of_orderType_eq`: the order type determines the number of
  crossings.
* `TopComb.KSets.ncard_crossingPairs_add_sum_choose_eq_of_mutationStep`: mutations do not change
  the left side.
* `TopComb.KSets.ncard_crossingPairs_add_sum_choose`: **the identity for the number of crossings
  and the degrees**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 11.4.2.
* A. Andrzejak, B. Aronov, S. Har-Peled, R. Seidel, E. Welzl, *Results on k-sets and j-facets via
  continuous motion*, Proc. 14th Annual ACM Symposium on Computational Geometry (1998).
-/

public section

open Finset EuclideanSpace TopComb.Incidences TopComb.OrderTypes

namespace TopComb.KSets

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [DecidableEq ι] {p q : ι → ℝ²}

omit [DecidableEq ι] in
/-- Drawings of the same graph with the same crossings. -/
private theorem crossingPairs_segmentDrawing_eq {G : SimpleGraph ι} {hp : Function.Injective p}
    {hq : Function.Injective q} {hv : AvoidsVertices G p} {hv' : AvoidsVertices G q}
    (h : ∀ i j k l, G.Adj i j → G.Adj k l → s(i, j) ≠ s(k, l) →
      ((openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty ↔
        (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty)) :
    (segmentDrawing G p hp hv).crossingPairs = (segmentDrawing G q hq hv').crossingPairs := by
  ext e
  induction e using Sym2.ind with | _ e e' => ?_
  rw [CrossingDrawing.mk_mem_crossingPairs, CrossingDrawing.mk_mem_crossingPairs]
  refine and_congr_right fun hne => ?_
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  induction e using Sym2.ind with | _ i j => ?_
  induction e' using Sym2.ind with | _ k l => ?_
  rw [interior_segmentDrawing rfl, interior_segmentDrawing rfl, interior_segmentDrawing rfl,
    interior_segmentDrawing rfl]
  exact h i j k l he he' fun h1 => hne (Subtype.ext h1)

/-- **The order type determines the number of crossings** of halving edges. -/
theorem ncard_crossingPairs_eq_of_orderType_eq (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (h : orderType p = orderType q) :
    (halvingDrawing hp).crossingPairs.ncard = (halvingDrawing hq).crossingPairs.ncard := by
  have key : ∀ {G : SimpleGraph ι} (_ : halvingGraph p = G) (hv : AvoidsVertices G q),
      (halvingDrawing hp).crossingPairs.ncard =
        (segmentDrawing G q (hq.injective two_pos) hv).crossingPairs.ncard := by
    rintro G rfl hv
    rw [halvingDrawing, crossingPairs_segmentDrawing_eq fun i j k l h1 h2 h3 =>
      openSegment_inter_nonempty_iff_of_orderType_eq hp h h1.ne h2.ne h3]
  exact key (halvingGraph_eq_of_orderType_eq hp hq h) _

variable [Fintype ι]

/-- If `z` passes over a halving edge, then the left side of the identity does not change. -/
private theorem PassesSegment.add_sum_choose_eq {x y z : ι} (h : PassesSegment p q x y z)
    (hp : InGeneralPosition p) (hq : InGeneralPosition q) (hn : Even (Fintype.card ι))
    (hxy : (halvingGraph p).Adj x y) :
    (halvingDrawing hp).crossingPairs.ncard +
        ∑ i, ((((halvingGraph p).neighborSet i).ncard + 1) / 2).choose 2 =
      (halvingDrawing hq).crossingPairs.ncard +
        ∑ i, ((((halvingGraph q).neighborSet i).ncard + 1) / 2).choose 2 := by
  have h1 := h.two_mul_ncard_crossingPairs hp hq hn hxy
  obtain ⟨r, hr⟩ := odd_ncard_neighborSet_halvingGraph hp (by rwa [Nat.card_eq_fintype_card]) z
  have h2 : ∑ i ∈ univ.erase z, ((((halvingGraph q).neighborSet i).ncard + 1) / 2).choose 2 =
      ∑ i ∈ univ.erase z, ((((halvingGraph p).neighborSet i).ncard + 1) / 2).choose 2 :=
    sum_congr rfl fun i hi => by rw [h.ncard_neighborSet_eq hp hq (ne_of_mem_erase hi)]
  rw [← add_sum_erase _ _ (mem_univ z), ← add_sum_erase _ _ (mem_univ z), h2,
    h.ncard_neighborSet_eq_add_two hp hq hxy, hr, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
    show (2 * r + 1 + 2 + 1) / 2 = r + 1 + 1 by omega, Nat.choose_succ_succ' (r + 1) 1,
    Nat.choose_one_right, one_add_one_eq_two]
  omega

/-- **Mutations do not change the sum** of the number of crossings and of the numbers
`C((deg i + 1) / 2, 2)`, for an even number of points in general position in the plane. -/
theorem ncard_crossingPairs_add_sum_choose_eq_of_mutationStep (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hn : Even (Fintype.card ι))
    (h : orderType p = orderType q ∨ ∃ T, IsMutation p q T) :
    (halvingDrawing hp).crossingPairs.ncard +
        ∑ i, ((((halvingGraph p).neighborSet i).ncard + 1) / 2).choose 2 =
      (halvingDrawing hq).crossingPairs.ncard +
        ∑ i, ((((halvingGraph q).neighborSet i).ncard + 1) / 2).choose 2 := by
  rcases h with h | ⟨T, hT⟩
  · rw [ncard_crossingPairs_eq_of_orderType_eq hp hq h, halvingGraph_eq_of_orderType_eq hp hq h]
  obtain ⟨x, y, z, -, h⟩ := hT.exists_passesSegment hp hq
  by_cases h1 : (halvingGraph p).Adj x y
  · exact h.add_sum_choose_eq hp hq hn h1
  by_cases h2 : (halvingGraph q).Adj x y
  · exact (h.symm.add_sum_choose_eq hq hp hn h2).symm
  have h3 : ¬ (halvingGraph p).Adj x z := by
    have := h.halvingGraph_adj hp hq
    tauto
  obtain ⟨h4, h5⟩ := h.halvingGraph_eq_and_ncard_crossingPairs_eq hp hq h1 h3
  rw [h5, h4]

/-- **The identity for the crossings of halving edges.** For `n = 2 m` points in general position in
the plane the number of pairs of halving edges that cross and the numbers `C((deg i + 1) / 2, 2)`,
where `deg i` is the number of halving edges at the point `p i`, have the sum `C(m, 2)`. -/
theorem ncard_crossingPairs_add_sum_choose (hp : InGeneralPosition p) {m : ℕ}
    (hn : Fintype.card ι = 2 * m) :
    (halvingDrawing hp).crossingPairs.ncard +
        ∑ i, ((((halvingGraph p).neighborSet i).ncard + 1) / 2).choose 2 = m.choose 2 := by
  have hn' : Even (Fintype.card ι) := ⟨m, by omega⟩
  -- points in convex position
  let s : ι → ℝ := fun i => (Fintype.equivFin ι i : ℕ)
  have hs : Function.Injective s := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  have hq := inGeneralPosition_parabola hs
  have hc := convexIndependent_parabola hs
  have key : ∀ {q : ι → ℝ²}, Relation.ReflTransGen MutationStep p q → ∀ hq : InGeneralPosition q,
      (halvingDrawing hp).crossingPairs.ncard +
          ∑ i, ((((halvingGraph p).neighborSet i).ncard + 1) / 2).choose 2 =
        (halvingDrawing hq).crossingPairs.ncard +
          ∑ i, ((((halvingGraph q).neighborSet i).ncard + 1) / 2).choose 2 := by
    intro q h
    induction h with
    | refl => exact fun _ => rfl
    | tail _ h1 ih =>
      exact fun hq =>
        (ih h1.1).trans (ncard_crossingPairs_add_sum_choose_eq_of_mutationStep h1.1 hq hn' h1.2.2)
  rw [key (reflTransGen_mutationStep hp hq) hq,
    ncard_crossingPairs_halvingGraph_of_convexIndependent hq hc
      (by rw [Nat.card_eq_fintype_card, hn])]
  simp [ncard_neighborSet_halvingGraph_of_convexIndependent hq hc
    (by rwa [Nat.card_eq_fintype_card])]

end TopComb.KSets
