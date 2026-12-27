module

public import LecturesOnDiscreteGeometry.Chapter11.PlanarKSets
public import TopComb.KSets.ConvexPositionHalving
public import TopComb.KSets.LovaszLemma
import LecturesOnDiscreteGeometry.Chapter11.KSetsAndKFacets
import TopComb.KSets.Interleaving

/-!
# Chapter 11: Halving facets and the Lovász lemma

J. Matoušek, *Lectures on Discrete Geometry*, Sections 11.3 and 11.4, pp. 277–279 and 284.

The points are given as a family `p` with values in `ℝ^d = EuclideanSpace ℝ (Fin d)`. General
position, `InGeneralPosition p`, means that any at most `d + 1` of the points are affinely
independent. The set `halvingFacets p` consists of the sets `T` of `d` indices such that the
hyperplane through the points of `T` has the same number of points on both sides. In the plane these
are the edges of the graph `halvingGraph p`. The order type `orderType p` assigns to each
`(d + 1)`-tuple of indices the orientation of the points.
-/

public section

open Finset Module EuclideanSpace TopComb.KSets TopComb.OrderTypes

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} {d : ℕ}

/-- **Lemma 11.3.1** (p. 277), the interleaving lemma for halving facets. Let `n` points of `ℝ^d` be
in general position, `n - d` even. Let `T` consist of `d - 1` of them, and let the hyperplane
`f = 0` contain the points of `T` and no other point. The two sides contain different numbers of
points. If the side `f > 0` contains more points and `r` points on the side `f < 0` complete `T` to
a halving facet, then `r + 1` points on the side `f > 0` complete `T` to a halving facet. -/
theorem lemma_11_3_1 [Finite ι] [DecidableEq ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (hn : Even (Nat.card ι + d)) {T : Finset ι} (hT : #T + 1 = d)
    {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} (hf : ∀ i, f (p i) = 0 ↔ i ∈ T) :
    {i | f (p i) < 0}.ncard ≠ {i | 0 < f (p i)}.ncard ∧
      ({i | f (p i) < 0}.ncard < {i | 0 < f (p i)}.ncard →
        {i | insert i T ∈ halvingFacets p ∧ 0 < f (p i)}.ncard =
          {i | insert i T ∈ halvingFacets p ∧ f (p i) < 0}.ncard + 1) := by
  have h0 : ∀ i ∈ T, f (p i) = 0 := fun i hi => (hf i).2 hi
  have h1 : ∀ i ∉ T, f (p i) ≠ 0 := fun i hi h => hi ((hf i).1 h)
  refine ⟨fun h => ?_, ncard_halvingFacets_pos_eq_add_one hp hT hn h0 h1⟩
  have h2 := ncard_pos_sub_ncard_neg_halvingFacets hp hT hn h0 h1
  have h3 := ncard_pos_sub_ncard_neg_halvingFacets (h := -f) hp hT hn
    (fun i hi => by simp [h0 i hi]) fun i hi => by simpa using h1 i hi
  simp only [neg_apply, Left.neg_pos_iff, Left.neg_neg_iff] at h3
  rw [h] at h2 h3
  simp only [lt_irrefl, ite_false] at h2 h3
  omega

/-- **Corollary 11.3.2** (p. 278), the Lovász lemma. Let `n` points of `ℝ^d` be in general position,
and let the line `ℓ` not be parallel to any halving facet. Then `ℓ` meets the relative interiors of
at most `C(n, d - 1) ≤ n^(d - 1)` halving facets, and of at most half of this number if `d ≥ 2`. -/
theorem corollary_11_3_2 [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hℓ : finrank ℝ ℓ.direction = 1)
    (hpar : ∀ T ∈ halvingFacets p, ¬ ℓ.direction ≤ vectorSpan ℝ (p '' T)) :
    {T ∈ halvingFacets p |
        ((ℓ : Set _) ∩ intrinsicInterior ℝ (convexHull ℝ (p '' T))).Nonempty}.ncard ≤
          (Nat.card ι).choose (d - 1) ∧
      (Nat.card ι).choose (d - 1) ≤ Nat.card ι ^ (d - 1) ∧
      (2 ≤ d → 2 * {T ∈ halvingFacets p |
        ((ℓ : Set _) ∩ intrinsicInterior ℝ (convexHull ℝ (p '' T))).Nonempty}.ncard ≤
          (Nat.card ι).choose (d - 1)) := by
  rcases (ℓ : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp only [h, Set.empty_inter, Set.not_nonempty_empty, and_false, Set.ofPred_false,
      Set.ncard_empty]
    exact ⟨Nat.zero_le _, Nat.choose_le_pow _ _, fun _ => Nat.zero_le _⟩
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hℓ
  have h1 : ∀ x ∈ ℓ, ∃ t : ℝ, a + t • (v : EuclideanSpace ℝ (Fin d)) = x := fun x hx => by
    obtain ⟨t, ht⟩ := hv ⟨x -ᵥ a, AffineSubspace.vsub_mem_direction hx ha⟩
    refine ⟨t, ?_⟩
    have h2 : t • (v : EuclideanSpace ℝ (Fin d)) = x - a := congrArg Subtype.val ht
    rw [h2, add_sub_cancel]
  have h2 : ∀ T ∈ halvingFacets p, (v : EuclideanSpace ℝ (Fin d)) ∉ vectorSpan ℝ (p '' T) := by
    refine fun T hT h => hpar T hT fun x hx => ?_
    obtain ⟨t, ht⟩ := hv ⟨x, hx⟩
    have h3 : t • (v : EuclideanSpace ℝ (Fin d)) = x := congrArg Subtype.val ht
    exact h3 ▸ Submodule.smul_mem _ t h
  have h3 : {T ∈ halvingFacets p |
        ((ℓ : Set _) ∩ intrinsicInterior ℝ (convexHull ℝ (p '' T))).Nonempty} ⊆
      {T ∈ halvingFacets p | ∃ t : ℝ, a + t • (v : EuclideanSpace ℝ (Fin d)) ∈
        intrinsicInterior ℝ (convexHull ℝ (p '' T))} := by
    rintro T ⟨hT, x, hx, hx'⟩
    obtain ⟨t, rfl⟩ := h1 x hx
    exact ⟨hT, t, hx'⟩
  have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
  exact ⟨h4.trans (ncard_halvingFacets_intrinsicInterior_le hp a h2), Nat.choose_le_pow _ _,
    fun hd => (Nat.mul_le_mul_left 2 h4).trans
      (two_mul_ncard_halvingFacets_intrinsicInterior_le hd hp a h2)⟩

/-- **The graph of halving edges** (p. 283). For a finite set `X` in the plane two points are
adjacent in `halvingGraph` if and only if they are the ends of a halving edge. -/
theorem page_283_halving_graph [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X : Finset (EuclideanSpace ℝ (Fin 2))} (x y : X) :
    (halvingGraph ((↑) : X → EuclideanSpace ℝ (Fin 2))).Adj x y ↔ x ≠ y ∧
      s((x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))) ∈ halvingEdges X := by
  rw [halvingGraph_adj]
  refine and_congr_right fun h => ?_
  rw [← page_266_halving_edges x y h]
  convert Iff.rfl

variable [DecidableEq ι] {p q : ι → EuclideanSpace ℝ (Fin 2)}

/-- **The degrees are odd** (p. 284): for an even number of points in general position in the plane
every point lies on an odd number of halving edges. -/
theorem page_284_odd_degrees [Finite ι] (hp : InGeneralPosition p) (hn : Even (Nat.card ι))
    (i : ι) : Odd ((halvingGraph p).neighborSet i).ncard :=
  odd_ncard_neighborSet_halvingGraph hp hn i

/-- **The order type determines the graph of halving edges and its crossings** (p. 284). Let two
families of points in general position in the plane have the same order type. Then the halving edges
are the same, and two different edges cross for one family if and only if they cross for the other
one. -/
theorem page_284_order_type (hp : InGeneralPosition p) (hq : InGeneralPosition q)
    (h : orderType p = orderType q) :
    halvingGraph p = halvingGraph q ∧
      ∀ i j k l, (halvingGraph p).Adj i j → (halvingGraph p).Adj k l → s(i, j) ≠ s(k, l) →
        ((openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty ↔
          (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty) :=
  ⟨halvingGraph_eq_of_orderType_eq hp hq h, fun _ _ _ _ h1 h2 h3 =>
    openSegment_inter_nonempty_iff_of_orderType_eq hp h h1.ne h2.ne h3⟩

/-- **Points in convex position** (p. 284). For an even number `n` of points in general position and
in convex position in the plane there are `n / 2` halving edges, each point lies on one of them, and
any two of them cross. -/
theorem page_284_convex_position [Finite ι] (hp : InGeneralPosition p) (hc : ConvexIndependent ℝ p)
    (hn : Even (Nat.card ι)) :
    (halvingGraph p).edgeSet.ncard = Nat.card ι / 2 ∧
      (∀ i, ((halvingGraph p).neighborSet i).ncard = 1) ∧
      ∀ i j k l, (halvingGraph p).Adj i j → (halvingGraph p).Adj k l → s(i, j) ≠ s(k, l) →
        (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty := by
  refine ⟨?_, ncard_neighborSet_halvingGraph_of_convexIndependent hp hc hn, fun _ _ _ _ h1 h2 h3 =>
    openSegment_inter_nonempty_of_convexIndependent hp hc h1 h2 h3⟩
  have := two_mul_ncard_halvingFacets_of_convexIndependent hp hc hn
  rw [ncard_edgeSet_halvingGraph]
  omega

end LecturesOnDiscreteGeometry
