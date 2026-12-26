module

public import TopComb.Carriers.Lattices
public import TopComb.LatticeComplements.PieceQuotient

/-!
# The homotopy complementation formula without the antichain condition

Let `L` be a bounded lattice and `z` an element different from `⊥` and `⊤`. If the complements of
`z` form an antichain, then the poset of the elements different from `⊥` and `⊤` is homotopy
equivalent to a wedge of suspensions, one for each complement of `z`
(`TopComb.Carriers.nonempty_homotopyEquiv_wedge_of_isCompl`). In general it is homotopy
equivalent to a quotient space of a wedge with one summand for each pair `x ≤ y` of complements.

Let `S` be a subset of a poset, `U` a subset, and `N = S \ U`. For `x ≤ y` in `U` let
`intervalPiece S U x y` be the set of all `w ∈ S` with `x ≤ w ≤ y` or with `w ∉ U` and `w < x` or
`y < w`. The summand of the pair is the pointed quotient space
`|Δ(intervalPiece S U x y)| / |Δ(N)|`, in which all points of `|Δ(N)|` are identified.

* `TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPieces`: if `Δ(N)` is contractible,
  then `Δ(S)` is homotopy equivalent to the quotient of the wedge of these spaces in which the
  points of different summands that are the same point of `|Δ(S)|` are identified.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece`: the summand of `x ≤ y` is
  homotopy equivalent to the suspension of the order complex of the elements `w ∈ N` with `w < x`,
  `x < w < y` or `y < w`. If `U` is convex in `S`, this is the suspension of the join of the order
  complexes of `N_{< x}` and `N_{> y}`
  (`TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece_join`).
* `TopComb.LatticeComplements.nonempty_homeomorph_wedge_of_isAntichain`: if `U` is an antichain,
  then nothing is identified in the wedge.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces` and
  `TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPiece`: the case of the complements
  of an element of a bounded lattice.

All posets and lattices may be infinite.

## References

* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.15 and
  the remarks after it, which describe a formula of this kind from A. Björner, *A general homotopy
  complementation formula*, Discrete Math.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.LatticeComplements

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

section Poset

variable {X : Type*} [PartialOrder X] {S U : Set X}

/-- The pairs `x ≤ y` of elements of `U`. -/
abbrev ComparablePairs (U : Set X) : Type _ := {p : X × X // p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≤ p.2}

/-- The elements of `S` in the interval `[x, y]`, together with the elements of `S \ U` that are
smaller than `x` or greater than `y`. -/
def intervalPiece (S U : Set X) (x y : X) : Set X :=
  (S ∩ Iio x) \ U ∪ S ∩ Icc x y ∪ (S ∩ Ioi y) \ U

theorem intervalPiece_subset (x y : X) : intervalPiece S U x y ⊆ S := by
  rintro w ((h | h) | h)
  · exact h.1.1
  · exact h.1
  · exact h.1.1

/-- The order complexes of two subsets intersect in the order complex of the intersection. -/
private theorem fullSub_inf (S T : Set X) : Δ[S] ⊓ Δ[T] = Δ[S ∩ T] := SetLike.ext fun σ => by
  rw [mem_inf, mem_fullSub, mem_fullSub, mem_fullSub, subset_inter_iff]
  tauto

private theorem fullSub_mono {S T : Set X} (h : S ⊆ T) : Δ[S] ≤ Δ[T] :=
  fun _ hσ => mem_fullSub.2 ⟨(mem_fullSub.1 hσ).1, (mem_fullSub.1 hσ).2.trans h⟩

/-- **The homotopy complementation formula without the antichain condition, for posets.** Let `S`
and `U` be subsets of a poset, usually `U ⊆ S`, such that the order complex of `N = S \ U` is
contractible. For `x ≤ y` in `U` let `B x y` consist of the elements of `S` between `x` and `y` and
of the elements of `N` that are smaller than `x` or greater than `y`. Then `|Δ(S)|` is homotopy
equivalent to the quotient of the wedge, over all pairs `x ≤ y` in `U`, of the pointed spaces
`|Δ(B x y)| / |Δ(B x y ∩ N)|` in which the points of different summands that are the same point of
`|Δ(S)|` are identified. The poset and the set `U` may be infinite. -/
theorem nonempty_homotopyEquiv_intervalPieces
    (hcontr : ContractibleSpace (Poly Δ[S \ U])) :
    Nonempty (Poly Δ[S] ≃ₕ GluedWedge Δ[S \ U]
      fun p : ComparablePairs U => Δ[intervalPiece S U p.1.1 p.1.2]) := by
  classical
  refine nonempty_homotopyEquiv_gluedWedge (fullSub_mono sdiff_subset)
    (fun p => fullSub_mono (intervalPiece_subset _ _)) fun σ hσ => ?_
  obtain ⟨hne, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
  by_cases hU : ∃ u ∈ σ, u ∈ U
  · -- the smallest and the largest element in `U`
    have hne' : (σ.filter (· ∈ U)).Nonempty := by
      obtain ⟨u, hu, huU⟩ := hU
      exact ⟨u, Finset.mem_filter.2 ⟨hu, huU⟩⟩
    obtain ⟨x, hx, hmin⟩ := (σ.filter (· ∈ U)).exists_minimal hne'
    obtain ⟨y, hy, hmax⟩ := (σ.filter (· ∈ U)).exists_maximal hne'
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    have hxle : ∀ w ∈ σ, w ∈ U → x ≤ w := fun w hw hwU =>
      (hch x hx'.1 w hw).elim id fun h => hmin (Finset.mem_filter.2 ⟨hw, hwU⟩) h
    have hley : ∀ w ∈ σ, w ∈ U → w ≤ y := fun w hw hwU =>
      (hch w hw y hy'.1).elim id fun h => hmax (Finset.mem_filter.2 ⟨hw, hwU⟩) h
    refine Or.inr ⟨⟨(x, y), hx'.2, hy'.2, hxle y hy'.1 hy'.2⟩,
      mem_fullSub_orderComplex.2 ⟨hne, hch, fun w hw => ?_⟩⟩
    by_cases hxw : x ≤ w
    · by_cases hwy : w ≤ y
      · exact Or.inl (Or.inr ⟨hS w hw, hxw, hwy⟩)
      · exact Or.inr ⟨⟨hS w hw, lt_of_le_not_ge ((hch w hw y hy'.1).resolve_left hwy) hwy⟩,
          fun h => hwy (hley w hw h)⟩
    · exact Or.inl (Or.inl ⟨⟨hS w hw, lt_of_le_not_ge ((hch w hw x hx'.1).resolve_right hxw) hxw⟩,
        fun h => hxw (hxle w hw h)⟩)
  · exact Or.inl (mem_fullSub_orderComplex.2 ⟨hne, hch, fun w hw =>
      ⟨hS w hw, fun h => hU ⟨w, hw, h⟩⟩⟩)

/-- **The summands of the formula.** For `x ≤ y` in `U ⊆ S` and `N = S \ U` the pointed space
`|Δ(intervalPiece S U x y)| / |Δ(N)|` is homotopy equivalent to the suspension of the order complex
of all `w ∈ N` with `w < x`, `x < w < y` or `y < w`. -/
theorem nonempty_homotopyEquiv_intervalPiece [DecidableEq X] {x y : X} (hx : x ∈ S) (hxU : x ∈ U)
    (hyU : y ∈ U) (hxy : x ≤ y) :
    Nonempty (Piece Δ[S \ U] Δ[intervalPiece S U x y] ≃ₕ
      Poly (suspension Δ[{w ∈ S \ U | w < x ∨ w ∈ Ioo x y ∨ y < w}])) := by
  have hc : ContractibleSpace (Poly Δ[intervalPiece S U x y]) := by
    refine contractibleSpace_poly_fullSub_of_comparable (c := x)
      (Or.inl (Or.inr ⟨hx, le_rfl, hxy⟩)) ?_
    rintro w ((h | h) | h)
    · exact Or.inl h.1.2.le
    · exact Or.inr h.2.1
    · exact Or.inr (hxy.trans h.1.2.le)
  have key := nonempty_homotopyEquiv_piece Δ[S \ U] Δ[intervalPiece S U x y]
  have hset : S \ U ∩ intervalPiece S U x y = {w ∈ S \ U | w < x ∨ w ∈ Ioo x y ∨ y < w} := by
    ext w
    constructor
    · rintro ⟨hw, (h | h) | h⟩
      · exact ⟨hw, Or.inl h.1.2⟩
      · exact ⟨hw, Or.inr (Or.inl ⟨h.2.1.lt_of_ne fun h' => hw.2 (h' ▸ hxU),
          h.2.2.lt_of_ne fun h' => hw.2 (h' ▸ hyU)⟩)⟩
      · exact ⟨hw, Or.inr (Or.inr h.1.2)⟩
    · rintro ⟨hw, h | h | h⟩
      · exact ⟨hw, Or.inl (Or.inl ⟨⟨hw.1, h⟩, hw.2⟩)⟩
      · exact ⟨hw, Or.inl (Or.inr ⟨hw.1, h.1.le, h.2.le⟩)⟩
      · exact ⟨hw, Or.inr ⟨⟨hw.1, h⟩, hw.2⟩⟩
  rwa [fullSub_inf, hset] at key

/-! ### Joins -/

/-- If every element of `A` is smaller than every element of `B`, then the suspension of the order
complex of `A ∪ B` is homeomorphic to the suspension of the join of the order complexes. -/
theorem nonempty_homeomorph_suspension_union [DecidableEq X] {A B : Set X}
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    Nonempty (Poly (suspension Δ[A ∪ B]) ≃ₜ Poly (suspension ((Δ[A]).join Δ[B]))) := by
  classical
  let c : X ↪ X ⊕ X :=
    { toFun := fun x => if x ∈ A then Sum.inl x else Sum.inr x
      inj' := fun x y hxy => by
        dsimp only at hxy
        split_ifs at hxy
        · exact Sum.inl_injective hxy
        · exact Sum.inr_injective hxy }
  have hc : ∀ s ∈ (Δ[A]).join Δ[B], (s.image (Sum.elim id id)).image c = s := by
    intro s hs
    obtain ⟨-, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
    rw [Finset.image_image]
    refine (Finset.image_congr fun x hx => ?_).trans Finset.image_id
    rcases x with x | x
    · have hxA : x ∈ A := hl.elim
        (fun h => (Finset.notMem_empty x (h ▸ Finset.mem_toLeft.2 hx)).elim)
        fun h => (mem_fullSub_orderComplex.1 h).2.2 x (Finset.mem_toLeft.2 hx)
      exact ite_eq_left hxA
    · have hxB : x ∈ B := hr.elim
        (fun h => (Finset.notMem_empty x (h ▸ Finset.mem_toRight.2 hx)).elim)
        fun h => (mem_fullSub_orderComplex.1 h).2.2 x (Finset.mem_toRight.2 hx)
      exact ite_eq_right fun hxA => lt_irrefl x (h x hxA x hxB)
  have hmap : (Δ[A ∪ B]).map c = (Δ[A]).join Δ[B] := by
    rw [← map_join_fullSub_orderComplex fun a ha b hb => Or.inl (h a ha b hb)]
    refine SetLike.ext fun s => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
      rwa [hc r hr]
    · exact fun hs => ⟨_, mem_map_iff.2 ⟨s, hs, rfl⟩, hc s hs⟩
  exact ⟨(relabelHomeomorph _ (c.sumMap (Function.Embedding.refl Bool))).trans
    (congrHomeomorph (by rw [map_suspension, hmap]))⟩

/-- **The summands of the formula for a convex set.** Let `U ⊆ S` be a set that contains with `x`
and `y` all elements of `S` between them, and `N = S \ U`. For `x ≤ y` in `U` the pointed space
`|Δ(intervalPiece S U x y)| / |Δ(N)|` is homotopy equivalent to the suspension of the join
`Δ(N_{< x}) * Δ(N_{> y})`. -/
theorem nonempty_homotopyEquiv_intervalPiece_join [DecidableEq X]
    (hU : ∀ x ∈ U, ∀ y ∈ U, S ∩ Icc x y ⊆ U) {x y : X} (hx : x ∈ S) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxy : x ≤ y) :
    Nonempty (Piece Δ[S \ U] Δ[intervalPiece S U x y] ≃ₕ
      Poly (suspension ((Δ[(S ∩ Iio x) \ U]).join Δ[(S ∩ Ioi y) \ U]))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_intervalPiece hx hxU hyU hxy
  have hset : {w ∈ S \ U | w < x ∨ w ∈ Ioo x y ∨ y < w} = (S ∩ Iio x) \ U ∪ (S ∩ Ioi y) \ U := by
    ext w
    constructor
    · rintro ⟨hw, h | h | h⟩
      · exact Or.inl ⟨⟨hw.1, h⟩, hw.2⟩
      · exact (hw.2 (hU x hxU y hyU ⟨hw.1, h.1.le, h.2.le⟩)).elim
      · exact Or.inr ⟨⟨hw.1, h⟩, hw.2⟩
    · rintro (h | h)
      · exact ⟨⟨h.1.1, h.2⟩, Or.inl h.1.2⟩
      · exact ⟨⟨h.1.1, h.2⟩, Or.inr (Or.inr h.1.2)⟩
  rw [hset] at e
  obtain ⟨e'⟩ := nonempty_homeomorph_suspension_union (A := (S ∩ Iio x) \ U)
    (B := (S ∩ Ioi y) \ U) fun a ha b hb => (ha.1.2.trans_le hxy).trans hb.1.2
  exact ⟨e.trans e'.toHomotopyEquiv⟩

/-- **Antichains.** If `U` is an antichain, then the pairs `x ≤ y` in `U` are the pairs `(y, y)`,
and no two different points of the wedge are identified. -/
theorem nonempty_homeomorph_wedge_of_isAntichain (hU : IsAntichain (· ≤ ·) U) :
    Nonempty (GluedWedge Δ[S \ U]
        (fun p : ComparablePairs U => Δ[intervalPiece S U p.1.1 p.1.2]) ≃ₜ
      PieceWedge Δ[S \ U] fun p : ComparablePairs U => Δ[intervalPiece S U p.1.1 p.1.2]) := by
  have hmem : ∀ p : ComparablePairs U, ∀ w ∈ U, w ∈ intervalPiece S U p.1.1 p.1.2 →
      p.1 = (w, w) := by
    rintro ⟨⟨x, y⟩, hx, hy, hxy⟩ w hw ((h | h) | h)
    · exact (h.2 hw).elim
    · exact Prod.ext (hU.eq hx hw h.2.1) (hU.eq hw hy h.2.2).symm
    · exact (h.2 hw).elim
  refine ⟨gluedWedgeHomeomorph fun p q hpq σ hσ => ?_⟩
  obtain ⟨⟨hσ, hp⟩, -, hq⟩ := hσ
  exact ⟨hσ, fun w hw => ⟨intervalPiece_subset _ _ (hp hw), fun hwU =>
    hpq (Subtype.ext ((hmem p w hwU (hp hw)).trans (hmem q w hwU (hq hw)).symm))⟩⟩

end Poset

/-! ### Complements in lattices -/

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {z : L}

/-- The complements of `z` are different from `⊥` and `⊤` if `z` is. -/
theorem ne_bot_and_ne_top_of_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤) {y : L} (h : IsCompl z y) :
    y ≠ ⊥ ∧ y ≠ ⊤ :=
  ⟨fun h' => htop (eq_top_of_isCompl_bot (h' ▸ h)), fun h' => hbot (eq_bot_of_isCompl_top (h' ▸ h))⟩

/-- The elements between two complements of `z` are complements of `z`. -/
theorem isCompl_of_mem_Icc {x y w : L} (hx : IsCompl z x) (hy : IsCompl z y) (hw : w ∈ Icc x y) :
    IsCompl z w :=
  ⟨hy.disjoint.mono_right hw.2, hx.codisjoint.mono_right hw.1⟩

/-- The set that belongs to a pair `x ≤ y` of complements of `z`: the interval `[x, y]` and the
elements of the open intervals `(⊥, x)` and `(y, ⊤)` that are no complements of `z`. -/
def complementPiece (z x y : L) : Set L :=
  Ioo ⊥ x \ {w | IsCompl z w} ∪ Icc x y ∪ Ioo y ⊤ \ {w | IsCompl z w}

private theorem inter_Iio (x : L) : {y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Iio x = Ioo ⊥ x := by
  ext w
  exact ⟨fun h => ⟨bot_lt_iff_ne_bot.2 h.1.1, h.2⟩,
    fun h => ⟨⟨h.1.ne', (h.2.trans_le le_top).ne⟩, h.2⟩⟩

private theorem inter_Ioi (x : L) : {y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Ioi x = Ioo x ⊤ := by
  ext w
  exact ⟨fun h => ⟨h.2, lt_top_iff_ne_top.2 h.1.2⟩,
    fun h => ⟨⟨(bot_le.trans_lt h.1).ne', h.2.ne⟩, h.1⟩⟩

private theorem intervalPiece_eq (hbot : z ≠ ⊥) (htop : z ≠ ⊤) {x y : L} (hx : IsCompl z x)
    (hy : IsCompl z y) :
    intervalPiece {y : L | y ≠ ⊥ ∧ y ≠ ⊤} {w | IsCompl z w} x y = complementPiece z x y := by
  rw [intervalPiece, complementPiece, inter_Iio, inter_Ioi, inter_eq_right.2 fun w hw =>
    ne_bot_and_ne_top_of_isCompl hbot htop (isCompl_of_mem_Icc hx hy hw)]

/-- **The homotopy complementation formula without the antichain condition** (compare A. Björner,
*Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.15 and p. 1853). Let `z` be an
element of a bounded lattice, different from `⊥` and `⊤`, and let `N` be the poset of all elements
that are different from `⊥` and `⊤` and are no complements of `z`. For complements `x ≤ y` of `z`
let `B x y` consist of the interval `[x, y]` and of the elements of `N` that are smaller than `x` or
greater than `y`. The realization of the order complex of the elements different from `⊥` and `⊤` is
homotopy equivalent to the quotient of the wedge, over all pairs `x ≤ y` of complements of `z`, of
the pointed spaces `|Δ(B x y)| / |Δ(B x y ∩ N)|` in which the points of different summands that are
the same point of the order complex are identified. The lattice may be infinite. The homotopy types
of the summands are given by
`TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPiece`. -/
theorem nonempty_homotopyEquiv_complementPieces (hbot : z ≠ ⊥) (htop : z ≠ ⊤) :
    Nonempty (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}] ≃ₕ
      GluedWedge Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
        fun p : ComparablePairs {y | IsCompl z y} => Δ[complementPiece z p.1.1 p.1.2]) := by
  have key := nonempty_homotopyEquiv_intervalPieces (contractibleSpace_diff_isCompl hbot htop)
  have h : (fun p : ComparablePairs {y | IsCompl z y} =>
      Δ[intervalPiece {y : L | y ≠ ⊥ ∧ y ≠ ⊤} {y | IsCompl z y} p.1.1 p.1.2]) =
      fun p => Δ[complementPiece z p.1.1 p.1.2] :=
    funext fun p => by rw [intervalPiece_eq hbot htop p.2.1 p.2.2.1]
  rwa [h] at key

/-- **The summands of the homotopy complementation formula.** Let `x ≤ y` be complements of `z`.
The summand of the pair in `TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces` is
homotopy equivalent to the suspension of the join of the order complexes of the elements of the open
intervals `(⊥, x)` and `(y, ⊤)` that are no complements of `z`. -/
theorem nonempty_homotopyEquiv_complementPiece [DecidableEq L] (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    {x y : L} (hx : IsCompl z x) (hy : IsCompl z y) (hxy : x ≤ y) :
    Nonempty (Piece Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}] Δ[complementPiece z x y] ≃ₕ
      Poly (suspension ((Δ[Ioo ⊥ x \ {w | IsCompl z w}]).join
        Δ[Ioo y ⊤ \ {w | IsCompl z w}]))) := by
  have key := nonempty_homotopyEquiv_intervalPiece_join
    (S := {y : L | y ≠ ⊥ ∧ y ≠ ⊤}) (U := {y | IsCompl z y})
    (fun a ha b hb w hw => isCompl_of_mem_Icc ha hb hw.2)
    (ne_bot_and_ne_top_of_isCompl hbot htop hx) hx hy hxy
  rwa [intervalPiece_eq hbot htop hx hy, inter_Iio, inter_Ioi] at key

/-- **The case of an antichain.** If the complements of `z` form an antichain, then in
`TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces` the pairs are the pairs
`(y, y)`, and no two different points of the wedge are identified. -/
theorem nonempty_homeomorph_complementWedge_of_isAntichain (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) :
    Nonempty (GluedWedge Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
        (fun p : ComparablePairs {y | IsCompl z y} => Δ[complementPiece z p.1.1 p.1.2]) ≃ₜ
      PieceWedge Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]
        fun p : ComparablePairs {y | IsCompl z y} => Δ[complementPiece z p.1.1 p.1.2]) := by
  have key := nonempty_homeomorph_wedge_of_isAntichain (S := {y : L | y ≠ ⊥ ∧ y ≠ ⊤}) hanti
  have h : (fun p : ComparablePairs {y | IsCompl z y} =>
      Δ[intervalPiece {y : L | y ≠ ⊥ ∧ y ≠ ⊤} {y | IsCompl z y} p.1.1 p.1.2]) =
      fun p => Δ[complementPiece z p.1.1 p.1.2] :=
    funext fun p => by rw [intervalPiece_eq hbot htop p.2.1 p.2.2.1]
  rwa [h] at key

/-- If the complements of `z` form an antichain, then no element of the open intervals `(⊥, y)` and
`(y, ⊤)` at a complement `y` is a complement of `z`. -/
theorem Ioo_diff_isCompl_of_isAntichain (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) {y : L}
    (hy : IsCompl z y) :
    Ioo ⊥ y \ {w | IsCompl z w} = Ioo ⊥ y ∧ Ioo y ⊤ \ {w | IsCompl z w} = Ioo y ⊤ :=
  ⟨sdiff_eq_left.2 (disjoint_left.2 fun _ hw h => hw.2.ne (hanti.eq h hy hw.2.le)),
    sdiff_eq_left.2 (disjoint_left.2 fun _ hw h => hw.1.ne (hanti.eq hy h hw.1.le))⟩

end Lattice

end TopComb.LatticeComplements
