module

public import Mathlib.Analysis.Convex.Independent
public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.OrderTypes.Orientation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TopComb.Convex.GenericConfigurations
import TopComb.LinAlg.LiftedFlats

/-!
# Properties of points that are determined by the order type

Let `p i`, `i ∈ ι`, be points of `ℝ^d`. The order type of the family determines whether the points
are in general position. If the family contains `d + 1` affinely independent points, then the order
type determines which of the points lie in the convex hull of which others, and so whether the
points are convex independent.

The proofs use barycentric coordinates. If a point `x` replaces the vertex `p i` of a simplex, then
the orientation is multiplied by the sign of the `i`-th barycentric coordinate of `x`. A point of
the convex hull of a set lies in a simplex with vertices in the set, which can be extended to a
simplex of dimension `d` with vertices in the family.

## Main results

* `TopComb.OrderTypes.inGeneralPosition_iff_orderType`: general position of at least `d + 1` points.
* `TopComb.OrderTypes.affineSpan_eq_top_iff_orderType`: the points span `ℝ^d` if and only if the
  order type is not `0`.
* `TopComb.OrderTypes.mem_convexHull_range_iff`,
  `TopComb.OrderTypes.mem_interior_convexHull_range_iff`: **points of a simplex** and of its
  interior by orientations.
* `TopComb.OrderTypes.mem_convexHull_image_iff_of_orderType_eq`: **the order type determines the
  points of the family in a convex hull of points of the family**.
* `TopComb.OrderTypes.convexIndependent_iff_of_orderType_eq`,
  `TopComb.OrderTypes.convexIndependent_iff_of_orderType_eq_of_inGeneralPosition`: **the order type
  determines convex independence**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 9.3, Exercise 9.3.1.
-/

public section

noncomputable section

open Finset Function Module

namespace TopComb.OrderTypes

variable {ι : Type*} {d : ℕ}

/-! ### General position -/

/-- **General position is determined by the order type**: at least `d + 1` points of `ℝ^d` are in
general position if and only if the orientation of any `d + 1` different points is not `0`. -/
theorem inGeneralPosition_iff_orderType [Fintype ι] (hι : d + 1 ≤ Fintype.card ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} : EuclideanSpace.InGeneralPosition p ↔
      ∀ t : Fin (d + 1) → ι, Injective t → orderType p t ≠ 0 := by
  classical
  rw [inGeneralPosition_iff_of_card hι]
  constructor
  · intro h t ht
    have h1 := h (univ.image t) (by rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin])
    let f : Fin (d + 1) ↪ univ.image t :=
      ⟨fun i => ⟨t i, mem_image_of_mem t (mem_univ i)⟩,
        fun i j hij => ht (congrArg Subtype.val hij)⟩
    have h2 := h1.comp_embedding f
    exact orderType_ne_zero_iff.2 h2
  · intro h s hs
    let e : Fin (d + 1) ≃ s := (s.equivFinOfCardEq hs).symm
    have h1 : AffineIndependent ℝ ((fun i : s => p i) ∘ e) :=
      orderType_ne_zero_iff.1 (h (fun i => e i) (Subtype.val_injective.comp e.injective))
    exact (affineIndependent_equiv e).1 h1

/-- Different points of a family in general position are affinely independent, if there are at most
`d + 1` of them. -/
theorem affineIndependent_comp_of_inGeneralPosition {κ : Type*} [Fintype κ]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p) {g : κ → ι}
    (hg : Injective g) (hκ : Fintype.card κ ≤ d + 1) : AffineIndependent ℝ (p ∘ g) := by
  classical
  let f : κ ↪ univ.image g :=
    ⟨fun i => ⟨g i, mem_image_of_mem g (mem_univ i)⟩, fun i j hij => hg (congrArg Subtype.val hij)⟩
  have h1 := (hp (univ.image g) (by rwa [card_image_of_injective _ hg])).comp_embedding f
  exact h1

/-! ### Extension to a simplex -/

/-- Affinely independent members of a family of points that spans `ℝ^d` belong to `d + 1` affinely
independent members of the family. -/
theorem exists_affineIndependent_comp_range_subset {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {κ : Type*} {g : κ → ι}
    (hg : AffineIndependent ℝ (p ∘ g)) :
    ∃ t : Fin (d + 1) → ι, AffineIndependent ℝ (p ∘ t) ∧ Set.range g ⊆ Set.range t := by
  let v : ι → EuclideanSpace ℝ (Fin d) × ℝ := fun i => (p i, 1)
  have h1 : LinearIndepOn ℝ v (Set.range g) := by
    rw [linearIndepOn_range_iff (Injective.of_comp hg.injective)]
    have h2 := linearIndependent_prod_one_iff.2 hg
    exact h2
  obtain ⟨b, -, hgb, hvb, hb⟩ := exists_linearIndepOn_extension h1 (Set.subset_univ _)
  have hb' : AffineIndependent ℝ fun i : b => p i := by
    have h2 : LinearIndependent ℝ fun i : b => (p i, (1 : ℝ)) := hb
    exact linearIndependent_prod_one_iff.1 h2
  have hspan : affineSpan ℝ (Set.range fun i : b => p i) = ⊤ := by
    rw [eq_top_iff, ← hp, affineSpan_le]
    rintro _ ⟨k, rfl⟩
    rw [← affineSlice_liftedSpan (affineSpan ℝ (Set.range fun i : b => p i))]
    refine mem_affineSlice.2 (Submodule.span_le.2 ?_
      (hvb (Set.mem_image_of_mem v (Set.mem_univ k))))
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨p i, subset_affineSpan ℝ _ ⟨⟨i, hi⟩, rfl⟩, rfl⟩
  have : Finite b := (finiteDimensional_iff_finite ℝ hb').1 inferInstance
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = d + 1 := by
    rw [hb'.affineSpan_eq_top_iff_card_eq_finrank_add_one] at hspan
    simpa using hspan
  let e : Fin (d + 1) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have h2 := (affineIndependent_equiv e).2 hb'
  refine ⟨fun i => e i, h2, fun k hk => ?_⟩
  exact ⟨e.symm ⟨k, hgb hk⟩, by simp⟩

/-- **The points of a family span `ℝ^d` if and only if the order type is not `0`.** -/
theorem affineSpan_eq_top_iff_orderType {p : ι → EuclideanSpace ℝ (Fin d)} :
    affineSpan ℝ (Set.range p) = ⊤ ↔ ∃ t, orderType p t ≠ 0 := by
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := exists_affineIndependent_comp_range_subset h (κ := Empty)
      (g := Empty.elim) (affineIndependent_of_subsingleton ℝ _)
    exact ⟨t, orderType_ne_zero_iff.2 ht⟩
  · rintro ⟨t, ht⟩
    have h1 := (orderType_ne_zero_iff.1 ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by simp)
    rw [eq_top_iff, ← h1]
    exact affineSpan_mono ℝ (Set.range_comp_subset_range t p)

/-! ### Points of a simplex -/

/-- Every point of `ℝ^d` has barycentric coordinates with respect to `d + 1` affinely independent
points. -/
theorem exists_sum_smul_eq {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hp : AffineIndependent ℝ p) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c : Fin (d + 1) → ℝ, ∑ k, c k = 1 ∧ ∑ k, c k • p k = x := by
  let b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨p, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  exact ⟨fun k => b.coord k x, b.sum_coord_apply_eq_one x, b.linear_combination_coord_eq_self x⟩

/-- If a point with the barycentric coordinates `c` replaces the vertex `p i`, then the orientation
is multiplied by the sign of `c i`. -/
theorem orientation_update {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {c : Fin (d + 1) → ℝ}
    (hc : ∑ k, c k = 1) {x : EuclideanSpace ℝ (Fin d)} (hx : ∑ k, c k • p k = x)
    (i : Fin (d + 1)) : orientation (update p i x) = SignType.sign (c i) * orientation p := by
  rw [orientation, ← hx, orientationDet_update p hc, sign_mul, orientation]

private theorem signType_nonneg_iff :
    ∀ a b : SignType, b ≠ 0 → (0 ≤ a ↔ a * b = 0 ∨ a * b = b) := by
  decide

private theorem signType_pos_iff : ∀ a b : SignType, b ≠ 0 → (a = 1 ↔ a * b = b) := by
  decide

private theorem signType_cancel : ∀ a a' b : SignType, b ≠ 0 → a * b = a' * b → a = a' := by
  decide

/-- **The points of a simplex by orientations.** Let `p 0, …, p d` be affinely independent points of
`ℝ^d`. A point `x` lies in their convex hull if and only if the replacement of any `p i` by `x`
preserves the orientation or makes it `0`. -/
theorem mem_convexHull_range_iff {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hp : AffineIndependent ℝ p) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ convexHull ℝ (Set.range p) ↔
      ∀ i, orientation (update p i x) = 0 ∨ orientation (update p i x) = orientation p := by
  let b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨p, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have h1 : x ∈ convexHull ℝ (Set.range p) ↔ ∀ i, 0 ≤ b.coord i x := by
    have h2 := b.convexHull_eq_nonneg_coord
    exact Set.ext_iff.1 h2 x
  rw [h1]
  refine forall_congr' fun i => ?_
  have h2 : ∑ k, b.coord k x • p k = x := b.linear_combination_coord_eq_self x
  rw [orientation_update (b.sum_coord_apply_eq_one x) h2,
    ← signType_nonneg_iff _ _ (orientation_ne_zero_iff.2 hp), sign_nonneg_iff]

/-- **The interior of a simplex by orientations.** Let `p 0, …, p d` be affinely independent points
of `ℝ^d`. A point `x` lies in the interior of their convex hull if and only if the replacement of
any `p i` by `x` preserves the orientation. -/
theorem mem_interior_convexHull_range_iff {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hp : AffineIndependent ℝ p) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior (convexHull ℝ (Set.range p)) ↔
      ∀ i, orientation (update p i x) = orientation p := by
  let b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨p, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have h1 : x ∈ interior (convexHull ℝ (Set.range p)) ↔ ∀ i, 0 < b.coord i x := by
    have h2 := b.interior_convexHull
    exact Set.ext_iff.1 h2 x
  rw [h1]
  refine forall_congr' fun i => ?_
  have h2 : ∑ k, b.coord k x • p k = x := b.linear_combination_coord_eq_self x
  rw [orientation_update (b.sum_coord_apply_eq_one x) h2,
    ← signType_pos_iff _ _ (orientation_ne_zero_iff.2 hp), sign_eq_one_iff]

/-! ### Convex hulls of points of the family -/

private theorem mem_convexHull_image_of_orderType_eq {p q : ι → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q) (hp : affineSpan ℝ (Set.range p) = ⊤) {S : Set ι} {k : ι}
    (hk : p k ∈ convexHull ℝ (p '' S)) : q k ∈ convexHull ℝ (q '' S) := by
  classical
  obtain ⟨κ, _, z, w, hz, hzi, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hk
  choose g hgS hg using fun j => hz (Set.mem_range_self j)
  have hg' : p ∘ g = z := funext hg
  obtain ⟨t, ht, hgt⟩ := exists_affineIndependent_comp_range_subset hp (hg' ▸ hzi)
  choose f hf using fun j => hgt (Set.mem_range_self j)
  -- the barycentric coordinates of `p k`
  let c : Fin (d + 1) → ℝ := fun i => ∑ j with f j = i, w j
  have hc : ∑ i, c i = 1 := (sum_fiberwise univ f w).trans hw1
  have hcp : ∑ i, c i • (p ∘ t) i = p k := by
    rw [← hwz, ← sum_fiberwise univ f]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_smul]
    refine sum_congr rfl fun j hj => ?_
    rw [← hg j, ← hf j, (mem_filter.1 hj).2]
    rfl
  -- the barycentric coordinates of `q k` have the same signs
  have ht' : orderType p t ≠ 0 := orderType_ne_zero_iff.2 ht
  have htq : AffineIndependent ℝ (q ∘ t) := orderType_ne_zero_iff.1 (congrFun h t ▸ ht')
  obtain ⟨c', hc', hcq⟩ := exists_sum_smul_eq htq (q k)
  have hsign : ∀ i, SignType.sign (c i) = SignType.sign (c' i) := fun i => by
    have h1 := orientation_update hc hcp i
    have h2 := orientation_update hc' hcq i
    rw [← comp_update] at h1 h2
    refine signType_cancel _ _ _ ht' ?_
    calc _ = orderType p (update t i k) := h1.symm
      _ = orderType q (update t i k) := congrFun h _
      _ = SignType.sign (c' i) * orderType q t := h2
      _ = _ := by rw [h]
  have hc0 : ∀ i, 0 ≤ c' i := fun i => by
    rw [← sign_nonneg_iff, ← hsign, sign_nonneg_iff]
    exact sum_nonneg fun j _ => (hw j).le
  have hS : ∀ i, c' i ≠ 0 → t i ∈ S := fun i hi => by
    have h1 : c i ≠ 0 := by
      rwa [Ne, ← sign_eq_zero_iff, hsign, sign_eq_zero_iff]
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h1
    rw [← (mem_filter.1 hj).2, hf]
    exact hgS j
  rw [← hcq, ← sum_filter_of_ne (p := fun i => c' i ≠ 0) fun i _ hi => left_ne_zero_of_smul hi]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hc0 i) ?_ fun i hi =>
    subset_convexHull ℝ _ ⟨t i, hS i (mem_filter.1 hi).2, rfl⟩
  rw [sum_filter_ne_zero, hc']

/-- **The order type determines the points in a convex hull.** Let `p` and `q` be families of points
of `ℝ^d` with the same order type, and let the points `p i` span `ℝ^d`. Then `p k` lies in the
convex hull of the points `p i`, `i ∈ S`, if and only if `q k` lies in the convex hull of the points
`q i`, `i ∈ S`. -/
theorem mem_convexHull_image_iff_of_orderType_eq {p q : ι → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q) (hp : affineSpan ℝ (Set.range p) = ⊤) (S : Set ι) (k : ι) :
    p k ∈ convexHull ℝ (p '' S) ↔ q k ∈ convexHull ℝ (q '' S) := by
  refine ⟨mem_convexHull_image_of_orderType_eq h hp, mem_convexHull_image_of_orderType_eq h.symm ?_⟩
  rwa [affineSpan_eq_top_iff_orderType, ← h, ← affineSpan_eq_top_iff_orderType]

/-- **The order type determines convex independence** for families that span `ℝ^d`. -/
theorem convexIndependent_iff_of_orderType_eq {p q : ι → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q) (hp : affineSpan ℝ (Set.range p) = ⊤) :
    ConvexIndependent ℝ p ↔ ConvexIndependent ℝ q :=
  forall₂_congr fun S k => by rw [mem_convexHull_image_iff_of_orderType_eq h hp S k]

/-- Affinely independent points are convex independent. -/
theorem convexIndependent_of_affineIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ι → E} (hp : AffineIndependent ℝ p) : ConvexIndependent ℝ p := fun S k hk =>
  (hp.mem_affineSpan_iff k S).1 (convexHull_subset_affineSpan _ hk)

/-- **The order type determines convex independence** for families in general position. -/
theorem convexIndependent_iff_of_orderType_eq_of_inGeneralPosition [Finite ι]
    {p q : ι → EuclideanSpace ℝ (Fin d)} (h : orderType p = orderType q)
    (hp : EuclideanSpace.InGeneralPosition p) (hq : EuclideanSpace.InGeneralPosition q) :
    ConvexIndependent ℝ p ↔ ConvexIndependent ℝ q := by
  have := Fintype.ofFinite ι
  rcases le_total (d + 1) (Fintype.card ι) with hι | hι
  · obtain ⟨t⟩ : Nonempty (Fin (d + 1) ↪ ι) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hι)
    exact convexIndependent_iff_of_orderType_eq h (affineSpan_eq_top_iff_orderType.2
      ⟨t, (inGeneralPosition_iff_orderType hι).1 hp t t.injective⟩)
  · have key {r : ι → EuclideanSpace ℝ (Fin d)} (hr : EuclideanSpace.InGeneralPosition r) :
        ConvexIndependent ℝ r :=
      convexIndependent_of_affineIndependent
        (affineIndependent_comp_of_inGeneralPosition hr injective_id hι)
    exact iff_of_true (key hp) (key hq)

end TopComb.OrderTypes
