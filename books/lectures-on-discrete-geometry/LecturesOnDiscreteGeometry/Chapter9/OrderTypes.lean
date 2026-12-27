module

public import Mathlib.Analysis.Convex.Independent
public import TopComb.Convex.GenericConfigurations
public import TopComb.OrderTypes.Orientation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Hom.PowersetCard
import TopComb.OrderTypes.ConvexPosition
import TopComb.OrderTypes.DeterminantForms

/-!
# Chapter 9: Order types

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.3, pp. 215–217, and Exercise 9.3.1, p. 221.

The orientation of `d + 1` points of `ℝ^d` is the sign `orientation p` of the determinant with the
columns `p 1 - p 0, …, p d - p 0`. The order type `orderType p` of a family of points assigns to
each `(d + 1)`-tuple of indices the orientation of the points with these indices. The book uses
increasing tuples only, which is equivalent by `page_216_order_type`.
-/

public section

open Finset Function TopComb TopComb.OrderTypes
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **The orientation of `d + 1` points** (p. 216). It is the sign of the determinant with the
columns `p i - p 0`, and it is `0` if and only if the points are affinely dependent, that is, if
they lie on a hyperplane. -/
theorem page_216_orientation (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientation p = SignType.sign (Matrix.of fun i j : Fin d => p j.succ i - p 0 i).det ∧
      (orientation p = 0 ↔ ¬ AffineIndependent ℝ p) ∧
      (orientation p = 0 ↔ ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ, ∀ i, ⟪u, p i⟫ = c) := by
  refine ⟨rfl, orientation_eq_zero_iff, ?_⟩
  rw [orientation_eq_zero_iff, affineIndependent_iff_forall_hyperplane]
  push Not
  rfl

/-- **The orientation as a side of a hyperplane** (p. 216). Let `a 0, …, a (d - 1)` be affinely
independent points of a hyperplane `⟪u, x⟫ = c`. Two points `x` and `y` have the same orientation
with respect to these points if and only if they lie on the same side of the hyperplane, or both on
the hyperplane. -/
theorem page_216_sides {a : Fin d → EuclideanSpace ℝ (Fin d)} (ha : AffineIndependent ℝ a)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) {c : ℝ} (hc : ∀ i, ⟪u, a i⟫ = c)
    (x y : EuclideanSpace ℝ (Fin d)) :
    orientation (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x) =
        orientation (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a y) ↔
      SignType.sign (⟪u, x⟫ - c) = SignType.sign (⟪u, y⟫ - c) := by
  let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    (innerₛₗ ℝ u).toAffineMap - AffineMap.const ℝ _ c
  have hf : f.linear ≠ 0 := fun h => hu (inner_self_eq_zero.1
    (by simpa [f] using LinearMap.congr_fun h u : ⟪u, u⟫ = 0))
  have h := orientation_snoc_eq_iff_of_affineMap ha hf (fun i => by simp [f, hc i]) (x := x)
    (y := y)
  simpa [f] using h

/-- **Orientation in the plane** (pp. 215–216). The orientation of three points `p`, `q`, `r` is the
sign of the determinant of the vectors `q - p` and `r - p`. It is positive for a left turn and
negative for a right turn. -/
theorem page_216_plane (p q r : EuclideanSpace ℝ (Fin 2)) :
    orientation ![p, q, r] =
      SignType.sign ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) := by
  rw [orientation, orientationDet_plane, Incidences.signedArea]

/-- **The order type** (p. 216). Two sequences of `n` points of `ℝ^d` have the same order type if
and only if for all indices `i 0 < ⋯ < i d` the `d + 1` points with these indices have the same
orientation in both sequences. -/
theorem page_216_order_type {n : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d)) :
    orderType p = orderType q ↔
      ∀ i : Fin (d + 1) → Fin n, StrictMono i → orientation (p ∘ i) = orientation (q ∘ i) :=
  orderType_eq_iff_strictMono

/-- **The number of order types** (p. 217). At most `2^C(m, d + 1)` order types occur for sequences
of `m` points of `ℝ^d` in general position. -/
theorem page_217_number_of_order_types (d m : ℕ) :
    {τ : (Fin (d + 1) ↪o Fin m) → SignType | ∃ p : Fin m → EuclideanSpace ℝ (Fin d),
      EuclideanSpace.InGeneralPosition p ∧ τ = fun i => orientation fun j => p (i j)}.ncard ≤
        2 ^ m.choose (d + 1) := by
  classical
  have hcard : Fintype.card (Fin (d + 1) ↪o Fin m) = m.choose (d + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Set.powersetCard.ofFinEmbEquiv,
      Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc _ ≤ ((Fintype.piFinset fun _ : Fin (d + 1) ↪o Fin m => ({1, -1} : Finset SignType)) :
          Set ((Fin (d + 1) ↪o Fin m) → SignType)).ncard := by
        refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
        rintro _ ⟨p, hp, rfl⟩
        rw [mem_coe, Fintype.mem_piFinset]
        intro i
        have h1 : orientation (fun j => p (i j)) ≠ 0 := orientation_ne_zero_iff.2
          (affineIndependent_comp_of_inGeneralPosition hp i.injective (by simp))
        have h2 : ∀ s : SignType, s ≠ 0 → s ∈ ({1, -1} : Finset SignType) := by decide
        exact h2 _ h1
    _ = _ := by
        rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, hcard]
        rfl

/-- **Exercise 9.3.1 (a)** (p. 221). At least `d + 1` points of `ℝ^d` are in general position, that
is, any at most `d + 1` of them are affinely independent, if and only if no value of their order
type for different indices is `0`. -/
theorem exercise_9_3_1_a {n : ℕ} (hn : d + 1 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.InGeneralPosition p ↔
      ∀ i : Fin (d + 1) → Fin n, StrictMono i → orientation (p ∘ i) ≠ 0 := by
  classical
  rw [inGeneralPosition_iff_orderType (by simpa using hn)]
  refine ⟨fun h i hi => h i hi.injective, fun h t ht => ?_⟩
  have hcard : #(univ.image t) = d + 1 := by
    rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin]
  have h1 := orientation_ne_zero_iff.1 (h _ ((univ.image t).orderEmbOfFin hcard).strictMono)
  have h2 := h1.range
  have h3 : Set.range (p ∘ (univ.image t).orderEmbOfFin hcard) = Set.range (p ∘ t) := by
    rw [Set.range_comp, Set.range_comp, range_orderEmbOfFin, coe_image, coe_univ, Set.image_univ]
  rw [h3] at h2
  refine orderType_ne_zero_iff.2 ?_
  have hpt : Injective (p ∘ t) := fun i j hij => ht (by
    have hr : ∀ i, ∃ a, (univ.image t).orderEmbOfFin hcard a = t i := fun i => by
      have h4 : t i ∈ Set.range ((univ.image t).orderEmbOfFin hcard) := by
        rw [range_orderEmbOfFin]
        simp
      exact h4
    obtain ⟨a, ha⟩ := hr i
    obtain ⟨b, hb⟩ := hr j
    have h5 : a = b := h1.injective (by simpa [ha, hb] using hij)
    rw [← ha, ← hb, h5])
  exact h2.comp_embedding ⟨Set.rangeFactorization (p ∘ t), fun i j hij =>
    hpt (congrArg Subtype.val hij)⟩

/-- **Exercise 9.3.1 (b)** (p. 221). Let two sequences of points of `ℝ^d` have the same order type,
and let one of them contain `d + 1` affinely independent points. Then `p k` lies in the convex hull
of the points `p i`, `i ∈ S`, if and only if `q k` lies in the convex hull of the points `q i`,
`i ∈ S`. In the book `S` consists of the first `d + 1` indices, and `k` is the next one. -/
theorem exercise_9_3_1_b {n : ℕ} {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q) (hp : ∃ i : Fin (d + 1) → Fin n, AffineIndependent ℝ (p ∘ i))
    (S : Set (Fin n)) (k : Fin n) :
    p k ∈ convexHull ℝ (p '' S) ↔ q k ∈ convexHull ℝ (q '' S) :=
  mem_convexHull_image_iff_of_orderType_eq h (affineSpan_eq_top_iff_orderType.2
    (hp.imp fun _ => orderType_ne_zero_iff.2)) S k

/-- **Exercise 9.3.1 (b), decision** (p. 221). Let `p 0, …, p d` be affinely independent points of
`ℝ^d`. A point `x` lies in their convex hull if and only if the orientation is preserved or becomes
`0` when `x` replaces any one of the points `p i`. It lies in the interior if and only if all these
orientations are preserved. -/
theorem exercise_9_3_1_b_simplex {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hp : AffineIndependent ℝ p) (x : EuclideanSpace ℝ (Fin d)) :
    (x ∈ convexHull ℝ (Set.range p) ↔
      ∀ i, orientation (update p i x) = 0 ∨ orientation (update p i x) = orientation p) ∧
    (x ∈ interior (convexHull ℝ (Set.range p)) ↔
      ∀ i, orientation (update p i x) = orientation p) :=
  ⟨mem_convexHull_range_iff hp, mem_interior_convexHull_range_iff hp⟩

/-- **Exercise 9.3.1 (c)** (p. 221). Let two sequences of points of `ℝ^d` have the same order type,
and let one of them contain `d + 1` affinely independent points. If one of the sequences is convex
independent, then so is the other. -/
theorem exercise_9_3_1_c {n : ℕ} {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : orderType p = orderType q)
    (hp : ∃ i : Fin (d + 1) → Fin n, AffineIndependent ℝ (p ∘ i)) :
    ConvexIndependent ℝ p ↔ ConvexIndependent ℝ q :=
  convexIndependent_iff_of_orderType_eq h (affineSpan_eq_top_iff_orderType.2
    (hp.imp fun _ => orderType_ne_zero_iff.2))

end LecturesOnDiscreteGeometry
