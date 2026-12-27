module

public import Mathlib.Analysis.Convex.Combination
public import TopComb.OrderTypes.Orientation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Caratheodory
import TopComb.ColorfulIntersections.Transversal

/-!
# Separated sets and same-type transversals

A transversal of a family of sets `Y i` is a choice of points `y i ∈ Y i`. The family has same-type
transversals if all its transversals have the same order type.

For `d + 1` sets in `ℝ^d` this holds if any subfamily can be separated from the remaining sets by a
hyperplane. For nonempty compact convex sets such a separation is possible if and only if no
hyperplane meets all the sets, that is, if the points of every transversal are affinely independent.

## Main definitions

* `TopComb.OrderTypes.HasSameTypeTransversals Y`: **same-type transversals**.

## Main results

* `TopComb.OrderTypes.forall_transversal_affineIndependent_iff`: no hyperplane meets all of `d + 1`
  sets in `ℝ^d` if and only if the points of every transversal are affinely independent.
* `TopComb.OrderTypes.affineIndependent_of_forall_separated`: **if every subfamily can be separated
  from the remaining sets, then the points of every transversal are affinely independent**.
* `TopComb.OrderTypes.exists_separated_of_forall_affineIndependent`: **the converse for nonempty
  compact convex sets**.
* `TopComb.OrderTypes.orientation_eq_of_forall_affineIndependent`: for convex sets all transversals
  have the same orientation, if the points of every transversal are affinely independent.
* `TopComb.OrderTypes.hasSameTypeTransversals_of_forall_separated`: **a separated family of `d + 1`
  sets has same-type transversals**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 9.3.2.
-/

@[expose] public section

open Finset Function
open scoped RealInnerProductSpace

namespace TopComb.OrderTypes

variable {ι : Type*} {d : ℕ}

/-! ### Same-type transversals -/

/-- **Same-type transversals**: all transversals `y i ∈ Y i` of the family of sets `Y i` have the
same order type. -/
def HasSameTypeTransversals (Y : ι → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃y y' : ι → EuclideanSpace ℝ (Fin d)⦄, (∀ i, y i ∈ Y i) → (∀ i, y' i ∈ Y i) →
    orderType y = orderType y'

theorem HasSameTypeTransversals.mono {Y Z : ι → Set (EuclideanSpace ℝ (Fin d))}
    (h : HasSameTypeTransversals Y) (hZ : ∀ i, Z i ⊆ Y i) : HasSameTypeTransversals Z :=
  fun _ _ hy hy' => h (fun i => hZ i (hy i)) fun i => hZ i (hy' i)

/-- One-point sets have same-type transversals. -/
theorem hasSameTypeTransversals_singleton (y : ι → EuclideanSpace ℝ (Fin d)) :
    HasSameTypeTransversals fun i => {y i} := fun z z' hz hz' => by
  rw [show z = z' from funext fun i => (hz i).trans (hz' i).symm]

/-- The transversals of a subfamily of a family of nonempty sets. -/
theorem HasSameTypeTransversals.comp {Y : ι → Set (EuclideanSpace ℝ (Fin d))}
    (h : HasSameTypeTransversals Y) (hne : ∀ i, (Y i).Nonempty) {κ : Type*} {g : κ → ι}
    (hg : Injective g) : HasSameTypeTransversals (Y ∘ g) := by
  classical
  choose c hc using hne
  intro y y' hy hy'
  have key : ∀ z : κ → EuclideanSpace ℝ (Fin d), (∀ k, z k ∈ Y (g k)) →
      ∀ i, extend g z c i ∈ Y i := fun z hz i => by
    by_cases hi : ∃ k, g k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [hg.extend_apply]
      exact hz k
    · rw [extend_apply' _ _ _ hi]
      exact hc i
  have h1 := orderType_comp_congr (h (key y hy) (key y' hy')) g
  rwa [extend_comp hg, extend_comp hg] at h1

/-- The hyperplanes that meet all sets of a family correspond to the transversals that lie on a
hyperplane: no hyperplane meets all of `d + 1` sets in `ℝ^d` if and only if the points of every
transversal are affinely independent. -/
theorem forall_transversal_affineIndependent_iff
    {C : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))} :
    (∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ C i) → AffineIndependent ℝ p) ↔
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ c : ℝ, ¬ ∀ i, ∃ x ∈ C i, ⟪u, x⟫ = c := by
  constructor
  · intro h u hu c hc
    choose p hp hpc using hc
    exact affineIndependent_iff_forall_hyperplane.1 (h p hp) u hu c hpc
  · intro h p hp
    exact affineIndependent_iff_forall_hyperplane.2 fun u hu c hc =>
      h u hu c fun i => ⟨p i, hp i, hc i⟩

/-! ### Separation -/

/-- **Separation and affine independence.** If for every set `I` of indices with `I ≠ ∅` and
`Iᶜ ≠ ∅` the sets `C i`, `i ∈ I`, can be strictly separated from the sets `C i`, `i ∉ I`, then the
points of every transversal are affinely independent. The proof uses Radon's lemma. -/
theorem affineIndependent_of_forall_separated {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : ι → Set E}
    (h : ∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty → ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ i ∈ I, ∀ x ∈ C i, f x < c) ∧ ∀ i ∉ I, ∀ x ∈ C i, c < f x)
    {p : ι → E} (hp : ∀ i, p i ∈ C i) : AffineIndependent ℝ p := by
  by_contra hdep
  obtain ⟨I, x, hx, hx'⟩ := Convex.radon_partition hdep
  have h1 : I.Nonempty := (convexHull_nonempty_iff.1 ⟨x, hx⟩).of_image
  have h2 : Iᶜ.Nonempty := (convexHull_nonempty_iff.1 ⟨x, hx'⟩).of_image
  obtain ⟨f, c, hf, hf'⟩ := h I h1 h2
  have h3 : f x < c := convexHull_min (t := {y | f y < c})
    (Set.image_subset_iff.2 fun i hi => hf i hi _ (hp i))
    (convex_halfSpace_lt f.isLinear c) hx
  have h4 : c < f x := convexHull_min (t := {y | c < f y})
    (Set.image_subset_iff.2 fun i hi => hf' i hi _ (hp i))
    (convex_halfSpace_gt f.isLinear c) hx'
  exact lt_asymm h3 h4

/-- **Separation of compact convex sets without a common hyperplane.** If the points of every
transversal of a finite family of nonempty compact convex sets are affinely independent, then every
subfamily can be strictly separated from the remaining sets. -/
theorem exists_separated_of_forall_affineIndependent [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : ι → Set E} (hconv : ∀ i, Convex ℝ (C i))
    (hcomp : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ p : ι → E, (∀ i, p i ∈ C i) → AffineIndependent ℝ p) (I : Set ι) :
    ∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ i ∈ I, ∀ x ∈ C i, f x < c) ∧ ∀ i ∉ I, ∀ x ∈ C i, c < f x := by
  classical
  have := Fintype.ofFinite ι
  let K : Set ι → Set E := fun J => convexHull ℝ (⋃ i ∈ J, C i)
  have hK : ∀ J, IsCompact (K J) := fun J =>
    IsCompact.convexHull (𝕜 := ℝ) (J.toFinite.isCompact_biUnion fun i _ => hcomp i)
  have hdisj : Disjoint (K I) (K Iᶜ) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have key : ∀ J : Set ι, x ∈ K J → ∃ p : ι → E, (∀ i, p i ∈ C i) ∧
        x ∈ convexHull ℝ (p '' J) := fun J hJ => by
      have h1 := ColorfulIntersections.exists_mem_convexHull_image_of_mem_convexHull_iUnion
        hconv hne (s := J.toFinset) (y := x) (by simpa [K] using hJ)
      simpa using h1
    obtain ⟨p, hp, hxp⟩ := key I hx
    obtain ⟨q, hq, hxq⟩ := key Iᶜ hx'
    have h1 := h (I.piecewise p q) fun i => by
      by_cases hi : i ∈ I <;> simp [hi, hp, hq]
    have h2 := h1.affineSpan_disjoint_of_disjoint (disjoint_compl_right (a := I))
    have h3 : I.piecewise p q '' I = p '' I :=
      Set.image_congr fun i hi => I.piecewise_eq_of_mem p q hi
    have h4 : I.piecewise p q '' Iᶜ = q '' Iᶜ :=
      Set.image_congr fun i hi => I.piecewise_eq_of_notMem p q hi
    rw [h3, h4] at h2
    exact Set.disjoint_left.1 h2 (convexHull_subset_affineSpan _ hxp)
      (convexHull_subset_affineSpan _ hxq)
  obtain ⟨f, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (hK I) (convex_convexHull ℝ _) (hK Iᶜ).isClosed hdisj
  have hsub : ∀ J : Set ι, ∀ i ∈ J, C i ⊆ K J := fun J i hi =>
    (Set.subset_biUnion_of_mem (u := C) hi).trans (subset_convexHull ℝ _)
  exact ⟨f, u, fun i hi x hx => h1 x (hsub I i hi hx),
    fun i hi x hx => huv.trans (h2 x (hsub Iᶜ i hi hx))⟩

/-! ### Orientations of transversals -/

/-- **Transversals of convex sets without a common hyperplane** have the same orientation. The
determinant is continuous on the product of the sets, which is connected, and it does not vanish. -/
theorem orientation_eq_of_forall_affineIndependent
    {C : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ i, Convex ℝ (C i))
    (h : ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ C i) → AffineIndependent ℝ p)
    {p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hp : ∀ i, p i ∈ C i) (hq : ∀ i, q i ∈ C i) :
    orientation p = orientation q := by
  have hcon : IsPreconnected (Set.univ.pi C) := (convex_pi fun i _ => hconv i).isPreconnected
  have key : ∀ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ C i) →
      (∀ i, q i ∈ C i) → orientationDet p < 0 → ¬ 0 < orientationDet q := by
    intro p q hp hq hp0 hq0
    obtain ⟨r, hr, hr0⟩ := hcon.intermediate_value (a := p) (b := q) (fun i _ => hp i)
      (fun i _ => hq i) continuous_orientationDet.continuousOn ⟨hp0.le, hq0.le⟩
    exact orientationDet_ne_zero_iff.2 (h r fun i => hr i (Set.mem_univ i)) hr0
  rcases (orientationDet_ne_zero_iff.2 (h p hp)).lt_or_gt with hp0 | hp0 <;>
    rcases (orientationDet_ne_zero_iff.2 (h q hq)).lt_or_gt with hq0 | hq0
  · rw [orientation, orientation, sign_neg hp0, sign_neg hq0]
  · exact absurd hq0 (key p q hp hq hp0)
  · exact absurd hp0 (key q p hq hp hq0)
  · rw [orientation, orientation, sign_pos hp0, sign_pos hq0]

/-- A family of `d + 1` sets in `ℝ^d` has same-type transversals if all transversals have the same
orientation. -/
theorem hasSameTypeTransversals_iff_orientation
    {Y : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))} : HasSameTypeTransversals Y ↔
      ∀ y y' : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ Y i) → (∀ i, y' i ∈ Y i) →
        orientation y = orientation y' := by
  refine ⟨fun h y y' hy hy' => congrFun (h hy hy') id, fun h y y' hy hy' => funext fun t => ?_⟩
  by_cases ht : Injective t
  · refine orderType_apply_congr_of_range_eq ht (t := id) ?_ (h y y' hy hy')
    rw [Set.range_id, (Finite.surjective_of_injective ht).range_eq]
  · rw [orderType_eq_zero y ht, orderType_eq_zero y' ht]

/-- If no hyperplane meets the convex hulls of all of `d + 1` sets in `ℝ^d`, then the sets have
same-type transversals. -/
theorem hasSameTypeTransversals_of_forall_affineIndependent
    {Y : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ convexHull ℝ (Y i)) →
      AffineIndependent ℝ p) : HasSameTypeTransversals Y :=
  hasSameTypeTransversals_iff_orientation.2 fun _ _ hy hy' =>
    orientation_eq_of_forall_affineIndependent (fun i => convex_convexHull ℝ (Y i)) h
      (fun i => subset_convexHull ℝ _ (hy i)) fun i => subset_convexHull ℝ _ (hy' i)

/-- **A separated family of `d + 1` sets in `ℝ^d` has same-type transversals.** For every set `I` of
indices with `I ≠ ∅` and `Iᶜ ≠ ∅` a hyperplane separates the sets `Y i`, `i ∈ I`, strictly from the
sets `Y i`, `i ∉ I`. -/
theorem hasSameTypeTransversals_of_forall_separated
    {Y : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ I : Set (Fin (d + 1)), I.Nonempty → Iᶜ.Nonempty →
      ∃ (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ),
        (∀ i ∈ I, ∀ x ∈ Y i, f x < c) ∧ ∀ i ∉ I, ∀ x ∈ Y i, c < f x) :
    HasSameTypeTransversals Y := by
  refine hasSameTypeTransversals_of_forall_affineIndependent fun p hp =>
    affineIndependent_of_forall_separated (fun I hI hI' => ?_) hp
  obtain ⟨f, c, h1, h2⟩ := h I hI hI'
  exact ⟨f, c,
    fun i hi => convexHull_min (t := {y | f y < c}) (h1 i hi) (convex_halfSpace_lt f.isLinear c),
    fun i hi => convexHull_min (t := {y | c < f y}) (h2 i hi) (convex_halfSpace_gt f.isLinear c)⟩

end TopComb.OrderTypes
