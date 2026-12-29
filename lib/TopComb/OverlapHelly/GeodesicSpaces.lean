module

public import TopComb.Dimension.CompactDimension
public import TopComb.LengthSpaces.UniquelyGeodesic
public import TopComb.OverlapHelly.GoodCovers
import TopComb.Prescribable.Complex

/-!
# Helly's theorem in geodesic spaces

Let `X` be a uniquely geodesic space of compact topological dimension `dim_c X ≤ n`. If every
`n + 1` or fewer members of a finite family of convex sets have a common point, all members have a
common point. The sets need not be open or closed. This is the theorem of S. Ivanov, *On Helly's
theorem in geodesic spaces*, arXiv:1401.6654.

* `exists_forall_mem_image_facet`: for a continuous map of the `(n + 1)`-simplex to a Hausdorff
  space with `dim_c X ≤ n`, the images of the facets have a common point.
* `nonempty_iInter_of_contractibleSpace`, `nonempty_iInter_of_contractible_or_empty`: the
  topological version, for sets with contractible intersections in a contractible Hausdorff space.
* `nonempty_iInter_of_isGeodConvex`: the theorem for uniquely geodesic spaces.
* `nonempty_iInter_of_isGeodConvex_of_properSpace`, `nonempty_iInter_of_isGeodConvex_of_catZero`:
  the theorem for proper spaces with unique segments and for CAT(0) spaces.

The compact topological dimension `dim_c X` is the supremum of the covering dimensions of the
compact subsets (`compactCoveringDim`). The topological version is the case of equal families in the
colorful Helly theorem `exists_forall_mem_family_of_contractibleSpace`.
-/

@[expose] public section

open Set Topology Finset TauCeti TopComb.GromovHyperbolic TopComb.LengthSpaces

namespace TopComb.OverlapHelly

variable {X : Type*} {n : ℕ}

/-- **Images of the facets of a simplex** (Lemma 2.1 of arXiv:1401.6654, also for `n = 0`). Let `X`
be a Hausdorff space with `dim_c X ≤ n`. For every continuous map from the `(n + 1)`-simplex to `X`
the images of the `n + 2` facets have a common point. -/
theorem exists_forall_mem_image_facet [TopologicalSpace X] [T2Space X]
    (hX : compactCoveringDim X ≤ n) {f : Simplex (n + 1) → X} (hf : Continuous f) :
    (⋂ i, f '' {x | x.1 i = 0}).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := face_nonempty (N := n + 1) (singleton_nonempty 0)
  let g := Function.extend Subtype.val f fun _ => f ⟨p, hp.1⟩
  have hg : ∀ x : Simplex (n + 1), g x = f x := Subtype.val_injective.extend_apply f _
  have hgc : ContinuousOn g (Simplex (n + 1)) :=
    continuousOn_iff_continuous_domRestrict.2 (hf.congr fun x => (hg x).symm)
  obtain ⟨y, hy⟩ := exists_forall_mem_image_face (k := 2)
    (compactCoveringDim_le_iff.1 hX) (by simp) hgc
  refine ⟨y, mem_iInter.2 fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy {i}ᶜ (by simp [card_compl])
  refine ⟨⟨x, hx.1⟩, ?_, (hg ⟨x, hx.1⟩).symm⟩
  by_contra h
  simpa using hx.2 (mem_supp.2 h)

/-- **The topological Helly theorem for sets with contractible intersections.** Let `X` be a
contractible Hausdorff space with `dim_c X ≤ n`, and let `A i` be finitely many subsets such that
the intersection of any `n + 1` or fewer of them is contractible, in particular nonempty. Then all
the sets have a common point. -/
theorem nonempty_iInter_of_contractibleSpace [TopologicalSpace X] [T2Space X] [ContractibleSpace X]
    (hX : compactCoveringDim X ≤ n) {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ s : Finset ι, s.Nonempty → s.card ≤ n + 1 → ContractibleSpace ↥(⋂ i ∈ s, A i)) :
    (⋂ i, A i).Nonempty := by
  classical
  obtain ⟨-, y, hy⟩ := exists_forall_mem_family_of_contractibleSpace
    (compactCoveringDim_le_iff.1 hX)
    (κ := fun _ : Fin (n + 1) => ι) (S := fun _ => A) fun a s hs => by
      have h := hA (s.image a) (hs.image a)
        (card_image_le.trans ((card_le_univ s).trans_eq (Fintype.card_fin _)))
      rwa [set_biInter_finset_image] at h
  exact ⟨y, mem_iInter.2 hy⟩

/-- **The topological Helly theorem of S. Ivanov** (Proposition 2.2 of arXiv:1401.6654). Let `X` be
a contractible Hausdorff space with `dim_c X ≤ n`. Let `A i` be at least `n + 2` sets, finitely
many, such that every intersection of some of them is contractible or empty and every `n + 1` of
them have a common point. Then all the sets have a common point. -/
theorem nonempty_iInter_of_contractible_or_empty [TopologicalSpace X] [T2Space X]
    [ContractibleSpace X] (hX : compactCoveringDim X ≤ n) {ι : Type*} [Fintype ι]
    (hι : n + 2 ≤ Fintype.card ι) {A : ι → Set X}
    (hA : ∀ s : Finset ι, s.Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, A i) ∨ ⋂ i ∈ s, A i = ∅)
    (hne : ∀ s : Finset ι, s.card = n + 1 → (⋂ i ∈ s, A i).Nonempty) : (⋂ i, A i).Nonempty := by
  refine nonempty_iInter_of_contractibleSpace hX fun s hs hcard => (hA s hs).resolve_right ?_
  obtain ⟨t, hst, ht⟩ := exists_superset_card_eq hcard (by omega)
  exact ((hne t ht).mono (biInter_mono hst fun _ _ => subset_rfl)).ne_empty

section Metric

variable [MetricSpace X]

/-- **Helly's theorem in uniquely geodesic spaces** (S. Ivanov, Theorem 1.1 of arXiv:1401.6654). Let
`X` be a uniquely geodesic space with `dim_c X ≤ n`. Let `A i` be finitely many convex sets, not
necessarily open or closed, such that every `n + 1` or fewer of them have a common point. Then all
the sets have a common point. -/
theorem nonempty_iInter_of_isGeodConvex (hG : IsUniquelyGeodesic X)
    (hX : compactCoveringDim X ≤ n) {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsGeodConvex (A i))
    (hne : ∀ s : Finset ι, s.card ≤ n + 1 → (⋂ i ∈ s, A i).Nonempty) : (⋂ i, A i).Nonempty := by
  have : Nonempty X := (hne ∅ (by simp)).to_type
  have : ContractibleSpace X := (Homeomorph.Set.univ X).contractibleSpace_iff.1
    (hG.contractibleSpace isGeodConvex_univ univ_nonempty)
  exact nonempty_iInter_of_contractibleSpace hX fun s _ hs => hG.contractibleSpace
    (isGeodConvex_iInter fun i => isGeodConvex_iInter fun _ => hA i) (hne s hs)

/-- **Helly's theorem in proper spaces with unique segments** (Theorem 1.1 of arXiv:1401.6654 with
the remark on proper spaces). The continuous dependence of the segments on the end points is
automatic. -/
theorem nonempty_iInter_of_isGeodConvex_of_properSpace [ProperSpace X]
    (hG : ∀ x y : X, ∃! S : Set X, IsSegment S x y)
    (hX : compactCoveringDim X ≤ n) {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsGeodConvex (A i))
    (hne : ∀ s : Finset ι, s.card ≤ n + 1 → (⋂ i ∈ s, A i).Nonempty) : (⋂ i, A i).Nonempty :=
  nonempty_iInter_of_isGeodConvex (isUniquelyGeodesic_of_properSpace hG) hX hA hne

/-- **Helly's theorem in CAT(0) spaces** (S. Ivanov, arXiv:1401.6654), for convex sets that need not
be open or closed. The space need not be complete or locally compact. -/
theorem nonempty_iInter_of_isGeodConvex_of_catZero [IsCATZeroSpace X]
    (hX : compactCoveringDim X ≤ n) {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsGeodConvex (A i))
    (hne : ∀ s : Finset ι, s.card ≤ n + 1 → (⋂ i ∈ s, A i).Nonempty) : (⋂ i, A i).Nonempty :=
  nonempty_iInter_of_isGeodConvex isUniquelyGeodesic_of_isCATZeroSpace hX hA hne

end Metric

end TopComb.OverlapHelly
