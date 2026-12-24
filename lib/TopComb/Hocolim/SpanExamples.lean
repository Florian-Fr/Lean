module

public import TopComb.Hocolim.SpanDiagrams
public import TopComb.Spaces.GeometricJoin

/-!
# Unions and joins as homotopy colimits

This file continues `TopComb.Hocolim.SpanDiagrams`.

* The fiber projection of the homotopy colimit of `X ← A → Y` collapses every segment of the
  cylinder to a point (`TopComb.ArrowPicture.fiberProjection_spanHomeomorph_symm_mkCyl`).
* For subspaces `X`, `Y` of a space `Z = X ∪ Y` whose topology is coherent with `X` and `Y`, the
  colimit of the diagram of the inclusions of `X ∩ Y` is `Z`
  (`TopComb.ArrowPicture.unionColimHomeomorph`).
* For nonempty spaces `X`, `Y` the homotopy colimit of the diagram `X ← X × Y → Y` of the
  projections is the join `X ∗ Y` (`TopComb.ArrowPicture.joinHomeomorph`), and its colimit is a
  point (`TopComb.ArrowPicture.uniqueJoinColim`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Examples 15.2, 15.9, 15.11.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Topology TauCeti TopComb.TrispDiagram TopComb.ArrowPicture.Diagram

open scoped unitInterval

namespace TopComb.ArrowPicture

/-! ### The fiber projection -/

section Fiber

variable {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(A, X)) (g : C(A, Y))

theorem fiberProjection_spanHomeomorph_symm_inl (x : X) :
    fiberProjection (spanDiagram f g).toTrisp ((spanHomeomorph f g).symm (.inl f g x)) =
      spanColimLeft f g x :=
  fiberProjection_graphVertex (spanDiagram f g) .left x

theorem fiberProjection_spanHomeomorph_symm_inr (y : Y) :
    fiberProjection (spanDiagram f g).toTrisp ((spanHomeomorph f g).symm (.inr f g y)) =
      spanColimRight f g y :=
  fiberProjection_graphVertex (spanDiagram f g) .right y

/-- **The fiber projection of the double mapping cylinder** collapses every segment of the cylinder
to a point. -/
theorem fiberProjection_spanHomeomorph_symm_mkCyl (p : I × A) :
    fiberProjection (spanDiagram f g).toTrisp ((spanHomeomorph f g).symm (.mkCyl f g p)) =
      spanColimLeft f g (f p.2) := by
  obtain ⟨t, x⟩ := p
  have h := ConcreteCategory.congr_hom (map_colimι_vertexOf (spanDiagram f g)
    (a := .apex) (b := .left) .toLeft) x
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := exists_half t
  · refine (congrArg (fiberProjection _) (toSpanHocolim_leftHalf f g (s, x))).trans ?_
    exact (fiberProjection_graphCylinder (spanDiagram f g) (a := .apex) (b := .left) .toLeft
      (s, x)).trans h.symm
  · refine (congrArg (fiberProjection _) (toSpanHocolim_rightHalf f g (s, x))).trans ?_
    exact (fiberProjection_graphCylinder (spanDiagram f g) (a := .apex) (b := .right) .toRight
      (s, x)).trans h.symm

end Fiber

/-! ### The union of two subspaces -/

section Union

variable {Z : Type u} [TopologicalSpace Z] (X Y : Set Z)

/-- The inclusion of `X ∩ Y` in `X`. -/
def interLeft : C(↥(X ∩ Y), X) := ⟨Set.inclusion Set.inter_subset_left, by fun_prop⟩

/-- The inclusion of `X ∩ Y` in `Y`. -/
def interRight : C(↥(X ∩ Y), Y) := ⟨Set.inclusion Set.inter_subset_right, by fun_prop⟩

/-- **The diagram of two subspaces** `X`, `Y`: the inclusions of `X ∩ Y` in `X` and in `Y`. -/
abbrev unionDiagram : spanPicture.{u}.Diagram TopCat.{u} :=
  spanDiagram (interLeft X Y) (interRight X Y)

/-- The map from the colimit to the space. -/
def fromUnionColim : colim (unionDiagram X Y).toTrisp ⟶ TopCat.of Z :=
  spanColimDesc ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩
    fun _ => rfl

variable {X Y}

theorem fromUnionColim_injective : Function.Injective (fromUnionColim X Y) := by
  have key : ∀ (x : X) (y : Y), (x : Z) = y →
      spanColimLeft (interLeft X Y) (interRight X Y) x =
        spanColimRight (interLeft X Y) (interRight X Y) y := fun x y h =>
    (spanColim_condition (f := interLeft X Y) (g := interRight X Y)
      ⟨x, x.2, h ▸ y.2⟩).trans (congrArg _ (Subtype.ext h))
  intro z w h
  induction z using spanColim_ind with
  | hl x =>
    induction w using spanColim_ind with
    | hl x' => exact congrArg _ (Subtype.ext h)
    | hr y => exact key x y h
  | hr y =>
    induction w using spanColim_ind with
    | hl x' => exact (key x' y h.symm).symm
    | hr y' => exact congrArg _ (Subtype.ext h)

theorem fromUnionColim_surjective (hZ : X ∪ Y = Set.univ) :
    Function.Surjective (fromUnionColim X Y) := fun z => by
  obtain hz | hz := hZ.symm ▸ Set.mem_univ z
  · exact ⟨spanColimLeft _ _ ⟨z, hz⟩, rfl⟩
  · exact ⟨spanColimRight _ _ ⟨z, hz⟩, rfl⟩

theorem isOpenMap_fromUnionColim (h : IsCoherentWith ({X, Y} : Set (Set Z))) :
    IsOpenMap (fromUnionColim X Y) := by
  intro U hU
  refine h.isOpen_of_forall_induced _ fun S hS => ?_
  obtain rfl | rfl := hS
  · have := hU.preimage (spanColimLeft (interLeft S Y) (interRight S Y)).hom.continuous
    convert this using 1
    ext x
    exact ⟨fun ⟨w, hw, hx⟩ => (congrArg (· ∈ U)
      (fromUnionColim_injective (a₂ := spanColimLeft _ _ x) hx)).mp hw,
      fun hx => ⟨_, hx, rfl⟩⟩
  · have := hU.preimage (spanColimRight (interLeft X S) (interRight X S)).hom.continuous
    convert this using 1
    ext x
    exact ⟨fun ⟨w, hw, hx⟩ => (congrArg (· ∈ U)
      (fromUnionColim_injective (a₂ := spanColimRight _ _ x) hx)).mp hw,
      fun hx => ⟨_, hx, rfl⟩⟩

/-- **The colimit of the diagram of two subspaces** `X`, `Y` with `Z = X ∪ Y` is `Z`, if the
topology of `Z` is coherent with `X` and `Y`. -/
def unionColimHomeomorph (hZ : X ∪ Y = Set.univ) (h : IsCoherentWith ({X, Y} : Set (Set Z))) :
    colim (unionDiagram X Y).toTrisp ≃ₜ Z :=
  (Equiv.ofBijective _ ⟨fromUnionColim_injective, fromUnionColim_surjective hZ⟩
    ).toHomeomorphOfContinuousOpen (fromUnionColim X Y).hom.continuous (isOpenMap_fromUnionColim h)

/-- The topology of the union of two closed subspaces is coherent with them. -/
theorem isCoherentWith_pair_of_isClosed (hZ : X ∪ Y = Set.univ) (hX : IsClosed X)
    (hY : IsClosed Y) : IsCoherentWith ({X, Y} : Set (Set Z)) := by
  refine .of_isClosed fun s hs => ?_
  have h₁ := hX.isClosedEmbedding_subtypeVal.isClosedMap _ (hs X (.inl rfl))
  have h₂ := hY.isClosedEmbedding_subtypeVal.isClosedMap _ (hs Y (.inr rfl))
  rw [Subtype.image_preimage_coe] at h₁ h₂
  have := h₁.union h₂
  rwa [← Set.union_inter_distrib_right, hZ, Set.univ_inter] at this

/-- The topology of the union of two open subspaces is coherent with them. -/
theorem isCoherentWith_pair_of_isOpen (hZ : X ∪ Y = Set.univ) (hX : IsOpen X) (hY : IsOpen Y) :
    IsCoherentWith ({X, Y} : Set (Set Z)) := by
  refine ⟨fun s hs => ?_⟩
  have h₁ := hX.isOpenEmbedding_subtypeVal.isOpenMap _ (hs X (.inl rfl))
  have h₂ := hY.isOpenEmbedding_subtypeVal.isOpenMap _ (hs Y (.inr rfl))
  rw [Subtype.image_preimage_coe] at h₁ h₂
  have := h₁.union h₂
  rwa [← Set.union_inter_distrib_right, hZ, Set.univ_inter] at this

end Union

/-! ### The join -/

section Join

variable (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]

/-- **The diagram of the join**: the projections of `X × Y` to `X` and to `Y`. -/
abbrev joinDiagram : spanPicture.{u}.Diagram TopCat.{u} :=
  spanDiagram (.fst : C(X × Y, X)) (.snd : C(X × Y, Y))

variable [Nonempty X] [Nonempty Y]

/-- The map from the double mapping cylinder of the projections of `X × Y` to the join. -/
def pushoutToJoin :
    C(HomotopyPushout (.fst : C(X × Y, X)) (.snd : C(X × Y, Y)), QuotientJoin X Y) :=
  HomotopyPushout.desc
    ⟨fun x => QuotientJoin.mk (x, Classical.arbitrary Y, 1),
      continuous_quot_mk.comp (by fun_prop)⟩
    ⟨fun y => QuotientJoin.mk (Classical.arbitrary X, y, 0),
      continuous_quot_mk.comp (by fun_prop)⟩
    { toFun := fun p => QuotientJoin.mk (p.2.1, p.2.2, σ p.1)
      continuous_toFun := continuous_quot_mk.comp (by fun_prop)
      map_zero_left := fun p => Quotient.sound (s := joinSetoid X Y)
        (.inr (.inr ⟨unitInterval.symm_zero, rfl, rfl⟩))
      map_one_left := fun p => Quotient.sound (s := joinSetoid X Y)
        (.inr (.inl ⟨unitInterval.symm_one, rfl, rfl⟩)) }

/-- The double mapping cylinder of the projections of `X × Y`, for nonempty `X` and `Y`, is the
join. -/
def pushoutJoinHomeomorph :
    HomotopyPushout (.fst : C(X × Y, X)) (.snd : C(X × Y, Y)) ≃ₜ QuotientJoin X Y where
  toFun := pushoutToJoin X Y
  invFun := Quotient.lift (s := joinSetoid X Y)
    (fun p => HomotopyPushout.mkCyl _ _ (σ p.2.2, (p.1, p.2.1))) (by
      rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ (h | ⟨h, h', h''⟩ | ⟨h, h', h''⟩)
      · rw [h]
      · obtain rfl : t = 0 := h
        obtain rfl : t' = 0 := h'
        obtain rfl : y = y' := h''
        change HomotopyPushout.mkCyl _ _ (σ 0, _) = HomotopyPushout.mkCyl _ _ (σ 0, _)
        rw [unitInterval.symm_zero, HomotopyPushout.mkCyl_one, HomotopyPushout.mkCyl_one]
        rfl
      · obtain rfl : t = 1 := h
        obtain rfl : t' = 1 := h'
        obtain rfl : x = x' := h''
        change HomotopyPushout.mkCyl _ _ (σ 1, _) = HomotopyPushout.mkCyl _ _ (σ 1, _)
        rw [unitInterval.symm_one, HomotopyPushout.mkCyl_zero, HomotopyPushout.mkCyl_zero]
        rfl)
  left_inv z := by
    induction z using HomotopyPushout.ind with
    | cyl q =>
      change HomotopyPushout.mkCyl _ _ (σ (σ q.1), q.2) = _
      rw [unitInterval.symm_symm]
    | left x =>
      change HomotopyPushout.mkCyl _ _ (σ 1, (x, _)) = _
      rw [unitInterval.symm_one, HomotopyPushout.mkCyl_zero]
      rfl
    | right y =>
      change HomotopyPushout.mkCyl _ _ (σ 0, (_, y)) = _
      rw [unitInterval.symm_zero, HomotopyPushout.mkCyl_one]
      rfl
  right_inv z := by
    obtain ⟨⟨x, y, t⟩, rfl⟩ := QuotientJoin.exists_mk z
    change QuotientJoin.mk (x, y, σ (σ t)) = _
    rw [unitInterval.symm_symm]
  continuous_toFun := (pushoutToJoin X Y).continuous
  continuous_invFun := Continuous.quotient_lift (s := joinSetoid X Y)
    ((HomotopyPushout.mkCyl _ _).continuous.comp (by fun_prop)) _

/-- **The homotopy colimit of the diagram `X ← X × Y → Y` of the projections is the join
`X ∗ Y`.** -/
def joinHomeomorph : hocolim (joinDiagram X Y).toTrisp ≃ₜ QuotientJoin X Y :=
  (spanHomeomorph _ _).trans (pushoutJoinHomeomorph X Y)

/-- The point of the cylinder on `X × Y` with the coordinate `t`, measured from `X`, is the point
`(1 - t) x + t y` of the join. -/
theorem joinHomeomorph_symm_mk (x : X) (y : Y) (t : I) :
    (joinHomeomorph X Y).symm (QuotientJoin.mk (x, y, t)) =
      (spanHomeomorph _ _).symm (HomotopyPushout.mkCyl _ _ (σ t, (x, y))) := rfl

/-- **The colimit of the diagram of the join** is a point. -/
@[instance_reducible]
def uniqueJoinColim : Unique (colim (joinDiagram X Y).toTrisp) where
  default := spanColimLeft _ _ (Classical.arbitrary X)
  uniq z := by
    have key : ∀ (x : X) (y : Y), spanColimLeft (.fst : C(X × Y, X)) (.snd : C(X × Y, Y)) x =
        spanColimRight (.fst : C(X × Y, X)) (.snd : C(X × Y, Y)) y := fun x y =>
      spanColim_condition (f := (.fst : C(X × Y, X))) (g := (.snd : C(X × Y, Y))) (x, y)
    induction z using spanColim_ind with
    | hl x => exact (key x (Classical.arbitrary Y)).trans (key _ _).symm
    | hr y => exact (key _ y).symm

end Join

end TopComb.ArrowPicture
