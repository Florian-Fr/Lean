module

public import TopComb.Hocolim.MapDiagrams
public import TopComb.Hocolim.SpanDiagrams
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Base projections to the interval and to the circle

The space of the trisp `v → w` and the space of the trisp `a ← c → b` are homeomorphic to the unit
interval, and the space of the trisp with one vertex and one edge is a circle. Under these
homeomorphisms the base projections of the homotopy colimits over these trisps are the projections
of the cylinders to the coordinate in `[0, 1]`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Example 15.11.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Topology TauCeti TopComb.TrispDiagram TopComb.ArrowPicture.Diagram

open scoped unitInterval

namespace TopComb.ArrowPicture

/-- The map of a one-point space to itself. -/
abbrev pointMap : C(PUnit.{u + 1}, PUnit.{u + 1}) := .id _

/-! ### The trisp with two vertices and one edge -/

section Arrow

/-- The height function of a mapping cylinder: the coordinate in `[0, 1]`, which is `1` on the
base. -/
def cylinderHeight {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(MappingCylinder f, I) := MappingCylinder.lift .fst (.const _ 1) fun _ => rfl

theorem cylinderHeight_mkCyl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (p : I × X) : cylinderHeight f (MappingCylinder.mkCyl f p) = p.1 :=
  MappingCylinder.lift_mkCyl _ p

theorem cylinderHeight_mkBase {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (y : Y) : cylinderHeight f (MappingCylinder.mkBase f y) = 1 :=
  MappingCylinder.lift_mkBase _ y

/-- The mapping cylinder of the map of a point is the unit interval. -/
def pointCylinderHomeomorph : MappingCylinder pointMap.{u} ≃ₜ I where
  toFun := cylinderHeight pointMap
  invFun t := MappingCylinder.mkCyl _ (t, PUnit.unit)
  left_inv z := by
    induction z using MappingCylinder.ind with
    | cyl p => rw [cylinderHeight_mkCyl]
    | base y =>
      rw [cylinderHeight_mkBase]
      exact MappingCylinder.mkCyl_one _
  right_inv t := cylinderHeight_mkCyl _ _
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := (MappingCylinder.mkCyl _).continuous.comp (by fun_prop)

instance uniqueArrowPoint : ∀ a : ArrowOb.{u}, Unique ((arrowDiagram pointMap.{u}).obj a)
  | .source => inferInstanceAs (Unique PUnit)
  | .target => inferInstanceAs (Unique PUnit)

instance (v : arrowPicture.{u}.nerve.Simplex 0) :
    Unique ((arrowDiagram pointMap.{u}).toTrisp.obj v) := uniqueArrowPoint (Chain.obj v 0)

/-- **The space of the trisp with two vertices and one edge** is the unit interval. -/
def arrowSpaceHomeomorph : arrowPicture.{u}.nerve.Space ≃ₜ I :=
  (pointHocolimHomeomorph (arrowDiagram pointMap.{u}).toTrisp).symm.trans
    ((arrowHomeomorph pointMap).trans pointCylinderHomeomorph)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- **The base projection of the mapping cylinder** is the projection to the unit interval. -/
theorem arrowSpaceHomeomorph_baseProjection (z : MappingCylinder f) :
    arrowSpaceHomeomorph (baseProjection (arrowDiagram f).toTrisp ((arrowHomeomorph f).symm z)) =
      cylinderHeight f z := by
  induction z using MappingCylinder.ind with
  | cyl p =>
    rw [cylinderHeight_mkCyl]
    refine (congrArg (fun z => arrowSpaceHomeomorph (baseProjection _ z))
      (toArrowHocolim_mkCyl f p)).trans ?_
    refine (congrArg arrowSpaceHomeomorph (((arrowDiagram f).baseProjection_graphCylinder
      (a := .source) (b := .target) .arrow p).trans
        ((arrowDiagram pointMap.{u}).baseProjection_graphCylinder
          (a := .source) (b := .target) .arrow (p.1, PUnit.unit)).symm)).trans ?_
    refine (congrArg (fun z => pointCylinderHomeomorph (arrowHomeomorph pointMap z))
      ((pointHocolimHomeomorph (arrowDiagram pointMap.{u}).toTrisp).symm_apply_apply _)).trans ?_
    exact (congrArg pointCylinderHomeomorph (fromArrowHocolim_cylinder pointMap _)).trans
      (cylinderHeight_mkCyl _ _)
  | base y =>
    rw [cylinderHeight_mkBase]
    refine (congrArg (fun z => arrowSpaceHomeomorph (baseProjection _ z))
      (toArrowHocolim_mkBase f y)).trans ?_
    refine (congrArg arrowSpaceHomeomorph (((arrowDiagram f).baseProjection_graphVertex
      .target y).trans ((arrowDiagram pointMap.{u}).baseProjection_graphVertex
        .target PUnit.unit).symm)).trans ?_
    refine (congrArg (fun z => pointCylinderHomeomorph (arrowHomeomorph pointMap z))
      ((pointHocolimHomeomorph (arrowDiagram pointMap.{u}).toTrisp).symm_apply_apply _)).trans ?_
    exact (congrArg pointCylinderHomeomorph (fromArrowHocolim_target pointMap _)).trans
      (cylinderHeight_mkBase _ _)

end Arrow

/-! ### The trisp with three vertices and two edges -/

section Span

/-- The height function of a double mapping cylinder: the coordinate in `[0, 1]`, which is `0` on
the first space and `1` on the second space. -/
def pushoutHeight {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, X)) (g : C(A, Y)) : C(HomotopyPushout f g, I) :=
  HomotopyPushout.desc (.const _ 0) (.const _ 1)
    { toContinuousMap := .fst, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }

/-- The double mapping cylinder of two maps of points is the unit interval. -/
def pointPushoutHomeomorph : HomotopyPushout pointMap.{u} pointMap.{u} ≃ₜ I where
  toFun := pushoutHeight pointMap pointMap
  invFun t := HomotopyPushout.mkCyl _ _ (t, PUnit.unit)
  left_inv z := by
    induction z using HomotopyPushout.ind with
    | cyl p => rfl
    | left x => exact HomotopyPushout.mkCyl_zero _
    | right y => exact HomotopyPushout.mkCyl_one _
  right_inv t := rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := (HomotopyPushout.mkCyl _ _).continuous.comp (by fun_prop)

instance uniqueSpanPoint : ∀ a : SpanOb.{u}, Unique ((spanDiagram pointMap.{u} pointMap.{u}).obj a)
  | .left => inferInstanceAs (Unique PUnit)
  | .right => inferInstanceAs (Unique PUnit)
  | .apex => inferInstanceAs (Unique PUnit)

instance (v : spanPicture.{u}.nerve.Simplex 0) :
    Unique ((spanDiagram pointMap.{u} pointMap.{u}).toTrisp.obj v) :=
  uniqueSpanPoint (Chain.obj v 0)

/-- **The space of the trisp `a ← c → b`** is the unit interval. -/
def spanSpaceHomeomorph : spanPicture.{u}.nerve.Space ≃ₜ I :=
  (pointHocolimHomeomorph (spanDiagram pointMap.{u} pointMap.{u}).toTrisp).symm.trans
    ((spanHomeomorph pointMap pointMap).trans pointPushoutHomeomorph)

variable {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(A, X)) (g : C(A, Y))

theorem spanSpaceHomeomorph_baseProjection_point
    (z : hocolim (spanDiagram pointMap.{u} pointMap.{u}).toTrisp) :
    spanSpaceHomeomorph (baseProjection _ z) =
      pushoutHeight pointMap pointMap (spanHomeomorph pointMap pointMap z) :=
  congrArg (fun z => pointPushoutHomeomorph (spanHomeomorph pointMap pointMap z))
    ((pointHocolimHomeomorph (spanDiagram pointMap.{u} pointMap.{u}).toTrisp).symm_apply_apply z)

/-- **The base projection of the double mapping cylinder** is the projection to the unit
interval. -/
theorem spanSpaceHomeomorph_baseProjection (z : hocolim (spanDiagram f g).toTrisp) :
    spanSpaceHomeomorph (baseProjection (spanDiagram f g).toTrisp z) =
      pushoutHeight f g (spanHomeomorph f g z) := by
  induction z using graph_ind with
  | hv a x =>
    refine (congrArg spanSpaceHomeomorph (((spanDiagram f g).baseProjection_graphVertex a x).trans
      ((spanDiagram pointMap.{u} pointMap.{u}).baseProjection_graphVertex a
        (uniqueSpanPoint a).default).symm)).trans ?_
    refine (spanSpaceHomeomorph_baseProjection_point _).trans ?_
    cases a with
    | left =>
      exact (congrArg _ (fromSpanHocolim_left pointMap pointMap _)).trans
        (congrArg (pushoutHeight f g) (fromSpanHocolim_left f g x)).symm
    | right =>
      exact (congrArg _ (fromSpanHocolim_right pointMap pointMap _)).trans
        (congrArg (pushoutHeight f g) (fromSpanHocolim_right f g x)).symm
    | apex =>
      exact (congrArg _ (fromSpanHocolim_apex pointMap pointMap _)).trans
        (congrArg (pushoutHeight f g) (fromSpanHocolim_apex f g x)).symm
  | hc α t x =>
    refine (congrArg spanSpaceHomeomorph (((spanDiagram f g).baseProjection_graphCylinder α
      (t, x)).trans ((spanDiagram pointMap.{u} pointMap.{u}).baseProjection_graphCylinder α
        (t, (uniqueSpanPoint _).default)).symm)).trans ?_
    refine (spanSpaceHomeomorph_baseProjection_point _).trans ?_
    cases α with
    | toLeft =>
      exact (congrArg _ (fromSpanHocolim_leftHomotopy pointMap pointMap _)).trans
        (congrArg (pushoutHeight f g) (fromSpanHocolim_leftHomotopy f g (t, x))).symm
    | toRight =>
      exact (congrArg _ (fromSpanHocolim_rightHomotopy pointMap pointMap _)).trans
        (congrArg (pushoutHeight f g) (fromSpanHocolim_rightHomotopy f g (t, x))).symm

/-- The homeomorphism with the mapping cone preserves the cylinder; the cone point has the
coordinate `0`. -/
theorem coneHomeomorph_symm_mkCyl (p : I × A) :
    (coneHomeomorph g).symm (MappingCone.mkCyl g p) =
      (spanHomeomorph (.const A (PUnit.unit : PUnit.{u + 1})) g).symm (.mkCyl _ g p) := by
  refine congrArg (spanHomeomorph (.const A (PUnit.unit : PUnit.{u + 1})) g).symm
    ((Homeomorph.symm_apply_eq _).mpr ?_)
  refine ((HomotopyPushout.homeomorphMappingCone_mkCyl.{u, u, u} g
    (unitInterval.symm p.1, p.2)).trans ?_).symm
  rw [unitInterval.symm_symm]

theorem coneHomeomorph_symm_mkBase (y : Y) :
    (coneHomeomorph g).symm (MappingCone.mkBase g y) =
      (spanHomeomorph (.const A (PUnit.unit : PUnit.{u + 1})) g).symm (.inr _ g y) := by
  refine congrArg (spanHomeomorph (.const A (PUnit.unit : PUnit.{u + 1})) g).symm
    ((Homeomorph.symm_apply_eq _).mpr ?_)
  exact (HomotopyPushout.homeomorphMappingCone_inl.{u, u, u} g y).symm

end Span

/-! ### The trisp with one vertex and one edge -/

section Loop

/-- The map from `LoopCylinder f` to the circle that takes the coordinate in `[0, 1]` modulo `1`;
the space `X` is mapped to `0`. -/
def loopAngle {X : Type u} [TopologicalSpace X] (f : C(X, X)) :
    C(LoopCylinder f, AddCircle (1 : ℝ)) where
  toFun := Quot.lift (Sum.elim (fun _ => 0) fun p => ((p.1 : ℝ) : AddCircle (1 : ℝ))) (by
    rintro _ _ (x | x)
    · exact AddCircle.coe_zero _
    · exact AddCircle.coe_period _)
  continuous_toFun := continuous_quot_lift _ (continuous_const.sumElim
    ((AddCircle.continuous_mk' _).comp (by fun_prop)))

theorem loopAngle_point_injective : Function.Injective (loopAngle pointMap.{u}) := by
  have h0 : (Quot.mk _ (.inl PUnit.unit) : LoopCylinder pointMap.{u}) =
      Quot.mk _ (.inr (0, PUnit.unit)) := (Quot.sound (.zero _)).symm
  have h1 : (Quot.mk _ (.inr (1, PUnit.unit)) : LoopCylinder pointMap.{u}) =
      Quot.mk _ (.inr (0, PUnit.unit)) := (Quot.sound (.one _)).trans h0
  have hs : ∀ z : LoopCylinder pointMap.{u}, ∃ t : I, (t : ℝ) < 1 ∧
      Quot.mk _ (.inr (t, PUnit.unit)) = z := by
    intro z
    obtain ⟨x | ⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    · exact ⟨0, zero_lt_one, h0.symm⟩
    · obtain h | h := t.2.2.lt_or_eq
      · exact ⟨t, h, rfl⟩
      · obtain rfl : t = 1 := Subtype.ext h
        exact ⟨0, zero_lt_one, h1.symm⟩
  intro z w h
  obtain ⟨t, ht, rfl⟩ := hs z
  obtain ⟨s, hs', rfl⟩ := hs w
  have : (t : ℝ) = s := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using ⟨t.2.1, ht⟩) (by simpa using ⟨s.2.1, hs'⟩)).mp h
  rw [Subtype.ext this]

theorem loopAngle_point_surjective : Function.Surjective (loopAngle pointMap.{u}) := by
  intro z
  obtain ⟨t, rfl⟩ := (AddCircle.homeoIccQuot (1 : ℝ) 0).symm.surjective z
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep t
  exact ⟨Quot.mk _ (.inr (⟨t, by simpa using ht⟩, PUnit.unit)), rfl⟩

instance : CompactSpace (LoopCylinder pointMap.{u}) := inferInstanceAs (CompactSpace (Quot _))

/-- The cylinder of a point, attached to the point by its two ends, is the circle. -/
def pointLoopHomeomorph : LoopCylinder pointMap.{u} ≃ₜ AddCircle (1 : ℝ) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (loopAngle pointMap.{u})
    ⟨loopAngle_point_injective, loopAngle_point_surjective⟩) (loopAngle pointMap).continuous

instance (v : loopPicture.{u}.nerve.Simplex 0) :
    Unique ((loopDiagram pointMap.{u}).toTrisp.obj v) := inferInstanceAs (Unique PUnit)

/-- **The space of the trisp with one vertex and one edge** is the circle. -/
def loopSpaceHomeomorph : loopPicture.{u}.nerve.Space ≃ₜ AddCircle (1 : ℝ) :=
  (pointHocolimHomeomorph (loopDiagram pointMap.{u}).toTrisp).symm.trans
    ((loopHomeomorph pointMap).trans pointLoopHomeomorph)

variable {X : Type u} [TopologicalSpace X] (f : C(X, X))

theorem loopSpaceHomeomorph_baseProjection_point (z : hocolim (loopDiagram pointMap.{u}).toTrisp) :
    loopSpaceHomeomorph (baseProjection _ z) = loopAngle pointMap (loopHomeomorph pointMap z) :=
  congrArg (fun z => pointLoopHomeomorph (loopHomeomorph pointMap z))
    ((pointHocolimHomeomorph (loopDiagram pointMap.{u}).toTrisp).symm_apply_apply z)

/-- **The base projection of the homotopy colimit of `f : X → X`** is the projection to the circle
that is given by the coordinate of the cylinder. -/
theorem loopSpaceHomeomorph_baseProjection (z : hocolim (loopDiagram f).toTrisp) :
    loopSpaceHomeomorph (baseProjection (loopDiagram f).toTrisp z) =
      loopAngle f (loopHomeomorph f z) := by
  induction z using graph_ind with
  | hv a x =>
    refine (congrArg loopSpaceHomeomorph (((loopDiagram f).baseProjection_graphVertex a x).trans
      ((loopDiagram pointMap.{u}).baseProjection_graphVertex a PUnit.unit).symm)).trans ?_
    refine (loopSpaceHomeomorph_baseProjection_point _).trans ?_
    exact (congrArg _ (fromLoopHocolim_vertex pointMap a _)).trans
      (congrArg (loopAngle f) (fromLoopHocolim_vertex f a x)).symm
  | hc α t x =>
    refine (congrArg loopSpaceHomeomorph (((loopDiagram f).baseProjection_graphCylinder α
      (t, x)).trans ((loopDiagram pointMap.{u}).baseProjection_graphCylinder α
        (t, PUnit.unit)).symm)).trans ?_
    refine (loopSpaceHomeomorph_baseProjection_point _).trans ?_
    exact (congrArg _ (fromLoopHocolim_cylinder pointMap α (t, PUnit.unit))).trans
      (congrArg (loopAngle f) (fromLoopHocolim_cylinder f α (t, x))).symm

end Loop

end TopComb.ArrowPicture
