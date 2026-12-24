module

public import TopComb.Hocolim.GraphHocolim
public import TopComb.Hocolim.ArrowColimit
public import PaperLib.Topology.Homotopy.CofiberGluing

/-!
# Diagrams over the trisp `a ← c → b`

Two continuous maps `f : A → X` and `g : A → Y` define a diagram over the trisp with three vertices
`a`, `b`, `c` and two edges `c → a`, `c → b`. Its homotopy colimit is the double mapping cylinder of
`f` and `g`, which consists of `X`, `Y` and a cylinder on `A` that connects them
(`TopComb.ArrowPicture.spanHomeomorph`). If `X` is a point, then this is the mapping cone of `g`
(`TopComb.ArrowPicture.coneHomeomorph`).

The colimit of the diagram is the union of `X` and `Y` glued along `A`: maps on the colimit are
pairs of maps on `X` and `Y` that agree on `A` (`TopComb.ArrowPicture.spanColimDesc`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Examples 15.2, 15.9, 15.11.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Topology TauCeti TopComb.TrispDiagram TopComb.ArrowPicture.Diagram

open scoped unitInterval

namespace TopComb.ArrowPicture

/-! ### The arrow picture -/

/-- The three objects of the arrow picture `a ← c → b`. -/
inductive SpanOb : Type u
  /-- The object `a`. -/
  | left
  /-- The object `b`. -/
  | right
  /-- The object `c`, at which both arrows begin. -/
  | apex

/-- The two arrows of the arrow picture `a ← c → b`. -/
inductive SpanHom : SpanOb.{u} → SpanOb.{u} → Type u
  /-- The arrow `c → a`. -/
  | toLeft : SpanHom .apex .left
  /-- The arrow `c → b`. -/
  | toRight : SpanHom .apex .right

/-- The arrow picture `a ← c → b`. Its nerve has three vertices and two edges. -/
def spanPicture : ArrowPicture.{u} := ⟨SpanOb, SpanHom, fun _ _ => none⟩

instance : IsGraph spanPicture.{u} := ⟨fun _ _ => rfl⟩

variable {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(A, X)) (g : C(A, Y))

/-- **The diagram `X ← A → Y`** of two maps `f : A → X` and `g : A → Y`. -/
def spanDiagram : spanPicture.{u}.Diagram TopCat.{u} where
  obj
    | .left => TopCat.of X
    | .right => TopCat.of Y
    | .apex => TopCat.of A
  map
    | .toLeft => TopCat.ofHom f
    | .toRight => TopCat.ofHom g
  map_comp h := (Option.some_ne_none _ h.symm).elim

/-! ### The homotopy colimit -/

/-- The first half of the unit interval, parametrized from `1 / 2` to `0`. -/
def leftHalf : C(I, I) :=
  ⟨fun t => ⟨(1 - t) / 2, by have := t.2; constructor <;> linarith [this.1, this.2]⟩, by fun_prop⟩

/-- The second half of the unit interval, parametrized from `1 / 2` to `1`. -/
def rightHalf : C(I, I) :=
  ⟨fun t => ⟨(1 + t) / 2, by have := t.2; constructor <;> linarith [this.1, this.2]⟩, by fun_prop⟩

theorem leftHalf_one : leftHalf 1 = 0 := Subtype.ext (by simp [leftHalf])

theorem rightHalf_one : rightHalf 1 = 1 := Subtype.ext (by simp [rightHalf])

theorem rightHalf_zero : rightHalf 0 = leftHalf 0 := Subtype.ext (by simp [leftHalf, rightHalf])

/-- The maps of `X`, `Y`, `A` and of the two cylinders to the double mapping cylinder. The space `A`
is mapped to the middle of the cylinder. -/
def spanCocone : (spanDiagram f g).GraphCocone (HomotopyPushout f g) where
  vertex
    | .left => HomotopyPushout.inl f g
    | .right => HomotopyPushout.inr f g
    | .apex => (HomotopyPushout.mkCyl f g).comp (.prodMk (.const _ (leftHalf 0)) (.id _))
  cylinder
    | .toLeft => (HomotopyPushout.mkCyl f g).comp (.prodMap leftHalf (.id _))
    | .toRight => (HomotopyPushout.mkCyl f g).comp (.prodMap rightHalf (.id _))
  cylinder_zero
    | .toLeft => fun _ => rfl
    | .toRight => fun x => congrArg (fun t => HomotopyPushout.mkCyl f g (t, x)) rightHalf_zero
  cylinder_one
    | .toLeft => fun x => (congrArg (fun t => HomotopyPushout.mkCyl f g (t, x)) leftHalf_one).trans
        (HomotopyPushout.mkCyl_zero x)
    | .toRight => fun x => (congrArg (fun t => HomotopyPushout.mkCyl f g (t, x))
        rightHalf_one).trans (HomotopyPushout.mkCyl_one x)

/-- The map from the homotopy colimit of `X ← A → Y` to the double mapping cylinder. -/
def fromSpanHocolim : C(hocolim (spanDiagram f g).toTrisp, HomotopyPushout f g) :=
  graphDesc (spanCocone f g)

/-- The map of `X` to the homotopy colimit. -/
def spanLeft : C(X, hocolim (spanDiagram f g).toTrisp) := (spanDiagram f g).graphVertex .left

/-- The map of `Y` to the homotopy colimit. -/
def spanRight : C(Y, hocolim (spanDiagram f g).toTrisp) := (spanDiagram f g).graphVertex .right

/-- The map of `A` to the homotopy colimit. -/
def spanApex : C(A, hocolim (spanDiagram f g).toTrisp) := (spanDiagram f g).graphVertex .apex

/-- The cylinder of the edge `c → a`, as a homotopy. -/
def spanLeftHomotopy : (spanApex f g).Homotopy ((spanLeft f g).comp f) where
  toContinuousMap := (spanDiagram f g).graphCylinder (a := .apex) (b := .left) .toLeft
  map_zero_left := graphCylinder_zero (spanDiagram f g) (a := .apex) (b := .left) .toLeft
  map_one_left := graphCylinder_one (spanDiagram f g) (a := .apex) (b := .left) .toLeft

/-- The cylinder of the edge `c → b`, as a homotopy. -/
def spanRightHomotopy : (spanApex f g).Homotopy ((spanRight f g).comp g) where
  toContinuousMap := (spanDiagram f g).graphCylinder (a := .apex) (b := .right) .toRight
  map_zero_left := graphCylinder_zero (spanDiagram f g) (a := .apex) (b := .right) .toRight
  map_one_left := graphCylinder_one (spanDiagram f g) (a := .apex) (b := .right) .toRight

theorem fromSpanHocolim_left (x : X) :
    fromSpanHocolim f g (spanLeft f g x) = HomotopyPushout.inl f g x :=
  graphDesc_vertex (spanCocone f g) .left x

theorem fromSpanHocolim_right (y : Y) :
    fromSpanHocolim f g (spanRight f g y) = HomotopyPushout.inr f g y :=
  graphDesc_vertex (spanCocone f g) .right y

theorem fromSpanHocolim_apex (x : A) :
    fromSpanHocolim f g (spanApex f g x) = HomotopyPushout.mkCyl f g (leftHalf 0, x) :=
  graphDesc_vertex (spanCocone f g) .apex x

theorem fromSpanHocolim_leftHomotopy (p : I × A) :
    fromSpanHocolim f g (spanLeftHomotopy f g p) =
      HomotopyPushout.mkCyl f g (leftHalf p.1, p.2) :=
  graphDesc_cylinder (spanCocone f g) (a := .apex) (b := .left) .toLeft p

theorem fromSpanHocolim_rightHomotopy (p : I × A) :
    fromSpanHocolim f g (spanRightHomotopy f g p) =
      HomotopyPushout.mkCyl f g (rightHalf p.1, p.2) :=
  graphDesc_cylinder (spanCocone f g) (a := .apex) (b := .right) .toRight p

/-- The map from the double mapping cylinder to the homotopy colimit of `X ← A → Y`. -/
def toSpanHocolim : C(HomotopyPushout f g, hocolim (spanDiagram f g).toTrisp) :=
  HomotopyPushout.desc (spanLeft f g) (spanRight f g)
    ((spanLeftHomotopy f g).symm.trans (spanRightHomotopy f g))

theorem toSpanHocolim_leftHalf (p : I × A) :
    toSpanHocolim f g (HomotopyPushout.mkCyl f g (leftHalf p.1, p.2)) =
      spanLeftHomotopy f g p := by
  have h : ((leftHalf p.1 : I) : ℝ) ≤ 1 / 2 := by
    change (1 - (p.1 : ℝ)) / 2 ≤ 1 / 2
    linarith [p.1.2.1]
  rw [toSpanHocolim, HomotopyPushout.desc_mkCyl, ContinuousMap.Homotopy.trans_apply,
    dite_eq_left h, ContinuousMap.Homotopy.symm_apply]
  refine congrArg (fun t => spanLeftHomotopy f g (t, p.2)) (Subtype.ext ?_)
  change 1 - 2 * ((1 - (p.1 : ℝ)) / 2) = p.1
  ring

theorem toSpanHocolim_rightHalf (p : I × A) :
    toSpanHocolim f g (HomotopyPushout.mkCyl f g (rightHalf p.1, p.2)) =
      spanRightHomotopy f g p := by
  by_cases h : ((rightHalf p.1 : I) : ℝ) ≤ 1 / 2
  · have h0 : p.1 = 0 := by
      change (1 + (p.1 : ℝ)) / 2 ≤ 1 / 2 at h
      exact Subtype.ext (le_antisymm (by simpa using by linarith) p.1.2.1)
    obtain ⟨t, x⟩ := p
    obtain rfl : t = 0 := h0
    rw [rightHalf_zero]
    refine (toSpanHocolim_leftHalf f g (0, x)).trans ?_
    rw [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_zero]
  · rw [toSpanHocolim, HomotopyPushout.desc_mkCyl, ContinuousMap.Homotopy.trans_apply,
      dite_eq_right h]
    refine congrArg (fun t => spanRightHomotopy f g (t, p.2)) (Subtype.ext ?_)
    change 2 * ((1 + (p.1 : ℝ)) / 2) - 1 = p.1
    ring

theorem exists_half (t : I) : (∃ s, leftHalf s = t) ∨ ∃ s, rightHalf s = t := by
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · refine .inl ⟨⟨1 - 2 * t, by linarith, by linarith [t.2.1]⟩, Subtype.ext ?_⟩
    change (1 - (1 - 2 * (t : ℝ))) / 2 = t
    ring
  · refine .inr ⟨⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, Subtype.ext ?_⟩
    change (1 + (2 * (t : ℝ) - 1)) / 2 = t
    ring

/-- **The homotopy colimit of the diagram `X ← A → Y`** is the double mapping cylinder: it consists
of `X`, `Y` and a cylinder on `A` that connects them. -/
def spanHomeomorph : hocolim (spanDiagram f g).toTrisp ≃ₜ HomotopyPushout f g where
  toFun := fromSpanHocolim f g
  invFun := toSpanHocolim f g
  left_inv z := by
    induction z using graph_ind with
    | hv a x =>
      cases a with
      | left => exact congrArg (toSpanHocolim f g) (fromSpanHocolim_left f g x)
      | right => exact congrArg (toSpanHocolim f g) (fromSpanHocolim_right f g x)
      | apex =>
        refine (congrArg (toSpanHocolim f g) (fromSpanHocolim_apex f g x)).trans ?_
        exact (toSpanHocolim_leftHalf f g (0, x)).trans ((spanLeftHomotopy f g).apply_zero x)
    | hc α t x =>
      cases α with
      | toLeft => exact (congrArg (toSpanHocolim f g)
          (fromSpanHocolim_leftHomotopy f g (t, x))).trans (toSpanHocolim_leftHalf f g (t, x))
      | toRight => exact (congrArg (toSpanHocolim f g)
          (fromSpanHocolim_rightHomotopy f g (t, x))).trans (toSpanHocolim_rightHalf f g (t, x))
  right_inv z := by
    induction z using HomotopyPushout.ind with
    | cyl q =>
      obtain ⟨t, x⟩ := q
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := exists_half t
      · exact (congrArg _ (toSpanHocolim_leftHalf f g (s, x))).trans
          (fromSpanHocolim_leftHomotopy f g (s, x))
      · exact (congrArg _ (toSpanHocolim_rightHalf f g (s, x))).trans
          (fromSpanHocolim_rightHomotopy f g (s, x))
    | left x => exact fromSpanHocolim_left f g x
    | right y => exact fromSpanHocolim_right f g y
  continuous_toFun := (fromSpanHocolim f g).continuous
  continuous_invFun := (toSpanHocolim f g).continuous

/-- **The homotopy colimit of the diagram `∗ ← X → Y`** of a map `f : X → Y` is the mapping cone of
`f`. -/
def coneHomeomorph : hocolim (spanDiagram (.const A (PUnit.unit : PUnit.{u + 1})) g).toTrisp ≃ₜ
    MappingCone g :=
  (spanHomeomorph _ g).trans ((HomotopyPushout.symmHomeomorph _ g).trans
    (HomotopyPushout.homeomorphMappingCone g))

/-! ### The colimit -/

section Colimit

variable {f g} {Z : TopCat.{u}}

/-- The map of `X` to the colimit. -/
def spanColimLeft (f : C(A, X)) (g : C(A, Y)) : TopCat.of X ⟶ colim (spanDiagram f g).toTrisp :=
  TrispDiagram.colimι (spanDiagram f g).toTrisp (vertexOf (A := spanPicture) .left)

/-- The map of `Y` to the colimit. -/
def spanColimRight (f : C(A, X)) (g : C(A, Y)) : TopCat.of Y ⟶ colim (spanDiagram f g).toTrisp :=
  TrispDiagram.colimι (spanDiagram f g).toTrisp (vertexOf (A := spanPicture) .right)

theorem spanColim_condition (x : A) : spanColimLeft f g (f x) = spanColimRight f g (g x) :=
  (ConcreteCategory.congr_hom (map_colimι_vertexOf (spanDiagram f g)
    (a := .apex) (b := .left) .toLeft) x).trans
  (ConcreteCategory.congr_hom (map_colimι_vertexOf (spanDiagram f g)
    (a := .apex) (b := .right) .toRight) x).symm

theorem spanColim_ind {P : colim (spanDiagram f g).toTrisp → Prop}
    (hl : ∀ x, P (spanColimLeft f g x)) (hr : ∀ y, P (spanColimRight f g y))
    (z : colim (spanDiagram f g).toTrisp) : P z := by
  obtain ⟨a, x, rfl⟩ := exists_colimι_vertexOf (D := spanDiagram f g) z
  cases a with
  | left => exact hl x
  | right => exact hr x
  | apex =>
    have h := ConcreteCategory.congr_hom (map_colimι_vertexOf (spanDiagram f g)
      (a := .apex) (b := .left) .toLeft) x
    exact (congrArg P h).mp (hl (f x))

/-- **The universal property of the colimit of `X ← A → Y`**: maps on `X` and `Y` that agree on
`A`. -/
def spanColimDesc (u : C(X, Z)) (v : C(Y, Z)) (h : ∀ x, u (f x) = v (g x)) :
    colim (spanDiagram f g).toTrisp ⟶ Z :=
  nerveColimDesc (D := spanDiagram f g)
    (fun | .left => TopCat.ofHom u | .right => TopCat.ofHom v | .apex => TopCat.ofHom (u.comp f))
    (fun
      | .toLeft => rfl
      | .toRight => by
        ext x
        exact (h x).symm)

theorem spanColimDesc_left (u : C(X, Z)) (v : C(Y, Z)) (h : ∀ x, u (f x) = v (g x)) (x : X) :
    spanColimDesc u v h (spanColimLeft f g x) = u x := rfl

theorem spanColimDesc_right (u : C(X, Z)) (v : C(Y, Z)) (h : ∀ x, u (f x) = v (g x)) (y : Y) :
    spanColimDesc u v h (spanColimRight f g y) = v y := rfl

variable (g)

/-- The quotient of `Y` in which all points of the image of a map `A → Y` are identified. -/
def ImageQuotient : Type u := Quot fun y y' : Y => y ∈ Set.range g ∧ y' ∈ Set.range g

instance : TopologicalSpace (ImageQuotient g) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The map from the colimit of `∗ ← X → Y` to the quotient `Y / f(X)`. -/
def fromConeColim (a : A) : colim (spanDiagram (.const A (PUnit.unit : PUnit.{u + 1})) g).toTrisp ⟶
    TopCat.of (ImageQuotient g) :=
  spanColimDesc (.const _ (Quot.mk _ (g a))) ⟨Quot.mk _, continuous_quot_mk⟩ fun x =>
    Quot.sound ⟨⟨a, rfl⟩, ⟨x, rfl⟩⟩

/-- **The colimit of the diagram `∗ ← X → Y`** of a map `f : X → Y` on a nonempty space is the
quotient `Y / f(X)`, in which all points of the image of `f` are identified. -/
def coneColimHomeomorph [Nonempty A] :
    colim (spanDiagram (.const A (PUnit.unit : PUnit.{u + 1})) g).toTrisp ≃ₜ ImageQuotient g where
  toFun := fromConeColim g (Classical.arbitrary A)
  invFun := Quot.lift (spanColimRight _ g) (by
    rintro _ _ ⟨⟨x, rfl⟩, ⟨x', rfl⟩⟩
    exact (spanColim_condition x).symm.trans (spanColim_condition x'))
  left_inv z := by
    induction z using spanColim_ind with
    | hl x => exact (spanColim_condition (g := g) (Classical.arbitrary A)).symm
    | hr y => rfl
  right_inv z := by
    obtain ⟨y, rfl⟩ := Quot.exists_rep z
    rfl
  continuous_toFun := (fromConeColim g _).hom.continuous
  continuous_invFun := continuous_quot_lift _ (spanColimRight _ g).hom.continuous

end Colimit

end TopComb.ArrowPicture
