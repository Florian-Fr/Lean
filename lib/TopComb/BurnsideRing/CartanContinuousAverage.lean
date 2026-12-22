module

public import TopComb.BurnsideRing.CartanContinuousBundle

/-!
# Equivariantizing a presentation by averaging

Suppose the underlying vector bundle is presented by a continuous idempotent
on a product with U. The matrices of the G-action between the retracts must
depend continuously on the base point. Taking all translates of the inclusion
and averaging the projections gives an equivariant presentation with ambient
representation the functions G → U.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

variable {G : Type} [Group G] {X : Type*} [MulAction G X]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {B : DiscreteBundle ℂ G X}

namespace Averaging

/-- The arrow labelled g starting at x. -/
def step (g : G) (x : ActionCategory G X) : x ⟶ ActionCategory.objEquiv G X (g • x.back) :=
  Functor.Elements.homMk g rfl

/-- A nonequivariant presentation of the underlying family. -/
structure Presentation (B : DiscreteBundle ℂ G X) (U : Type) [AddCommGroup U] [Module ℂ U] where
  i : ∀ x, B.obj x →ₗ[ℂ] U
  p : ∀ x, U →ₗ[ℂ] B.obj x
  ip : ∀ x v, p x (i x v) = v

namespace Presentation

variable (P : Presentation B U) {x y z : ActionCategory G X}

def into (a : x ⟶ y) : B.obj x →ₗ[ℂ] U := (P.i y).comp (B.map a).hom.hom

def out (a : x ⟶ y) : U →ₗ[ℂ] B.obj x := (B.map (inv a)).hom.hom.comp (P.p y)

theorem arrow_eq (a : x ⟶ y) (b : x ⟶ z) (h : (a.hom : G) = (b.hom : G)) : y = z := by
  apply (ActionCategory.objEquiv G X).symm.injective
  change y.back = z.back
  have ha : (a.hom : G) • x.back = y.back := a.map_val
  have hb : (b.hom : G) • x.back = z.back := b.map_val
  exact ha.symm.trans ((congrArg (fun g : G => g • x.back) h).trans hb)

theorem into_eq (a : x ⟶ y) (b : x ⟶ z) (h : (a.hom : G) = (b.hom : G)) :
    P.into a = P.into b := by
  obtain rfl := arrow_eq a b h
  rw [show a = b from Functor.Elements.Hom.ext h]

theorem out_eq (a : x ⟶ y) (b : x ⟶ z) (h : (a.hom : G) = (b.hom : G)) :
    P.out a = P.out b := by
  obtain rfl := arrow_eq a b h
  rw [show a = b from Functor.Elements.Hom.ext h]

theorem out_into (a : x ⟶ y) (v : B.obj x) : P.out a (P.into a v) = v := by
  change (B.map (inv a)).hom.hom (P.p y (P.i y _)) = _
  rw [P.ip]
  change (B.map a ≫ B.map (inv a)).hom.hom v = _
  rw [← B.map_comp, IsIso.hom_inv_id, B.map_id]
  rfl

theorem into_action (a : x ⟶ y) (g : G) (v : B.obj x) :
    P.into (step g y) ((B.map a).hom.hom v) = P.into (step (g * (a.hom : G)) x) v := by
  rw [← P.into_eq (a ≫ step g y) _ (show ((a ≫ step g y).hom : G) =
    ((step (g * (a.hom : G)) x).hom : G) from rfl)]
  unfold into
  rw [B.map_comp]
  rfl

theorem out_action (a : x ⟶ y) (g : G) (v : U) :
    (B.map a).hom.hom (P.out (step (g * (a.hom : G)) x) v) = P.out (step g y) v := by
  rw [← P.out_eq (a ≫ step g y) _ (show ((a ≫ step g y).hom : G) =
    ((step (g * (a.hom : G)) x).hom : G) from rfl)]
  let b := step g y
  change (B.map (inv (a ≫ b)) ≫ B.map a).hom.hom (P.p _ v) = _
  rw [← B.map_comp, IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rfl

section Main

variable [Fintype G] [Module.Finite ℂ U]

def ambient (G : Type) [Group G] [Fintype G] (U : Type) [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] : FDRep ℂ G :=
  FDRep.of (show Representation ℂ G (G → U) from {
    toFun g := {
      toFun f h := f (h * g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    map_one' := by apply LinearMap.ext; intro f; funext h; change f (h * 1) = f h; rw [mul_one]
    map_mul' g h := by apply LinearMap.ext; intro f; funext a; change f (a * (g * h)) = f (a * g * h); rw [mul_assoc] })

def embed : B ⟶ (fromPointBundle ℂ G X).obj (ambient G U) where
  app x := FGModuleCat.ofHom (LinearMap.pi fun g => P.into (step g x))
  naturality {x y} a := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext g
    exact P.into_action a g v

def average : (fromPointBundle ℂ G X).obj (ambient G U) ⟶ B where
  app x := FGModuleCat.ofHom ((Fintype.card G : ℂ)⁻¹ •
    ∑ h : G, (P.out (step h x)).comp (LinearMap.proj h))
  naturality {x y} a := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change ((Fintype.card G : ℂ)⁻¹ • ∑ h : G, (P.out (step h y)).comp (LinearMap.proj h))
        (fun h => (v : G → U) (h * (a.hom : G))) =
      (B.map a).hom.hom (((Fintype.card G : ℂ)⁻¹ •
        ∑ h : G, (P.out (step h x)).comp (LinearMap.proj h)) v)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    erw [map_smul, LinearMap.sum_apply, map_sum]
    apply congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    exact Fintype.sum_equiv (Equiv.mulRight (a.hom : G)) _ _ fun h =>
      (P.out_action a h ((v : G → U) (h * (a.hom : G)))).symm

theorem embed_average : P.embed ≫ P.average = 𝟙 B := by
  apply NatTrans.ext
  funext x
  apply FGModuleCat.hom_ext
  ext v
  change ((Fintype.card G : ℂ)⁻¹ • ∑ h : G, (P.out (step h x)).comp (LinearMap.proj h))
    (fun h => P.into (step h x) v) = v
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    out_into, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') v

/-- The (g,h) block of the equivariant presentation before normalization. -/
def block (g h : G) (x : X) : Module.End ℂ U :=
  (P.into (step g (ActionCategory.objEquiv G X x))).comp (P.out (step h (ActionCategory.objEquiv G X x)))

/-- A matrix supported at one pair of indices. -/
def blockMap (g h : G) : Module.End ℂ U →ₗ[ℂ] Module.End ℂ (G → U) where
  toFun T := (LinearMap.single ℂ (fun _ : G => U) g).comp (T.comp (LinearMap.proj h))
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    exact map_add (LinearMap.single ℂ (fun _ : G => U) g) _ _
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro v
    exact map_smul (LinearMap.single ℂ (fun _ : G => U) g) _ _

/-- The translated embedding after the averaged projection. -/
def matrixAt (x : X) : Module.End ℂ (G → U) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ∑ h : G, blockMap g h (P.block g h x)

omit [Module.Finite ℂ U] in
theorem matrixAt_apply (x : X) (v : G → U) (g : G) :
    P.matrixAt x v g = P.into (step g (ActionCategory.objEquiv G X x))
      (((Fintype.card G : ℂ)⁻¹ • ∑ h : G, (P.out (step h (ActionCategory.objEquiv G X x))).comp (LinearMap.proj h)) v) := by
  simp only [matrixAt, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, map_smul, map_sum]
  rw [Finset.sum_eq_single g]
  · apply congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro h _
    exact Pi.single_eq_same (M := fun _ : G => U) g (P.block g h x (v h))
  · intro j _ hj
    exact Finset.sum_eq_zero fun h _ => Pi.single_eq_of_ne (M := fun _ : G => U) hj.symm (P.block j h x (v h))
  · simp

omit [Fintype G] [Module.Finite ℂ U] in
theorem block_eq (x : X) (g h : G) :
    P.block g h x = (P.into (step (g * h⁻¹) (ActionCategory.objEquiv G X (h • x)))).comp (P.p (ActionCategory.objEquiv G X (h • x))) := by
  let a := step h (ActionCategory.objEquiv G X x)
  have ha : ((inv a).hom : G) * h = 1 :=
    congrArg (fun t => (Functor.Elements.Hom.hom t : G)) (IsIso.hom_inv_id a)
  have e := P.into_eq (inv a ≫ step g (ActionCategory.objEquiv G X x))
    (step (g * h⁻¹) (ActionCategory.objEquiv G X (h • x)))
    (congrArg (g * ·) (eq_inv_of_mul_eq_one_left ha))
  unfold into at e
  rw [B.map_comp] at e
  exact congrArg (fun u => LinearMap.comp u (P.p (ActionCategory.objEquiv G X (h • x)))) e

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- Continuity of the action in the original presentation, including the
idempotent itself at the identity element. -/
def ContinuousAction : Prop :=
  ∀ g : G, MatrixContinuous (fun x : X =>
    (P.into (step g (ActionCategory.objEquiv G X x))).comp (P.p (ActionCategory.objEquiv G X x)))

omit [Module.Finite ℂ U] in
theorem matrixAt_continuous (hc : P.ContinuousAction) : MatrixContinuous P.matrixAt := by
  have hb (g h : G) : MatrixContinuous (P.block g h) := by
    have he : P.block g h = (fun x : X =>
        (P.into (step (g * h⁻¹) (ActionCategory.objEquiv G X (h • x)))).comp
          (P.p (ActionCategory.objEquiv G X (h • x)))) :=
      funext fun x => P.block_eq x g h
    rw [he]
    exact (hc (g * h⁻¹)).pull (continuous_const_smul h)
  intro l
  simp only [matrixAt, map_smul, map_sum, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum _ fun g _ =>
    continuous_finsetSum _ fun h _ => ?_)
  exact hb g h (l.comp (blockMap g h))

theorem average_regular (hc : P.ContinuousAction) : Regular (P.average ≫ P.embed) := by
  let L : Module.End ℂ (G → U) →ₗ[ℂ] ((ambient G U).V ⟶ (ambient G U).V) := {
    toFun t := FGModuleCat.ofHom t
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have h : (fun x : X => ((P.average ≫ P.embed).app x :
      (ambient G U).V ⟶ (ambient G U).V)) = fun x => L (P.matrixAt x) := by
    funext x
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext g
    exact (P.matrixAt_apply x v g).symm
  unfold Regular
  rw [h]
  exact (P.matrixAt_continuous hc).linear L

/-- Finite averaging realizes a nonequivariant presentation with continuous
action matrices as an equivariant retract. -/
def equivariant (hc : P.ContinuousAction) : ContinuousBundle G X where
  family := B
  ambient := ambient G U
  incl := P.embed
  proj := P.average
  retract := P.embed_average
  regular := P.average_regular hc

theorem equivariant_family (hc : P.ContinuousAction) : (P.equivariant hc).family = B := rfl

end Main
end Presentation
end Averaging

end TopComb.BurnsideRing
