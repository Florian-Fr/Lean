module

public import TopComb.Index.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Basic
public import TopComb.KTheory.RealProjective
public import TopComb.KTheory.BottTensor
public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import TopComb.Index.Dihedral.NonfreeHomotopy
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The double mapping cylinder of two maps

For maps `f c : C(D, A)`, `Cylinder f c` is the quotient of `A ⊕ (D × I)` that glues `(d, 0)` to
`f d` and `(d, 1)` to `c d`. When `A` and `D` carry free involutions and `f`, `c` are odd, the
cylinder carries the induced free involution (`Cylinder.act_free`), and an equivariant homotopy
between the restrictions gives an equivariant product map (`Cylinder.productMap_equivariant`).
-/

@[expose] public section

noncomputable section
open scoped unitInterval
namespace TopComb.Hedetniemi

universe u v w s
variable {A : Type u} {D : Type v} {X : Type w} {T : Type s}
variable [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace T]

/-- Double mapping cylinder with endpoints attached by the two maps. -/
inductive CylinderRel (f c : C(D,A)) : A ⊕ (D × I) → A ⊕ (D × I) → Prop
  | zero (d : D) : CylinderRel f c (.inr (d,0)) (.inl (f d))
  | one (d : D) : CylinderRel f c (.inr (d,1)) (.inl (c d))

/-- The double mapping cylinder of `f` and `c`, the quotient of `A ⊕ (D × I)` gluing `(d, 0)` to `f
d` and `(d, 1)` to `c d`. -/
def Cylinder (f c : C(D,A)) := Quot (CylinderRel f c)

namespace Cylinder

variable (f c : C(D,A))

instance : TopologicalSpace (Cylinder f c) :=
    inferInstanceAs (TopologicalSpace (Quot (CylinderRel f c)))

/-- The quotient map onto the double mapping cylinder. -/
def q : A ⊕ (D × I) → Cylinder f c := Quot.mk _

theorem continuous_q : Continuous (q f c) := continuous_quot_mk

/-- The inclusion of `A` into the double mapping cylinder. -/
def left : C(A,Cylinder f c) := ⟨q f c ∘ Sum.inl, (continuous_q f c).comp continuous_inl⟩

/-- The map from `D × I` into the double mapping cylinder. -/
def middle : C(D × I,Cylinder f c) := ⟨q f c ∘ Sum.inr, (continuous_q f c).comp continuous_inr⟩

@[simp] theorem middle_zero (d : D) : middle f c (d,0) = left f c (f d) :=
  Quot.sound (.zero d)
@[simp] theorem middle_one (d : D) : middle f c (d,1) = left f c (c d) :=
  Quot.sound (.one d)

/-- Canonical set-level representative; used only for the freeness check. -/
def normal : A ⊕ (D × I) → A ⊕ (D × I)
  | .inl a => .inl a
  | .inr (d,t) => if t=0 then .inl (f d) else if t=1 then .inl (c d) else .inr (d,t)

theorem normal_rel (a b : A ⊕ (D × I)) (h : CylinderRel f c a b) :
    normal f c a = normal f c b := by
  cases h with
  | zero d => simp [normal]
  | one d => simp [normal]

/-- The normal form of a point of the double mapping cylinder. -/
def normalQ : Cylinder f c → A ⊕ (D × I) :=
  Quot.lift (normal f c) (normal_rel f c)

theorem left_injective : Function.Injective (left f c) := by
  intro a b h
  have h' := congrArg (normalQ f c) h
  exact Sum.inl.inj h'

variable (τA : C(A,A)) (τD : C(D,D))
variable (hf : ∀ d, f (τD d) = τA (f d)) (hc : ∀ d, c (τD d) = τA (c d))

/-- The involution of `A ⊕ (D × I)` given by `τA` and `τD`. -/
def actRep : A ⊕ (D × I) → A ⊕ (D × I) :=
  Sum.map τA (fun p => (τD p.1,p.2))

theorem continuous_actRep : Continuous (actRep τA τD) :=
  τA.continuous.sumMap ((τD.continuous.comp continuous_fst).prodMk continuous_snd)

include hf hc in
theorem act_rel (a b : A ⊕ (D × I)) (h : CylinderRel f c a b) :
    CylinderRel f c (actRep τA τD a) (actRep τA τD b) := by
  cases h with
  | zero d => change CylinderRel f c (.inr (τD d,0)) (.inl (τA (f d)))
              rw [← hf d]
              exact .zero _
  | one d => change CylinderRel f c (.inr (τD d,1)) (.inl (τA (c d)))
             rw [← hc d]
             exact .one _

/-- The involution of the double mapping cylinder induced by `τA` and `τD`. -/
def act : C(Cylinder f c,Cylinder f c) :=
  ⟨Quot.lift (q f c ∘ actRep τA τD) (fun a b h => Quot.sound (act_rel f c τA τD hf hc a b h)),
    continuous_quot_lift _ ((continuous_q f c).comp (continuous_actRep τA τD))⟩

@[simp] theorem act_q (p : A ⊕ (D × I)) :
    act f c τA τD hf hc (q f c p) = q f c (actRep τA τD p) := rfl

@[simp] theorem act_left (a : A) :
    act f c τA τD hf hc (left f c a) = left f c (τA a) := rfl

@[simp] theorem act_middle (d : D) (t : I) :
    act f c τA τD hf hc (middle f c (d,t)) = middle f c (τD d,t) := rfl

theorem act_involutive (hA : Function.Involutive τA) (hD : Function.Involutive τD) :
    Function.Involutive (act f c τA τD hf hc) := by
  intro p
  refine Quot.inductionOn p ?_
  intro a
  change q f c (actRep τA τD (actRep τA τD a)) = q f c a
  cases a with
  | inl a => simp [actRep, hA a]
  | inr dt => obtain ⟨d,t⟩ := dt
              simp [actRep, hD d]

theorem act_free (hA : ∀ a, τA a ≠ a) (hD : ∀ d, τD d ≠ d) :
    ∀ p, act f c τA τD hf hc p ≠ p := by
  intro p
  refine Quot.inductionOn p ?_
  intro a he
  have h := congrArg (normalQ f c) he
  change normal f c (actRep τA τD a) = normal f c a at h
  cases a with
  | inl a => exact hA a (Sum.inl.inj h)
  | inr dt =>
    obtain ⟨d,t⟩ := dt
    by_cases ht0 : t=0
    · simp [actRep, normal, ht0, hf] at h
      exact hA _ h
    by_cases ht1 : t=1
    · simp [actRep, normal, ht1, hc] at h
      exact hA _ h
    · simp [actRep, normal, ht0, ht1] at h
      exact hD _ h

/-- Any map out of the cylinder supplies a homotopy on the attaching maps. -/
def restrictionHomotopy (g : C(Cylinder f c,T)) : (g.comp (left f c)).comp f |>.Homotopy
    ((g.comp (left f c)).comp c) where
  toFun p := g (middle f c (p.2,p.1))
  continuous_toFun := g.continuous.comp ((middle f c).continuous.comp continuous_swap)
  map_zero_left d := by simp
  map_one_left d := by simp

theorem restrictionHomotopy_equivariant (τT : T→T) (g : C(Cylinder f c,T))
    (hg : ∀ p, g (act f c τA τD hf hc p) = τT (g p))
    (t : I) (d : D) :
    restrictionHomotopy f c g (t,τD d) = τT (restrictionHomotopy f c g (t,d)) := by
  change g (middle f c (τD d,t)) = τT (g (middle f c (d,t)))
  rw [← act_middle f c τA τD hf hc d t, hg]

section Product

variable [LocallyCompactSpace X]
variable (g : C(A×X,T)) (h : C((D×I)×X,T))
variable (h0 : ∀ d x, h ((d,0),x) = g (f d,x))
variable (h1 : ∀ d x, h ((d,1),x) = g (c d,x))

/-- The map from `A ⊕ (D × I)` to `C(X, T)` given by the curried maps `g` and `h`. -/
def curriedRep : C(A ⊕ (D×I), C(X,T)) :=
  ⟨Sum.elim (ContinuousMap.curry g) (ContinuousMap.curry h),
    (ContinuousMap.curry g).continuous.sumElim (ContinuousMap.curry h).continuous⟩

omit [LocallyCompactSpace X] in
include h0 h1 in
theorem curriedRep_rel (a b : A ⊕ (D×I)) (hr : CylinderRel f c a b) :
    curriedRep g h a = curriedRep g h b := by
  ext x
  cases hr with
  | zero d => exact h0 d x
  | one d => exact h1 d x

/-- The map from the double mapping cylinder to `C(X, T)` induced by `curriedRep`. -/
def curried : C(Cylinder f c,C(X,T)) :=
  ⟨Quot.lift (curriedRep g h) (curriedRep_rel f c g h h0 h1),
    continuous_quot_lift _ (curriedRep g h).continuous⟩

/-- The map from the product of the double mapping cylinder with `X` to `T` given by `g` and the
homotopy `h`. -/
def productMap : C(Cylinder f c × X,T) :=
  ContinuousMap.uncurry (curried f c g h h0 h1)

@[simp] theorem productMap_left (a : A) (x : X) :
    productMap f c g h h0 h1 (left f c a,x) = g (a,x) := rfl

@[simp] theorem productMap_middle (d : D) (t : I) (x : X) :
    productMap f c g h h0 h1 (middle f c (d,t),x) = h ((d,t),x) := rfl

theorem productMap_equivariant (τX : X→X) (τT : T→T)
    (hg : ∀ a x, g (τA a,τX x) = τT (g (a,x)))
    (hh : ∀ d t x, h ((τD d,t),τX x) = τT (h ((d,t),x)))
    (p : Cylinder f c) (x : X) :
    productMap f c g h h0 h1 (act f c τA τD hf hc p,τX x) =
      τT (productMap f c g h h0 h1 (p,x)) := by
  refine Quot.inductionOn p ?_
  intro a
  cases a with
  | inl a => exact hg a x
  | inr dt => exact hh dt.1 dt.2 x

end Product

instance [CompactSpace A] [CompactSpace D] :
    CompactSpace (Cylinder f c) := by
  constructor
  have H := isCompact_univ.image (continuous_q f c)
  rw [Set.image_univ] at H
  have eq : Set.range (q f c) = Set.univ := Set.range_eq_univ.mpr
    (fun p => Quot.inductionOn p fun a => ⟨a,rfl⟩)
  rwa [eq] at H

end Cylinder
end TopComb.Hedetniemi
