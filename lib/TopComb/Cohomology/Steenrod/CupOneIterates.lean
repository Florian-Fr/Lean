module

public import TopComb.Cohomology.Steenrod.CupOneEvaluation
public import TopComb.Cohomology.Projective.ModTwoPowers
import all TopComb.Cohomology.Steenrod.CupOneEvaluation
import all TopComb.Cohomology.Generated
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.LieGroups.UnitaryRankDetection
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Steenrod.CupOneSquares

public section

/-!
# Iterated cup-1 squares

The natural operations from degree three through the dyadic degrees.
Along a cylinder their values are detected by the corresponding powers of
one degree-two endpoint class on projective space.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CupOneIterates.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory MonoidalCategory Postnikov TauCeti ContinuousMap
open scoped unitInterval
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem mul_assoc_map : multiplication F ▷ M ≫ multiplication F =
    (α_ M M M).hom ≫ M ◁ multiplication F ≫ multiplication F := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro a b c
  exact mul_assoc a b c

private theorem cup_cast_right {p q t m : ℕ} (e : q=t) (h : p+t=m) (a : Class X F p) (b : Class X F q) :
    cup (multiplication F) h a (cast (congrArg (fun k => ↥(Class X F k)) e) b) =
      cup (multiplication F) (by omega) a b := by subst t; rfl

private theorem mul_powers {r : ℕ} (x : Class X F r) (i j : ℕ) :
    cup (multiplication F) (show r*(i+1)+r*(j+1)=r*(i+j+1+1) by ring)
      (posPower x i) (posPower x j) = posPower x (i+j+1) := by
  induction j with
  | zero =>
    change cup _ _ _ (cast (congrArg (fun k => ↥(Class X F k)) (mul_one r).symm) x) = _
    rw [cup_cast_right (mul_one r).symm]; rfl
  | succ j ih =>
    change cup _ _ _ (cup _ _ (posPower x j) x) = cup _ _ (posPower x (i+j+1)) x
    rw [←ih]
    exact ((_root_.TopCat.of X).singularCup_assoc_tensorUnit ℤ mul_assoc_map _ _ _ _ _ _ _).symm

/-- Degree of the endpoint after successive ordinary squares. -/
def weight : ℕ → ℕ
  | 0 => 2
  | a+1 => 2*weight a

theorem weight_eq (a : ℕ) : weight a = 2*2^a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [weight,ih,pow_succ]; ring

/-- Apply the cup-one squares in degrees 2, 4, 8, and so on. -/
def operation : (a : ℕ) → DegreeThreeOperation (weight a+1)
  | 0 => ⟨fun _ _ x => x,fun _ _ => rfl⟩
  | a+1 => ⟨fun Z _ x => square (weight a) ((operation a).eval Z x),fun f x => by
      exact (square_natural f (weight a) _).trans (congrArg (square _) ((operation a).natural f x))⟩

def iterCochain (b : Co Y 3) : (a : ℕ) → Co Y (weight a+1)
  | 0 => b
  | a+1 => cupOne _ (iterCochain b a) (iterCochain b a)

theorem iter_closed (b : Co Y 3) (hb : d b=0) : ∀ a, d (iterCochain b a)=0
  | 0 => hb
  | a+1 => closed_square _ (iter_closed b hb a)

theorem operation_classOf (b : Co Y 3) (hb : d b=0) (a : ℕ) :
    (operation a).eval Y (classOf b hb) = classOf (iterCochain b a) (iter_closed b hb a) := by
  induction a with
  | zero => rfl
  | succ a ih => change square _ _ = _; rw [ih,square_classOf]; rfl

variable {f : C(I × X,Y)} {b : Co Y 3}

/-- The successive cylinder primitives for the successive cup-one squares. -/
def CylinderPrimitive.iter (v : CylinderPrimitive (p := 2) f b) : (a : ℕ) → CylinderPrimitive f (iterCochain b a)
  | 0 => v
  | a+1 => (CylinderPrimitive.iter v a).next

private def IsPower (x : Class X F 2) (j : ℕ) {k : ℕ} (u : Class X F k) : Prop :=
  ∃ e : 2*(j+1)=k, cast (congrArg (fun m => ↥(Class X F m)) e) (posPower x j) = u

private theorem IsPower.sq {x : Class X F 2} {j k n : ℕ} {u : Class X F k} (hu : IsPower x j u)
    (hn : k+k=n) : IsPower x (j+j+1) (cup (multiplication F) hn u u) := by
  rcases hu with ⟨rfl,rfl⟩
  have he : n = 2*(j+j+1+1) := by omega
  revert hn
  rw [he]
  intro hn
  exact ⟨rfl,(mul_powers x j j).symm⟩

private theorem endpoint_power (v : CylinderPrimitive (p := 2) f b) (a : ℕ) :
    IsPower v.endpoint (2^a-1) (CylinderPrimitive.iter v a).endpoint := by
  induction a with
  | zero => exact ⟨rfl,rfl⟩
  | succ a ih =>
    have hp : 0<2^a := pow_pos (by decide) _
    have he : 2^(a+1)-1=(2^a-1)+(2^a-1)+1 := by rw [pow_succ]; omega
    rw [he]
    change IsPower _ _ (CylinderPrimitive.iter v a).next.endpoint
    rw [CylinderPrimitive.endpoint_next]
    exact ih.sq _

/-- If the degree-three cocycle has nonzero endpoint on complex projective
space, every dyadic iterate through its complex dimension detects the target. -/
theorem projective_detection {m : ℕ} {f : C(I × ComplexLines (m+1),Y)} (loop : f.comp (edge _ 0)=f.comp (edge _ 1))
    {b : Co Y 3} (hb : d b=0) (v : CylinderPrimitive (p := 2) f b) (hv : v.endpoint ≠ 0)
    (a : ℕ) (ha : 2^a≤m) : (operation a).eval Y (classOf b hb) ≠ 0 := by
  rw [operation_classOf]
  apply (CylinderPrimitive.iter v a).detects loop
  obtain ⟨h,hh⟩ := endpoint_power v a
  rw [←hh]
  have hp : 0<2^a := pow_pos (by decide) _
  have nz := projective_mod_two_powers v.endpoint hv (2^a-1) (by omega)
  exact (show ∀ {s t : ℕ} (e : s=t) (x : Class (ComplexLines (m+1)) F s), x ≠ 0 →
    cast (congrArg (fun k => ↥(Class (ComplexLines (m+1)) F k)) e) x ≠ 0 from
    fun e => by cases e; exact fun _ hx => hx) h _ nz

end TopComb.Geometry.CupOne
