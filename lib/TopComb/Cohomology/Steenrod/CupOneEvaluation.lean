module

public import TopComb.Cohomology.Steenrod.CupOneSquares
import all TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular
import all TopComb.Cohomology.Steenrod.CupOneSquares

public section

/-!
# Transgression along families of loops

Transgression along a family of loops. A primitive on the cylinder that
vanishes at its initial end gives a class at the other end. Applying the
cup-one square upstairs squares this endpoint class by the ordinary cup
product. A nonzero endpoint detects a nonzero class upstairs.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CupOneEvaluation.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory MonoidalCategory HomologicalComplex TauCeti Postnikov ContinuousMap
open scoped unitInterval
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem restrict_d (f : C(X,Y)) {p : ℕ} (a : Co Y p) : restrict f (d a) = d (restrict f a) := by
  exact (SSet.chainComplexMap _ integers).comm_assoc _ _ a

theorem restrict_comp (f : C(X,Y)) (g : C(Y,Z)) {p : ℕ} (a : Co Z p) :
    restrict (g.comp f) a = restrict f (restrict g a) := by
  unfold restrict
  rw [SSet.chainComplexMap_f_comp_assoc,←Functor.map_comp]
  rfl

theorem classOf_add {n : ℕ} (a b : Co X n) (ha : d a=0) (hb : d b=0) :
    classOf (a+b) (by unfold d at *; rw [Preadditive.comp_add,ha,hb,add_zero]) = classOf a ha + classOf b hb := by
  unfold classOf
  rw [←map_add]
  congr 1
  apply (cochains X).moduleCat_iCycles_injective n
  rw [map_add]
  erw [iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk]
  rfl

theorem classOf_zero (X : Type) [TopologicalSpace X] (n : ℕ) :
    classOf (0 : Co X n) (Limits.comp_zero) = 0 := by
  unfold classOf
  rw [←map_zero ((cochains X).homologyπ n).hom]
  congr 1
  apply (cochains X).moduleCat_iCycles_injective n
  erw [iCycles_moduleCatCyclesMk,map_zero]
  rfl

theorem classOf_eq_zero_iff {p : ℕ} (a : Co X (p+1)) (ha : d a=0) :
    classOf a ha = 0 ↔ ∃ v : Co X p, d v = a := by
  unfold classOf
  rw [(cochains X).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ p)]
  apply exists_congr
  intro v
  rw [←((cochains X).moduleCat_iCycles_injective (p+1)).eq_iff,moduleCat_iCycles_toCycles_apply]
  erw [iCycles_moduleCatCyclesMk]
  rfl

theorem classOf_product {p q n : ℕ} (h : p+q=n) (a : Co X p) (b : Co X q) (ha : d a=0) (hb : d b=0) :
    classOf (product n a b) (by rw [d_product,ha,hb,product_zero_left,product_zero_right,add_zero]) =
      cup (multiplication F) h (classOf a ha) (classOf b hb) := by
  unfold classOf cup
  erw [TopCat.singularCup_homologyπ]
  congr 1
  apply (cochains X).moduleCat_iCycles_injective n
  erw [TauCeti.ChainComplex.iCycles_cupCycles]
  erw [iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk]
  rw [TauCeti.ChainComplex.cupCochain_apply]
  rfl

/-- The inclusion at a time in a cylinder. -/
def edge (X : Type) [TopologicalSpace X] (t : I) : C(X,I × X) := ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩

private theorem ends_homotopic (X : Type) [TopologicalSpace X] : (edge X 0).Homotopic (edge X 1) :=
  ⟨⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩⟩

/-- A primitive for a cocycle along a family of loops, normalized to vanish
at the initial end of the cylinder. -/
structure CylinderPrimitive {p : ℕ} (f : C(I × X,Y)) (a : Co Y (p+1)) where
  cochain : Co (I × X) p
  differential : d cochain = restrict f a
  start : restrict (edge X 0) cochain = 0
  closedEnd : d (restrict (edge X 1) cochain) = 0

namespace CylinderPrimitive
variable {p : ℕ} {f : C(I × X,Y)} {a : Co Y (p+1)} (v : CylinderPrimitive f a)

/-- The endpoint class of the primitive. -/
def endpoint : Class X F p := classOf (restrict (edge X 1) v.cochain) v.closedEnd

/-- A coboundary has zero endpoint class along a closed family. -/
theorem detects (loop : f.comp (edge X 0) = f.comp (edge X 1)) (ha : d a=0) :
    v.endpoint ≠ 0 → classOf a ha ≠ 0 := by
  intro he hz
  obtain ⟨c,hc⟩ := (classOf_eq_zero_iff a ha).mp hz
  let w := v.cochain + restrict f c
  have hw : d w = 0 := by
    rw [show d w = d v.cochain + d (restrict f c) from Preadditive.comp_add ..,
      v.differential,←restrict_d,hc,twice]
  have eq := congrArg (fun g : H (I × X) M p ⟶ H X M p => g (classOf w hw))
    (pull_homotopic (ends_homotopic X) M p)
  simp only at eq
  rw [pull_classOf,pull_classOf] at eq
  have same : restrict (edge X 0) (restrict f c) = restrict (edge X 1) (restrict f c) := by
    rw [←restrict_comp,←restrict_comp,loop]
  have ev (t : I) : restrict (edge X t) w = restrict (edge X t) v.cochain + restrict (edge X t) (restrict f c) :=
    Preadditive.comp_add ..
  have cl : d (restrict (edge X 1) (restrict f c)) = 0 := by
    rw [←same,←restrict_d,←restrict_d,hc,←v.differential,restrict_d,v.start]
    exact Limits.comp_zero
  apply he
  unfold endpoint
  have eq' : classOf (restrict (edge X 1) (restrict f c)) cl =
      classOf (restrict (edge X 1) v.cochain) v.closedEnd + classOf (restrict (edge X 1) (restrict f c)) cl := by
    simpa only [ev,v.start,zero_add,same,classOf_add _ _ v.closedEnd cl] using eq
  exact add_right_cancel (eq'.symm.trans (zero_add _).symm)

private theorem restrict_primitive {W : Type} [TopologicalSpace W] (g : C(W,I × X)) (hg : d (restrict g v.cochain)=0) :
    restrict g (primitive v.cochain) = product (2*p) (restrict g v.cochain) (restrict g v.cochain) := by
  unfold primitive
  rw [show ∀ a b : Co (I × X) (2*p), restrict g (a+b) = restrict g a + restrict g b from
    fun _ _ => Preadditive.comp_add ..,cupOne_natural,product_natural,restrict_d,hg,cupOne_zero_right,zero_add]

/-- The primitive for the cup-one square restricts to the ordinary square at
the final end. -/
def next : CylinderPrimitive f (cupOne (2*p+1) a a) where
  cochain := primitive v.cochain
  differential := by rw [d_primitive,v.differential,cupOne_natural]
  start := by
    rw [v.restrict_primitive _ (by rw [v.start]; exact Limits.comp_zero),v.start,product_zero_left]
  closedEnd := by
    rw [v.restrict_primitive _ v.closedEnd,d_product,v.closedEnd,product_zero_left,product_zero_right,add_zero]

theorem endpoint_next : v.next.endpoint =
    cup (multiplication F) (show p+p=2*p by omega) v.endpoint v.endpoint := by
  unfold endpoint
  simp only [next,v.restrict_primitive _ v.closedEnd]
  exact
    (classOf_product (n := 2*p) (by omega) _ _ v.closedEnd v.closedEnd)

end CylinderPrimitive
end TopComb.Geometry.CupOne
