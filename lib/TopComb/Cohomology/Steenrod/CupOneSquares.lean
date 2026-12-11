module

public import TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular

public section

/-!
# Squares with the cup-1 product

Squaring a degree-`p+1` mod-two cocycle with the cup-one product gives
the natural operation of degree `p`. The coboundary witness is kept explicit
so the same formula can be used on a family of paths.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CupOneSquares.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory HomologicalComplex MonoidalCategory Postnikov TauCeti
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cochain primitive for the cup-one square of a coboundary. -/
def primitive {p : ℕ} (v : Co X p) : Co X (2*p) :=
  cupOne (2*p) v (d v) + product (2*p) v v

theorem d_primitive {p : ℕ} (v : Co X p) :
    d (primitive v) = cupOne (2*p+1) (d v) (d v) := by
  unfold primitive
  rw [show ∀ a b : Co X (2*p), d (a+b) = d a + d b from fun _ _ => Preadditive.comp_add ..,
    d_cupOne,d_product,d_d,cupOne_zero_right,add_zero]
  have reorder {G : Type} [AddCommGroup G] (a b c : G) :
      a+b+c+(b+a)=c+(a+a)+(b+b) := by abel
  rw [reorder,twice,twice,add_zero,add_zero]

theorem closed_square {p : ℕ} (a : Co X (p+1)) (ha : d a=0) :
    d (cupOne (2*p+1) a a) = 0 := by
  rw [d_cupOne,ha,cupOne_zero_left,cupOne_zero_right,twice,add_zero,add_zero]

/-- Changing a cocycle by a coboundary changes its cup-one square by a
coboundary, with a primitive expressed entirely in the original cochains. -/
theorem change_square {p : ℕ} (a : Co X (p+1)) (ha : d a = 0) (v : Co X p) :
    d (cupOne (2*p) a v + cupOne (2*p) v a + primitive v) =
      cupOne (2*p+1) (a + d v) (a + d v) - cupOne (2*p+1) a a := by
  rw [show ∀ b c : Co X (2*p), d (b+c) = d b + d c from fun _ _ => Preadditive.comp_add ..,
    show ∀ b c : Co X (2*p), d (b+c) = d b + d c from fun _ _ => Preadditive.comp_add ..,
    d_cupOne,d_cupOne,d_primitive,ha,cupOne_zero_left,cupOne_zero_right]
  simp only [cupOne_add_left,cupOne_add_right,add_zero]
  have reorder {G : Type} [AddCommGroup G] (u v b c z : G) :
      u+v+b+(v+u+c)+z = b+c+z+(u+u)+(v+v) := by abel
  rw [reorder,twice,twice,add_zero,add_zero]
  abel

abbrev val {n : ℕ} (x : (cochains X).cycles n) : Co X n := (cochains X).iCycles n x
theorem d_val {n : ℕ} (x : (cochains X).cycles n) : d (val x) = 0 :=
  TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ _

/-- The class represented by a closed cochain. -/
def classOf {n : ℕ} (z : Co X n) (hz : d z=0) : Class X F n :=
  (cochains X).homologyπ n ((cochains X).moduleCatCyclesMk z (n+1) (by simp) hz)

theorem classOf_val {n : ℕ} (x : (cochains X).cycles n) :
    classOf (val x) (d_val x) = (cochains X).homologyπ n x := by
  unfold classOf
  congr 1
  apply (cochains X).moduleCat_iCycles_injective n
  exact iCycles_moduleCatCyclesMk ..

theorem pull_classOf (f : C(X,Y)) {n : ℕ} (z : Co Y n) (hz : d z=0) :
    pull f M n (classOf z hz) = classOf (restrict f z) (by
      unfold restrict d at *
      rw [← (SSet.chainComplexMap _ integers).comm_assoc,hz,Limits.comp_zero]) := by
  rw [classOf,Postnikov.pull,TopCat.singularCohomologyMap,
    TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply]
  unfold classOf
  congr 1
  apply (cochains X).moduleCat_iCycles_injective n
  rw [TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  erw [iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk]

private def squareOnCycles (p : ℕ) (a : (cochains X).cycles (p+1)) : Class X F (2*p+1) :=
  classOf (cupOne (2*p+1) (val a) (val a)) (closed_square _ (d_val a))

private theorem squareOnCycles_eq {p : ℕ} (a b : (cochains X).cycles (p+1))
    (e : (cochains X).homologyπ _ a = (cochains X).homologyπ _ b) :
    squareOnCycles p a = squareOnCycles p b := by
  obtain ⟨v,hv⟩ := ((cochains X).moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ p) a b).mp e
  change d v = val a - val b at hv
  have eq : val b + d v = val a := by rw [hv]; abel
  unfold squareOnCycles classOf
  apply ((cochains X).moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ (2*p)) _ _).mpr
  refine ⟨cupOne (2*p) (val b) v + cupOne (2*p) v (val b) + primitive v,?_⟩
  erw [iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk]
  exact (change_square (val b) (d_val b) v).trans (by rw [eq]; rfl)

/-- The cup-one square `Sq^p : H^{p+1}(X; F₂) → H^{2p+1}(X; F₂)`. -/
def square (p : ℕ) (x : Class X F (p+1)) : Class X F (2*p+1) :=
  squareOnCycles p (((cochains X).moduleCat_homologyπ_surjective _ x).choose)

theorem square_classOf {p : ℕ} (a : Co X (p+1)) (ha : d a=0) :
    square p (classOf a ha) = classOf (cupOne (2*p+1) a a) (closed_square a ha) := by
  let z := (cochains X).moduleCatCyclesMk a (p+2) (by simp) ha
  have h := squareOnCycles_eq _ z (((cochains X).moduleCat_homologyπ_surjective _ (classOf a ha)).choose_spec)
  refine h.trans ?_
  have vz : val z = a := iCycles_moduleCatCyclesMk ..
  simp only [squareOnCycles,vz]

theorem square_natural (f : C(X,Y)) (p : ℕ) (x : Class Y F (p+1)) :
    pull f M (2*p+1) (square p x) = square p (pull f M (p+1) x) := by
  obtain ⟨a,rfl⟩ := (cochains Y).moduleCat_homologyπ_surjective _ x
  rw [←classOf_val a,square_classOf,pull_classOf,pull_classOf,square_classOf]
  congr 1
  exact cupOne_natural ..

end TopComb.Geometry.CupOne
