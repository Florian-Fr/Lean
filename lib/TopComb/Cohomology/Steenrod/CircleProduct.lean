module

public import TopComb.Cohomology.Steenrod.CircleWinding
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import all TopComb.Cohomology.Steenrod.CupOne
import all TopComb.Cohomology.Steenrod.CupOneEvaluation
import all TopComb.Cohomology.Steenrod.CylinderTransgression
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Steenrod.CupOneSquares

public section

/-!
# Transgression of circle products

The circle generator times a cocycle on the parameter space transgresses
to that cocycle when the circle is traversed once.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CircleProductTransgression.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory MonoidalCategory TauCeti Postnikov ContinuousMap
open scoped unitInterval Simplicial
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev sing (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (_root_.TopCat.of X)
private abbrev unitScalar (z : F) : integers ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F z)
private abbrev K₀ (X : Type) [TopologicalSpace X] (z : F) : Co X 0 := (sing X).constCochain (unitScalar z)

private theorem point_eval (z : F) (x : X) : K₀ X z (pointChain ℤ x)=z := by
  change (K₀ X z) ((sing X).ιChainComplex (R := integers) (_root_.TopCat.toSSetObj₀Equiv.symm x) 1) = z
  rw [←ModuleCat.comp_apply,SSet.ιChainComplex_constCochain]
  exact LinearMap.toSpanSingleton_apply_one ℤ F z

private theorem const_res (y : Y) (u : Co Y 0) :
    restrict (ContinuousMap.const X y) u=K₀ X (u (pointChain ℤ y)) := by
  apply (cochainValuesEquiv ℤ M (sing X) 0).injective
  funext s
  obtain ⟨x,rfl⟩ := (_root_.TopCat.toSSetObj₀Equiv (X := _root_.TopCat.of X)).symm.surjective s
  rw [cochainValuesEquiv_chainComplexMap,TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]
  simp only [cochainValuesEquiv_apply]
  exact (point_eval (X := X) _ x).symm

private theorem restrict_zero (f : C(X,Y)) (k : ℕ) : restrict f (0 : Co Y k)=0 := Limits.comp_zero

private theorem const_zero : K₀ X 0=0 := by
  apply (cochainValuesEquiv ℤ M (sing X) 0).injective
  funext s
  obtain ⟨x,rfl⟩ := (_root_.TopCat.toSSetObj₀Equiv (X := _root_.TopCat.of X)).symm.surjective s
  simp only [cochainValuesEquiv_apply]
  exact point_eval (X := X) 0 x

private theorem product_one {n : ℕ} (a : Co X n) : product n (K₀ X 1) a=a := by
  have hμ : (unitScalar 1) ▷ M ≫ multiplication F = (λ_ M).hom := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r z
    change (r • (1:F))*z=r • z
    simp [zsmul_eq_mul]
  have h := (_root_.TopCat.of X).cupCochain_constCochain_left (k := ℤ) (η := unitScalar 1)
    (u := (λ_ integers).inv) rfl hμ (zero_add n) a
  rw [TauCeti.ChainComplex.cupCochain_apply] at h
  exact h

/-- The once-around family in the product of a circle and a parameter space. -/
def circleFamily (X : Type) [TopologicalSpace X] : C(I × X,Circle × X) :=
  Circle.expLoop.toContinuousMap.prodMap (ContinuousMap.id X)

theorem circleFamily_loop (X : Type) [TopologicalSpace X] :
    (circleFamily X).comp (edge X 0) = (circleFamily X).comp (edge X 1) := by
  ext x : 1; change (Circle.expLoop 0,x)=(Circle.expLoop 1,x); rw [Path.source,Path.target]

/-- A cocycle representing the external product with the circle generator
has normalized endpoint the original class. -/
theorem circle_product_primitive {n : ℕ} (a : Co X n) (ha : d a=0) :
    ∃ (b : Co (Circle × X) (n+1)) (_ : d b=0) (v : CylinderPrimitive (circleFamily X) b),
      v.endpoint = classOf a ha := by
  obtain ⟨c,hc,u,du,hu⟩ := circle_primitive
  let u' := u - K₀ I (u (pointChain ℤ (0:I)))
  have du' : d u' = restrict Circle.expLoop.toContinuousMap c := by
    rw [show d u' = _ from Preadditive.comp_sub ..,SSet.d_comp_constCochain,sub_zero]
    exact du
  have end0 : u' (pointChain ℤ (0:I))=0 := by
    change u _ - K₀ I _ _=0; rw [point_eval,sub_self]
  have end1 : u' (pointChain ℤ (1:I))=1 := by
    change u _ - K₀ I _ _=1; rw [point_eval]; exact hu
  let b := product (n+1) (restrict (ContinuousMap.fst : C(Circle × X,Circle)) c) (restrict ContinuousMap.snd a)
  let w := product n (restrict (ContinuousMap.fst : C(I × X,I)) u') (restrict ContinuousMap.snd a)
  have hb : d b=0 := by
    rw [show d b = _ from d_product ..,←restrict_d,←restrict_d,hc,ha,restrict_zero,restrict_zero,
      product_zero_left,product_zero_right,add_zero]
  have dw : d w=restrict (circleFamily X) b := by
    rw [show d w = _ from d_product ..,←restrict_d,du',←restrict_d,ha,restrict_zero,product_zero_right,add_zero,
      product_natural,←restrict_comp,←restrict_comp,←restrict_comp]
    rfl
  have ev (t : I) : restrict (edge X t) w = product n (K₀ X (u' (pointChain ℤ t))) a := by
    rw [show restrict (edge X t) w = _ from product_natural ..,←restrict_comp,←restrict_comp]
    change product _ (restrict (ContinuousMap.const X t) u') (restrict (ContinuousMap.id X) a)=_
    rw [const_res]; simp [restrict]
  have hstart : restrict (edge X 0) w=0 := by rw [ev,end0,const_zero,product_zero_left]
  have hend : restrict (edge X 1) w=a := by rw [ev,end1,product_one]
  refine ⟨b,hb,⟨w,dw,hstart,hend ▸ ha⟩,?_⟩
  unfold CylinderPrimitive.endpoint
  simp only [hend]

end TopComb.Geometry.CupOne
