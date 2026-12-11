module

public import TopComb.Cohomology.Steenrod.CylinderTransgression
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Steenrod.CupOneEvaluation

public section

/-!
# The winding cocycle of the circle

The mod-two circle cocycle dual to the standard counterclockwise loop.
A primitive of its pullback along that loop changes by one between the
endpoints of the interval.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CircleWindingCochain.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory HomologicalComplex TauCeti HurewiczOne Postnikov ContinuousMap
open scoped unitInterval
attribute [local instance 1500] ModuleCat.instLinear

/-- A mod-two cocycle takes the value one on the once-around loop. -/
theorem exists_circle_winding : ∃ c : Co Circle 1, d c=0 ∧ c (pathChain ℤ Circle.expLoop.toContinuousMap)=1 := by
  let X := _root_.TopCat.of Circle
  let h := hurewiczHomologyAddEquiv (X := X) (1 : Circle)
  let g := Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv 1).toMonoidHom
  let l := (Int.castAddHom F).comp (g.toAdditiveLeft.comp h.symm.toAddMonoidHom)
  let φ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj integers).obj X ⟶ M := ModuleCat.ofHom {
    toFun := l
    map_add' := l.map_add
    map_smul' := fun z v => map_intCast_smul l ℤ ℤ z v }
  let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have hg : φ (h (Additive.ofMul (Group.Abelianization.of γ))) = 1 := by
    change (((g (h.symm (h (Additive.ofMul (Group.Abelianization.of γ)))).toMul).toAdd : ℤ) : F) = 1
    rw [h.symm_apply_apply]
    change (((g (Group.Abelianization.of γ)).toAdd : ℤ) : F) = 1
    rw [show g (Group.Abelianization.of γ) = _ from Group.Abelianization.lift_apply_of _ _,
      show (Circle.fundamentalGroupMulEquiv 1).toMonoidHom γ = Multiplicative.ofAdd 1 from Circle.fundamentalGroupMulEquiv_expLoop]
    decide
  obtain ⟨x,hx⟩ := X.singularKronecker_surjective integers M 1 φ
  obtain ⟨a,ha⟩ := (cochains Circle).moduleCat_homologyπ_surjective 1 x
  let K := (singularChains ℤ).obj X
  let z := K.moduleCatCyclesMk (pathChain ℤ Circle.expLoop.toContinuousMap) 0 (by simp)
    (by rw [singularChains_d_pathChain]; simp)
  have hz : K.iCycles 1 z = pathChain ℤ Circle.expLoop.toContinuousMap := iCycles_moduleCatCyclesMk ..
  have hc : h (Additive.ofMul (Group.Abelianization.of γ)) = K.homologyπ 1 z :=
    (hurewiczHomologyAddEquiv_ofMul_of_mk (X := _root_.TopCat.of Circle) Circle.expLoop).trans (H₁AddEquivHomology_loopClass (X := X) Circle.expLoop z hz)
  have he := ConcreteCategory.congr_hom (X.singularKronecker_homologyπ ℤ 1 a) z
  change X.singularKronecker ℤ 1 ((cochains Circle).homologyπ 1 a) (K.homologyπ 1 z) = (val a) (K.iCycles 1 z) at he
  rw [ha,hx,←hc,hg,hz] at he
  exact ⟨val a,d_val a,he.symm⟩

/-- On the interval a primitive of the pullback has endpoint difference one. -/
theorem circle_primitive : ∃ (c : Co Circle 1) (_ : d c=0) (u : Co I 0),
    d u = restrict Circle.expLoop.toContinuousMap c ∧ u (pointChain ℤ (1:I)) - u (pointChain ℤ (0:I)) = 1 := by
  obtain ⟨c,hc,hval⟩ := exists_circle_winding
  let f := Circle.expLoop.toContinuousMap
  have closed : d (restrict f c)=0 := by rw [←restrict_d,hc]; exact Limits.comp_zero
  have : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have sub := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace integers ℤ M (_root_.TopCat.of I) (by decide : 1≠0))
  obtain ⟨u,hu⟩ := (classOf_eq_zero_iff _ closed).mp (sub.elim _ _)
  refine ⟨c,hc,u,hu,?_⟩
  let b := pathChain (X := _root_.TopCat.of I) ℤ (ContinuousMap.id I)
  have ev := ConcreteCategory.congr_hom hu b
  change u (((singularChains ℤ).obj (_root_.TopCat.of I)).d 1 0 b) =
    c ((((singularChains ℤ).map (_root_.TopCat.ofHom f)).f 1) b) at ev
  dsimp only [b] at ev
  rw [singularChains_d_pathChain,singularChains_map_f_pathChain] at ev
  exact (u.hom.map_sub (pointChain (X := _root_.TopCat.of I) ℤ (1:I)) (pointChain (X := _root_.TopCat.of I) ℤ (0:I))).symm.trans (ev.trans hval)

end TopComb.Geometry.CupOne
