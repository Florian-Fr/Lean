module

public import TopComb.Cohomology.LieGroups.BottClass
public import TopComb.Cohomology.LieGroups.BottDetection
public import TopComb.Cohomology.Steenrod.CircleProduct
import all TopComb.Cohomology.Steenrod.CupOneIterates
import all TopComb.Cohomology.Steenrod.CupOneSquares
import all TopComb.Cohomology.LieGroups.BottDetection
import all TopComb.Cohomology.LieGroups.UnitaryRankDetection
import all TopComb.Cohomology.Steenrod.CircleProduct
import all TopComb.Cohomology.LieGroups.LineRotationBlocks
public import TopComb.Cohomology.Flags.LineCut
public import TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.Integral.CoefficientChange
public import TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.LieGroups.LineRotationBlocks
public import TopComb.Cohomology.LieGroups.UnitaryRankDetection
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Projective.ModTwoPowers
public import TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Steenrod.CupOneEvaluation
public import TopComb.Cohomology.Steenrod.CupOneIterates
public import TopComb.Cohomology.Steenrod.CupOneSquares
public import TopComb.Cohomology.Steenrod.CylinderTransgression

public section

/-!
# The mod-2 Bott calculation and cup-1 squares

The mod-two Bott calculation on CP¹ (for the unitary vertex estimates of [2609.10402]).
The generator of H³(U(2)) pulls back to the circle generator times the
hyperplane class. Its dyadic cup-one iterates detect all unitary and special
unitary ranks, using only singular cochains and finite-dimensional geometry.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryVertices.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory HomologicalComplex TauCeti ContinuousMap Postnikov CupOne LineRotation
open scoped unitInterval
attribute [local instance 1500] ModuleCat.instLinear

/-- The Bott transgression of the degree-three unitary generator is the
nonzero degree-two class on the projective line. -/
theorem unitary_bott_bottom : BottomDetection := by
  obtain ⟨x,hx⟩ := bott_pull_nonzero
  obtain ⟨c,hc,w,hw⟩ := exists_primitive _ (cylinder_start 2) (cylinder_loop 2) x
  obtain ⟨a,ha⟩ := euclidean_line_generators 1
  let u : Class (ComplexLines 2) F 2 := IntegralCup.changeCoeff (integralCastCoeff F) 2 a
  have hu : u≠0 := reduction_of_generator _ (ha 0 (by decide))
  obtain ⟨r,hr⟩ := (cochains (ComplexLines 2)).moduleCat_homologyπ_surjective 2 u
  obtain ⟨b,hb,v,hv⟩ := circle_product_primitive (val r) (d_val r)
  have hv' : v.endpoint≠0 := by rw [hv,classOf_val,hr]; exact hu
  have hb' := v.detects (circleFamily_loop _) hb hv'
  have comm : (cylinder 2).comp ((ContinuousMap.id I).prodMap (ContinuousMap.id (ComplexLines 2))) =
      (bott 2).comp (circleFamily _) := by
    ext t : 1
    change bott 2 (Circle.exp (2*Real.pi*(t.1:ℝ)),t.2) = bott 2 (Circle.expLoop t.1,t.2)
    rw [Circle.expLoop_apply]
  let w' := w.along (ContinuousMap.id _) (bott 2) comm
  have hc' : d (restrict (bott 2) c)=0 := by rw [←restrict_d,hc]; exact Limits.comp_zero
  have he : classOf (restrict (bott 2) c) hc' = classOf b hb := by
    apply bott_product_unique _ _ _ hb'
    rw [←pull_classOf _ c hc,hw]; exact hx
  have hend := CylinderPrimitive.endpoint_congr (circleFamily_loop _) hc' hb w' v he
  refine ⟨c,hc,w,fun hz => hv' ?_⟩
  rw [←hend,CylinderPrimitive.endpoint_along,hz,map_zero]

/-- In every rank with 2^a < n the composite Sq^(2^a) ... Sq² applied
to degree three is nonzero on both U(n) and SU(n). The case a=0 is the identity. -/
theorem unitary_dyadic_operations {n : ℕ} (a : ℕ) (ha : 2^a<n) :
    (operation a).Detected (Unitary n) ∧ (operation a).Detected (SU n) := by
  have h := unitary_detection_of_bottom unitary_bott_bottom a ha
  exact ⟨h,((operation a).unitary_iff_special (n := n) (Nat.zero_lt_of_lt ha)).mp h⟩

/-- The first nontrivial square detects the degree-five class of SU(3). -/
theorem special_unitary_three_sq_two : ∃ x : Class (SU 3) F 3, square 2 x ≠ 0 :=
  (unitary_dyadic_operations (n := 3) 1 (by decide)).2

private theorem operation_zero (a : ℕ) (X : Type) [TopologicalSpace X] : (operation a).eval X 0=0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change square _ ((operation a).eval X 0)=0
    rw [ih,←classOf_zero X (CupOne.weight a+1),square_classOf]
    simp only [cupOne_zero_left,classOf_zero]

private theorem all_generators {X : Type} [TopologicalSpace X] {a : ℕ}
    (id : Nonempty (Class X F 3 ≃ₗ[ℤ] M)) (h : (operation a).Detected X)
    (x : Class X F 3) (hx : x≠0) : (operation a).eval X x≠0 := by
  obtain ⟨y,hy⟩ := h
  have hy' : y≠0 := by rintro rfl; exact hy (operation_zero a X)
  obtain ⟨e⟩ := id
  have eq : x=y := e.injective ((show ∀ u v : F, u≠0 → v≠0 → u=v by decide) _ _
    ((map_ne_zero_iff e e.injective).mpr hx) ((map_ne_zero_iff e e.injective).mpr hy'))
  exact eq ▸ hy

/-- Each indicated iterate is nonzero on the unique nonzero mod-two
degree-three generator of either unitary group. -/
theorem unitary_generator_squares {n : ℕ} (a : ℕ) (ha : 2^a<n) :
    (∀ x : Class (Unitary n) F 3, x≠0 → (operation a).eval _ x ≠ 0) ∧
    (∀ x : Class (SU n) F 3, x≠0 → (operation a).eval _ x ≠ 0) := by
  have hn : 2≤n := by have := pow_pos (by decide : 0<2) a; omega
  have h := unitary_dyadic_operations a ha
  exact ⟨all_generators (unitary_degree_three n hn M) h.1,all_generators (special_unitary_degree_three n hn M) h.2⟩

end TopComb.Geometry
