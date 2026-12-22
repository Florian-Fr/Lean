module

public import TopComb.Cohomology.QuaternionEvaluation
public import TopComb.Cohomology.BorelGradedSpecialization

/-!
# The grading modulo four after specialization

Projection onto each residue class of the cohomological degree respects
the balancing relations, because evaluation vanishes off degree zero
modulo four. The specialization isomorphism intertwines these projections.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped DirectSum

namespace TopComb.QuaternionAction.Specialization

open Volovikov.Periodicity (Fp)
open BorelCyclicDegrees (H TotalOrdinary inclOrdinary gradedEquiv)

variable (G : Type) [Group G] {t : DegreeFour G} (η : Evaluation G t)
  (X : Type) [TopologicalSpace X] [MulAction G X]

def gradeCoeff (d : ZMod 4) (i : ℕ) : ZMod 2 := if (i : ZMod 4) = d then 1 else 0

theorem grade_balance {a b c : ℕ} (h : a + b = c) (d : ZMod 4) (u : Coh G a)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    gradeCoeff d c • (η.value a u • v) = η.value a u • (gradeCoeff d b • v) := by
  by_cases hdiv : 4 ∣ a
  · have hh : (c : ZMod 4) = b := by
      rw [← h,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr hdiv,zero_add]
    unfold gradeCoeff
    rw [hh,smul_comm]
  · rw [η.off hdiv,zero_smul,smul_zero,zero_smul]

/-- Projection onto one residue class of ordinary total cohomology. -/
def ordinaryGrade (d : ZMod 4) : TotalOrdinary 2 X →ₗ[ZMod 2] TotalOrdinary 2 X :=
  DirectSum.toModule _ _ _ fun i => gradeCoeff d i • inclOrdinary 2 X i

omit [MulAction G X] in
theorem ordinaryGrade_apply (d : ZMod 4) (i : ℕ) (x : H 2 (TopCat.of X) i) :
    ordinaryGrade X d (inclOrdinary 2 X i x) = gradeCoeff d i • inclOrdinary 2 X i x := by
  rw [ordinaryGrade, inclOrdinary, DirectSum.toModule_lof, LinearMap.smul_apply]

/-- Projection onto one residue class in the specialized tensor product. -/
def specializedGrade (d : ZMod 4) : Specialized G η X →ₗ[ZMod 2] Specialized G η X :=
  liftSpecialized G η X (fun i => gradeCoeff d i • specialize G η X i) (by
    intro a b c h u x
    rw [LinearMap.smul_apply, specialize_action, LinearMap.smul_apply, grade_balance G η h])

theorem specializedGrade_apply (d : ZMod 4) (i : ℕ) (x : H 2 (Base G X) i) :
    specializedGrade G η X d (specialize G η X i x) =
      gradeCoeff d i • specialize G η X i x := by
  rw [specializedGrade,liftSpecialized_apply,LinearMap.smul_apply]

theorem restrict_graded (A : SubMulAction G X) (d : ZMod 4) :
    (restrictSpecialized G η X A).comp (specializedGrade G η X d) =
      (specializedGrade G η A d).comp (restrictSpecialized G η X A) := by
  refine specialized_ext G η X fun i z => ?_
  rw [LinearMap.comp_apply,specializedGrade_apply,map_smul,restrictSpecialized_apply,
    LinearMap.comp_apply,restrictSpecialized_apply,specializedGrade_apply]

variable [ContinuousConstSMul G X]

theorem evaluate_graded (l : FiberLift G X) (d : ZMod 4) :
    (evaluate G η l).comp (specializedGrade G η X d) =
      (ordinaryGrade X d).comp (evaluate G η l) := by
  refine specialized_ext G η X fun i z => ?_
  have h : ((evaluate G η l).comp (specializedGrade G η X d)).comp (specialize G η X i) =
      ((ordinaryGrade X d).comp (evaluate G η l)).comp (specialize G η X i) := by
    refine lift_ext G l fun a b hab x y => ?_
    simp only [LinearMap.comp_apply,specializedGrade_apply,evaluate_apply,map_smul,ordinaryGrade_apply]
    exact grade_balance G η hab d x _
  exact LinearMap.congr_fun h z

variable [Finite G] [T2Space X] [ParacompactSpace X] {k : ℕ} (e : G ≃* QuaternionGroup (2^(k+1)))
  (hfin : Cech.Finitistic X) (htaut : IsBorelTaut (Fp 2) (fixedSpace e X))
  (L : FiberLift G (fixedSpace e X))

/-- The absolute isomorphism of III(4.34) in each degree modulo four. -/
def gradedFixedEquiv (d : ZMod 4) :
    LinearMap.range (specializedGrade G η X d) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryGrade (fixedSpace e X) d) :=
  gradedEquiv (fixedEquiv G η X e hfin htaut L) _ _ (by
    change ((evaluate G η L).comp (restrictSpecialized G η X (fixedSpace e X))).comp _ =
      (ordinaryGrade _ d).comp ((evaluate G η L).comp (restrictSpecialized G η X (fixedSpace e X)))
    rw [LinearMap.comp_assoc,restrict_graded,← LinearMap.comp_assoc,evaluate_graded,LinearMap.comp_assoc])

end TopComb.QuaternionAction.Specialization
