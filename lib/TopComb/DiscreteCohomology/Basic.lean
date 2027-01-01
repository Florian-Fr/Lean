module

public import TopComb.OperationStability.Operation
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# Singular cohomology of discrete spaces

Degree-zero classes are arbitrary functions, naturally under pullback.
Positive-degree classes vanish by additivity over the points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti TopComb.OperationStability

universe u

namespace TopComb.DiscreteCohomology

variable (k : Type u) [Field k]

theorem joined_eq {X : TopCat.{u}} [DiscreteTopology X] {x y : X} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  have hp : IsLocallyConstant p := (IsLocallyConstant.iff_continuous _).mpr p.continuous
  simpa using hp.apply_eq_of_preconnectedSpace 0 1

/-- Evaluation on points identifies zeroth cohomology with functions. -/
def zeroEquiv (X : TopCat.{u}) [DiscreteTopology X] : H k 0 X ≃ₗ[k] (X → k) :=
  LinearEquiv.ofBijective
    (LinearMap.pi (fun x : X => singularCohomologyZeroEval (k := k) x)) (by
      constructor
      · exact fun _ _ h => singularCohomologyZero_ext (fun x => congrFun h x)
      · intro f
        obtain ⟨z,hz⟩ := exists_singularCohomologyZeroEval_eq (X := X) f
          (fun _ _ h => congrArg f (joined_eq h))
        exact ⟨z,funext hz⟩)

/-- Pullback in degree zero is precomposition. -/
theorem zeroEquiv_pull {X Y : TopCat.{u}} [DiscreteTopology X] [DiscreteTopology Y]
    (f : X ⟶ Y) (z : H k 0 Y) (x : X) :
    zeroEquiv k X (pull k 0 f z) x = zeroEquiv k Y z (f x) :=
  singularCohomologyZeroEval_naturality f x z

/-- Every positive degree of a discrete space vanishes, for arbitrary cardinality. -/
theorem positive (X : TopCat.{u}) [DiscreteTopology X] {n : ℕ} (hn : 0 < n) :
    Subsingleton (H k n X) := by
  let P := TopCat.of PUnit.{u+1}
  let S : X → TopCat.{u} := fun _ => P
  let Y := TopCat.of (Σ x, S x)
  let r : Y ⟶ X := TopCat.ofHom ⟨fun p => p.1,continuous_sigma fun _ => continuous_const⟩
  let q : X ⟶ Y := TopCat.ofHom ⟨fun x => ⟨x,PUnit.unit⟩,continuous_of_discreteTopology⟩
  have hqr : q ≫ r = 𝟙 X := TopCat.ext fun _ => rfl
  have hp : Subsingleton (H k n P) := ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularCohomology_point (ModuleCat.of k k) k (ModuleCat.of k k) P hn.ne')
  constructor
  intro z z'
  have hr : pull k n r z = pull k n r z' :=
    Concrete.isLimit_ext _ (isLimitFanSingularCohomology S (ModuleCat.{u} k)
      (ModuleCat.of k k) k (ModuleCat.of k k) n) _ _ (fun ⟨x⟩ => hp.elim _ _)
  have he := congrArg (fun a => pull k n q a) hr
  simp only [pull,← ConcreteCategory.comp_apply,← TopCat.singularCohomologyMap_comp,
    hqr,TopCat.singularCohomologyMap_id,ConcreteCategory.id_apply] at he
  exact he

end TopComb.DiscreteCohomology
