module

public import TopComb.HSpaceComplexity.Theorems

@[expose] public section

/-!
# The connectedness convention in the action bound

The discrete group of order two acts on itself by translations. The
ordinary category is one, but the based category and topological
complexity are infinite.
-/

noncomputable section

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap TauCeti
open scoped ENat

/-- Translation by the discrete group of order two. -/
def twoPointAction : C(Bool × Bool, Bool) :=
  ⟨fun b => b.1 ^^ b.2, continuous_of_discreteTopology⟩

/-- Example for the ordinary form of Theorem 2 with an acting space that is not path-connected. -/
theorem discrete_action :
    (∀ x, twoPointAction (x, false) = x) ∧
    sectionalCategory (ordinaryShear twoPointAction) = 0 ∧
    normalizedLSCategory Bool = 1 ∧ basedCategory false = ⊤ ∧
    topologicalComplexity Bool = ⊤ := by
  refine ⟨fun x => by cases x <;> rfl, ?_, normalizedLSCategory_bool,
    sectionalCategory_const_false_bool, ?_⟩
  · apply sectionalCategory_eq_zero_iff.mpr
    let f := ordinaryShear twoPointAction
    have eq : f.comp f = ContinuousMap.id _ := by
      ext ⟨x, y⟩ <;> cases x <;> cases y <;> rfl
    exact ⟨f, show (f.comp f).Homotopic _ by rw [eq]⟩
  · have eq : basedCategory (units false 1) = basedCategory false :=
      sectionalCategory_eq_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl Unit)
        (Homeomorph.funUnique (Fin 1) Bool).toHomotopyEquiv (Homotopic.refl _)
    have le := based_le_complexity false 1
    rw [complexity_one, eq, basedCategory, sectionalCategory_const_false_bool] at le
    exact top_unique le

end TopComb.HSpaceComplexity
