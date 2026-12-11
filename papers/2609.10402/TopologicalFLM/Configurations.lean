module

public import TopologicalFLM.SphereProducts
public import TopComb.Cohomology.Configurations

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open MonoidalCategory CartesianMonoidalCategory

theorem detection (e : HomotopyEquiv K.Realization X) {r d M} {x : H X M d}
    (gen : Generated X r M d x) (hn : x ≠ 0) (hd : 0 < d) : Estimates r d (Fintype.card V) :=
  homotopy_generated_bound K (nodes K hd (pull_ne e hn)) e gen hn

variable {n d : ℕ}

/-- The configuration space estimate of §4.5, with integer coefficients. -/
theorem ordered (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (Conf q n)) :
    Estimates (q-1) ((q-1)*(n-1)) (Fintype.card V) := by
  cases q with | zero => omega | succ d =>
  cases n with | zero => omega | succ m =>
  obtain ⟨x,hx,h⟩ := dir_top d m (by omega) (by omega)
  simp only [Nat.add_sub_cancel,mul_comm d m]
  exact detection K e (hx.map (read d m)) (pull_retract _ _ (retract _ _) h) (Nat.mul_pos (by omega) (by omega))
end TopologicalFLM.Geometry
