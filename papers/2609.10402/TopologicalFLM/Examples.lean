module

public import TopologicalFLM.DoubleCover
public import TauCeti.Topology.CWComplex.Classical.RealProjective

@[expose] public section

/-!
# Testing the double-cover theorem on the antipodal quotient

We deliberately use the finite CW structure of real projective space and
the covering theorem, so this tests the entire construction.
-/

noncomputable section
open Set Topology Metric
namespace TopologicalFLM.Examples

abbrev Sphere (n : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
abbrev RP := TauCeti.RealProjectiveSpace

def antipode (n : ℕ) : C(Sphere n, Sphere n) := ⟨fun x => -x, by fun_prop⟩
def projection (n : ℕ) : C(Sphere n, RP n) :=
  ⟨TauCeti.RealProjectiveSpace.mk n, (TauCeti.RealProjectiveSpace.isCoveringMap_mk n).continuous⟩

theorem projectiveDoubleCover (n : ℕ) : IsDoubleCover (projection n) (antipode n) where
  covering := TauCeti.RealProjectiveSpace.isCoveringMap_mk n
  onto := TauCeti.RealProjectiveSpace.mk_surjective n
  deck := TauCeti.RealProjectiveSpace.mk_neg n
  involutive := fun x => neg_neg x
  free := by
    intro x he
    have h : -(x.val) = x.val := congrArg Subtype.val he
    have hv := x.property
    have hz : x.val = 0 := by
      ext i
      exact neg_eq_self.mp (congrArg (fun v : EuclideanSpace ℝ (Fin (n+1)) => v i) h)
    rw [hz] at hv
    simp at hv
  fiber := fun x y he => (TauCeti.RealProjectiveSpace.mk_eq_mk_iff n y x).mp he

theorem sphere_via_quotient (n : ℕ) : IndexLE (antipode n) n := by
  let _ := TauCeti.RealProjectiveSpace.cwComplex n
  have := TauCeti.RealProjectiveSpace.finite_cwComplex (n := n)
  apply (projectiveDoubleCover n).indexLE_of_cwModel (W := RP n) _ (.refl _)
  intro m hm
  have : Finite (RelCWComplex.cell (univ : Set (RP n)) m) := RelCWComplex.FiniteType.finite_cell m
  have h := TauCeti.RealProjectiveSpace.nat_card_cell_cwComplex (n := n) m
  rw [ite_eq_right hm.not_ge] at h
  exact (Nat.card_eq_zero.mp h).resolve_right (fun h => not_finite_iff_infinite.mpr h inferInstance)

theorem antipodal_circle : IndexLE (antipode 1) 1 := sphere_via_quotient 1
theorem swapped_pair : IndexLE (antipode 0) 0 := sphere_via_quotient 0

end TopologicalFLM.Examples
