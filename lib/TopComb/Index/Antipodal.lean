module

public import TopComb.BorsukUlam
public import TopComb.Index.DoubleCover
public import TauCeti.Topology.CWComplex.Classical.RealProjective
public import TopComb.Index.Basic

@[expose] public section

/-!
# The antipodal sphere and real projective space

`Examples.RP d` and the antipodal double cover `Examples.projectiveDoubleCover` of
`Examples.Sphere d`. The sphere `Examples.Sphere d` (the unit sphere of `ℝᵈ⁺¹`), the antipodal map
and `sphere_nonempty` are in `BorsukUlam.lean`, with the ordinary Borsuk–Ulam theorem.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Examples.lean`.
-/

/-!
# Testing the double-cover theorem on the antipodal quotient

We deliberately use the finite CW structure of real projective space and
the covering theorem, so this tests the entire construction. The index bound itself has a
one-line proof by the inclusion `S^n ⊆ ℝⁿ⁺¹` (`indexLE_antipode`, `Index/Sphere.lean`).
-/

noncomputable section
open Set Topology Metric
namespace TopComb.Examples

abbrev RP := TauCeti.RealProjectiveSpace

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

end TopComb.Examples
