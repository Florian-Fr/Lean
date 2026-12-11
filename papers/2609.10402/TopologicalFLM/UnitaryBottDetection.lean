module

public import TopComb.Cohomology.Steenrod.CupOneIterates
public import TopComb.Cohomology.Steenrod.CylinderTransgression
public import TopComb.Cohomology.LieGroups.LineRotationBlocks
import all TopologicalFLM.UnitaryRankDetection
public import TopComb.Cohomology.LieGroups.BottDetection
public import TopologicalFLM.Detection

/-! It suffices to evaluate one degree-three class on the line-rotation
family over the projective line in rank two. Block restriction, iterated
cup-one squares and the projective hyperplane powers give every higher
rank and degree in the unitary vertex estimates. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry.LineRotation
open TopComb TopComb.Geometry TopComb.Geometry.LineRotation
open CategoryTheory ContinuousMap TauCeti Postnikov CupOne
attribute [local instance 1500] ModuleCat.instLinear

/-- A single rank-two degree-three evaluation implies both the dyadic and
rank-dependent vertex estimates for all U(n) and SU(n), n ≥ 2. -/
theorem both_vertex_bounds_of_bottom (base : BottomDetection) {n : ℕ} (hn : 2≤n)
    {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) :
    let bounds := Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V)
    (HomotopyEquiv K.Realization (SU n) → bounds) ∧ (HomotopyEquiv K.Realization (Unitary n) → bounds) := by
  let a := Nat.log 2 (n-1)
  have h := unitary_detection_of_bottom base a (n := seq a) (by simp [seq])
  have hsu := ((operation a).unitary_iff_special (n := seq a) (by have := seq_ge a; omega)).mp h
  have result : ∃ θ : DegreeThreeOperation (CupOne.weight a+1), θ.Detected (SU (seq a)) := ⟨operation a,hsu⟩
  have hd : CupOne.weight a+1=degree (seq a) := by rw [weight_eq]; simp [seq,degree]; omega
  rw [hd] at result
  obtain ⟨θ,ht⟩ := result
  exact DegreeThreeOperation.dyadic_unitary_vertices hn θ ht K

end TopologicalFLM.Geometry.LineRotation
