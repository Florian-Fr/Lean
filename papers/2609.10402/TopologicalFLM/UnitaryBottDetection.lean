module

public import TopologicalFLM.CupOneIterates
public import TopologicalFLM.CylinderTransgression
public import TopologicalFLM.LineRotationBlocks
import all TopologicalFLM.UnitaryRankDetection

/-! It suffices to evaluate one degree-three class on the line-rotation
family over the projective line in rank two. Block restriction, iterated
cup-one squares and the projective hyperplane powers give every higher
rank and degree in the unitary vertex estimates. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry.LineRotation
open CategoryTheory ContinuousMap TauCeti Postnikov CupOne
attribute [local instance 1500] ModuleCat.instLinear

/-- The rank-two Bott calculation: a degree-three cocycle on U(2) has
nonzero endpoint in H²(CP¹; F₂) along the circle of line rotations. -/
def BottomDetection : Prop :=
  ∃ (b : Co (Unitary 2) 3) (_ : d b=0) (v : CylinderPrimitive (p := 2) (cylinder 2) b), v.endpoint ≠ 0

/-- The fixed rank-two calculation detects the indicated, explicitly
constructed operation in every rank containing the required projective cell. -/
theorem unitary_detection_of_bottom (base : BottomDetection) {n : ℕ} (a : ℕ) (ha : 2^a<n) :
    (operation a).Detected (Unitary n) := by
  have hp : 0<2^a := pow_pos (by decide) _
  let r := n-2
  have hn : r+2=n := by dsimp [r]; omega
  rw [←hn]
  obtain ⟨b,hb,v,hv⟩ := base
  let j := unitaryBlockMap r 2
  have hi : IsIso (pull j M 3) := (unitary_blocks_connected r 2).isIso_singularCohomologyMap ℤ ℤ M (by decide : 3<2*2)
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective (pull j M 3)).mp inferInstance (classOf b hb)
  obtain ⟨c,hc,w,hw⟩ := exists_primitive _ (cylinder_start (r+2)) (cylinder_loop (r+2)) x
  let u := w.along (tailLines r 2) j (cylinder_block r 2)
  have hj : d (restrict j c) = 0 := by rw [←restrict_d,hc]; exact Limits.comp_zero
  have hclass : classOf (restrict j c) hj = classOf b hb := by rw [←pull_classOf j c hc,hw,hx]
  have hu : u.endpoint=v.endpoint := CylinderPrimitive.endpoint_congr (cylinder_loop 2) hj hb u v hclass
  have hbig : w.endpoint ≠ 0 := by
    intro hz
    apply hv
    rw [←hu,CylinderPrimitive.endpoint_along,hz,map_zero]
  exact ⟨classOf c hc,projective_detection (m := r+1) (cylinder_loop (r+2)) hc w hbig a (by omega)⟩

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
