module

public import TopComb.Cohomology.Steenrod.CupOneIterates
public import TopComb.Cohomology.Steenrod.CylinderTransgression
public import TopComb.Cohomology.LieGroups.LineRotationBlocks
import all TopComb.Cohomology.LieGroups.UnitaryRankDetection
public import TopComb.Cohomology.Flags.LineCut
public import TopComb.Cohomology.LieGroups.UnitaryRankDetection
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular
public import TopComb.Homotopy.UnitaryStability

public section

/-!
# Detection of degree-three classes on line rotations

It suffices to evaluate one degree-three class on the line-rotation
family over the projective line in rank two. Block restriction, iterated
cup-one squares and the projective hyperplane powers give every higher
rank and degree in the unitary vertex estimates of [2609.10402].

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryBottDetection.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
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

end TopComb.Geometry.LineRotation
