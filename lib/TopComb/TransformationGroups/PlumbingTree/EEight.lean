module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TopComb.TransformationGroups.HomotopySpheres.Recognition
public import TopComb.TransformationGroups.PlumbingTree.BoundaryClasses
public import TopComb.TransformationGroups.PlumbingTree.BoundaryConnected
import Mathlib.Tactic.NormDet

/-!
# The plumbing along the graph `E₈`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 271-272:
for the tree `E₈` the matrix of the plumbing `P^{2n}(E₈)` has determinant `1`, hence its boundary
has the integral cohomology of `S^{2n-1}`. For `n ≥ 3` the boundary is simply connected, and it is
homeomorphic to `S^{2n-1}` by the topological recognition of spheres.

* `TopComb.eEight`: the graph `E₈` with the numbering of `CartanMatrix.E 8`, counted from `0`.
* `TopComb.det_plumbingMatrix_eEight`
* `TopComb.GraphPlumbingBoundary.isIntCohomologySphere_eEight`
* `TopComb.GraphPlumbingBoundary.nonempty_homeomorph_sphere_eEight`

Bredon considers `n` even, where the matrix has the entries `2` and `1`. For `n` odd the
skew-symmetric matrix has determinant `1` as well, and the statements hold for both parities.
-/

@[expose] public section

noncomputable section

open Metric Matrix

namespace TopComb

/-- **The graph `E₈`** (Bredon, *Introduction to Compact Transformation Groups*, p. 271): the path
`0, 2, 3, 4, 5, 6, 7` and the additional vertex `1`, which is joined to `3`. -/
def eEight : SimpleGraph (Fin 8) where
  Adj v w := (v, w) ∈ ([(0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (1, 3), (2, 0), (3, 2),
    (4, 3), (5, 4), (6, 5), (7, 6), (3, 1)] : List (Fin 8 × Fin 8))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel eEight.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

theorem isTree_eEight : eEight.IsTree := by
  have h {v w : Fin 8} (h : eEight.Adj v w) := h.reachable
  have h₃ : eEight.Reachable 3 4 := h (by decide)
  have h₂ : eEight.Reachable 3 2 := h (by decide)
  have h₅ := h₃.trans (h (by decide : eEight.Adj 4 5))
  have h₆ := h₅.trans (h (by decide : eEight.Adj 5 6))
  have key : ∀ v, eEight.Reachable 3 v := by
    intro v
    fin_cases v
    exacts [h₂.trans (h (by decide)), h (by decide), h₂, .refl _, h₃, h₅, h₆,
      h₆.trans (h (by decide))]
  refine SimpleGraph.isTree_iff_connected_and_card.2
    ⟨⟨fun v w => (key v).symm.trans (key w)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  decide +kernel

/-- **The matrix of the plumbing along `E₈` has determinant `1`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 271). -/
theorem det_plumbingMatrix_eEight (m : ℕ) : (plumbingMatrix m eEight).det = 1 := by
  by_cases hn : Even (m + 1)
  · have h : plumbingMatrix m eEight = !![2, 0, 1, 0, 0, 0, 0, 0; 0, 2, 0, 1, 0, 0, 0, 0;
        1, 0, 2, 1, 0, 0, 0, 0; 0, 1, 1, 2, 1, 0, 0, 0; 0, 0, 0, 1, 2, 1, 0, 0;
        0, 0, 0, 0, 1, 2, 1, 0; 0, 0, 0, 0, 0, 1, 2, 1; 0, 0, 0, 0, 0, 0, 1, 2] := by
      unfold plumbingMatrix
      simp only [hn, true_or, ite_true]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [h, norm_det]
  · have h : plumbingMatrix m eEight = !![0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
        -1, 0, 0, 1, 0, 0, 0, 0; 0, -1, -1, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 1, 0, 0;
        0, 0, 0, 0, -1, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0] := by
      unfold plumbingMatrix
      simp only [hn, false_or, ite_false]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [h, norm_det]

namespace GraphPlumbingBoundary

variable {m : ℕ}

/-- **The boundary of `P^{2n}(E₈)` has the integral cohomology of `S^{2n-1}`** (Bredon,
*Introduction to Compact Transformation Groups*, pp. 271-272), `n = m + 1 ≥ 2`. For `n = 2` it is a
closed `3`-manifold with the cohomology of `S³`. -/
theorem isIntCohomologySphere_eEight (hm : 1 ≤ m) :
    Cech.IsIntCohomologySphere (GraphPlumbingBoundary m eEight) (m + (m + 1)) :=
  (isIntCohomologySphere_iff isTree_eEight hm).2 (det_plumbingMatrix_eEight m ▸ isUnit_one)

/-- **The boundary of `P^{2n}(E₈)` is homeomorphic to `S^{2n-1}`** for `n = m + 1 ≥ 3` (Bredon,
*Introduction to Compact Transformation Groups*, p. 272, for `n` even). -/
theorem nonempty_homeomorph_sphere_eEight (hm : 2 ≤ m) :
    Nonempty (GraphPlumbingBoundary m eEight ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + (m + 1) + 1))) 1) :=
  have := simplyConnectedSpace hm isTree_eEight
  nonempty_homeomorph_sphere_of_isIntCohomologySphere (by omega) (isLocallyEuclidean m _)
    (isIntCohomologySphere_eEight (by omega))

end GraphPlumbingBoundary

end TopComb
