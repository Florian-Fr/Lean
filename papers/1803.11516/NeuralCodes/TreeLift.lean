module

public import NeuralCodes.TriangleLabels
public import NeuralCodes.Polygon

/-!
# Lifting edge generators to walks in the one-skeleton

The breadth-first tree supplies a path from the base vertex to every vertex.
Each edge generator lifts to a loop using these paths before and after its edge.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {a b c : V} {w z : FreeGroup (V × V)}

theorem dart_inv (a b : V) : FreeGroup.mk (dart b a) = (FreeGroup.mk (dart a b))⁻¹ := by
  rw [FreeGroup.inv_mk]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [dart, h, h.not_gt, ↓reduceIte]
    rfl
  · simp only [dart, lt_self_iff_false, ↓reduceIte]
    rfl
  · simp only [dart, h, h.not_gt, ↓reduceIte]
    rfl

theorem Route.edge (h : K.IsEdge a b) : Route K a b (FreeGroup.mk (dart a b)) := by
  simpa only [mul_one] using Route.step h (.refl b)

theorem Route.trans (h : Route K a b w) (g : Route K b c z) : Route K a c (w * z) := by
  induction h with
  | refl => rwa [one_mul]
  | step e _ ih =>
    rw [mul_assoc]
    exact .step e (ih g)

theorem Route.symm (h : Route K a b w) : Route K b a w⁻¹ := by
  induction h with
  | refl => rw [inv_one]; exact .refl _
  | step e _ ih =>
    rw [mul_inv_rev, ← dart_inv]
    exact ih.trans (.edge e.symm)

private theorem route_path (p : K.EdgePath a b) :
    Route K a b (edgeCocycleProd (fun i j => FreeGroup.mk (dart i j)) p) := by
  induction p with
  | nil => exact .refl _
  | cons e _ ih => exact .step e ih

/-- Lift the non-tree generators to based loops. The tree edges lift to trivial words. -/
theorem tree_lift (K : AbstractSimplicialComplex V) (v : V) (hr : ∀ a, EdgeReachable K v a) :
    ∃ (D : V → FreeGroup (V × V)) (φ : FreeGroup (EdgeGen K v) →* FreeGroup (V × V)),
      (∀ a, Route K v a (D a)) ∧
      (∀ a b, a < b → K.IsEdge a b →
        φ (edgeLetter K v a b) = D a * FreeGroup.mk (dart a b) * (D b)⁻¹) ∧
      ∀ w, Route K v v (φ w) := by
  let D (a : V) := edgeCocycleProd (fun i j => FreeGroup.mk (dart i j))
    ((bfsPathSystem K v).path a (hr a))
  have hD (a : V) : Route K v a (D a) := route_path _
  have parent (a : V) (hne : a ≠ v) :
      D a = D (bfsParent K v a) * FreeGroup.mk (dart (bfsParent K v a) a) := by
    unfold D
    rw [bfsPathSystem_path (hr a) hne, edgeCocycleProd_append, edgeCocycleProd_cons,
      edgeCocycleProd_nil, mul_one]
  have tree (a b : V) (ht : IsBfsTreeEdge K v a b) :
      D a * FreeGroup.mk (dart a b) = D b := by
    rcases ht with ⟨_, hne, rfl⟩ | ⟨_, hne, rfl⟩
    · exact (parent b hne).symm
    · rw [parent a hne, dart_inv a, inv_mul_cancel_right]
  let f (e : EdgeGen K v) := D e.val.1 * FreeGroup.mk (dart e.val.1 e.val.2) * (D e.val.2)⁻¹
  refine ⟨D, FreeGroup.lift f, hD, ?_, ?_⟩
  · intro a b hab e
    unfold edgeLetter
    split_ifs with h
    · rw [FreeGroup.lift_apply_of]
    · have ht : IsBfsTreeEdge K v a b := by_contra fun g => h ⟨hab, e, hr a, g⟩
      rw [map_one, tree a b ht, mul_inv_cancel]
  · intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact .refl _
    | of e =>
      rw [FreeGroup.lift_apply_of]
      exact ((hD _).trans (.edge e.property.2.1)).trans (hD _).symm
    | inv_of _ ih => rw [map_inv]; exact ih.symm
    | mul _ _ ih jh => rw [map_mul]; exact ih.trans jh

end NeuralCodes.Cells
