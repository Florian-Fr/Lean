module

public import NeuralCodes.Polygon
public import NeuralCodes.TreeLift

/-!
# Concatenating triangular fillings

Loops can be joined at the base vertex or transported along a route using
triangles with repeated vertices. These triangles contribute zero to the
oriented chain. A single triangle can be traced in either orientation.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {a b c : V} {w u : FreeGroup (V × V)} {z t : Finset V →₀ ℤ}

/-- A filled loop at `a` with boundary word `w` and oriented two-chain `z`. -/
def Traced (K : AbstractSimplicialComplex V) (a : V)
    (w : FreeGroup (V × V)) (z : Finset V →₀ ℤ) : Prop :=
  ∃ p, Fill K a a p z ∧ FreeGroup.mk (spell a (p ++ [a])) = w

private theorem spell_split (a b : V) (p q : List V) :
    spell a (p ++ b :: q) = spell a (p ++ [b]) ++ spell b q := by
  induction p generalizing a with
  | nil => simp [spell]
  | cons d p ih => simp [spell, ih, List.append_assoc]

theorem Traced.one (a : V) : Traced K a 1 0 := by
  refine ⟨[], .edge (K.isEdge_self a), ?_⟩
  simp [spell, dart, FreeGroup.one_eq_mk]

theorem Traced.mul (h : Traced K a w z) (h' : Traced K a u t) :
    Traced K a (w * u) (z + t) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  refine ⟨p ++ a :: q, ?_, ?_⟩
  · have e : oriented ℤ [a, a, a] = 0 := oriented_of_not_nodup ℤ (by simp)
    simpa only [e, add_zero] using hp.split hq (K.isEdge_self a).isTriangle_back
  · rw [List.append_assoc, List.cons_append, spell_split, FreeGroup.mul_mk]

private theorem close_fill {p : List V} (h : Fill K a b p z) (e : K.IsEdge a b) :
    Traced K a (FreeGroup.mk (spell a (p ++ [b])) * (FreeGroup.mk (dart a b))⁻¹) z := by
  refine ⟨p ++ [b], ?_, ?_⟩
  · have hz : oriented ℤ [a, b, a] = 0 := oriented_of_not_nodup ℤ (by simp)
    simpa only [hz, add_zero] using h.split (.edge e.symm) e.isTriangle_back
  · rw [List.append_assoc, List.singleton_append, spell_split, ← FreeGroup.mul_mk,
      spell, spell, List.append_nil, dart_inv]

private theorem trace_step (h : Traced K b w z) (e : K.IsEdge a b) :
    Traced K a (FreeGroup.mk (dart a b) * w * (FreeGroup.mk (dart a b))⁻¹) z := by
  obtain ⟨p, hp, rfl⟩ := h
  have hz : oriented ℤ [a, b, b] = 0 := oriented_of_not_nodup ℤ (by simp)
  have hs : Fill K a b (b :: p) z := by
    simpa only [List.nil_append, zero_add, hz, add_zero] using
      (Fill.edge e).split hp e.isTriangle_right
  simpa only [List.cons_append, spell, ← FreeGroup.mul_mk] using close_fill hs e

theorem Traced.conj (h : Traced K b w z) (hr : Route K a b u) :
    Traced K a (u * w * u⁻¹) z := by
  induction hr with
  | refl => simpa using h
  | step e _ ih =>
    simpa only [mul_inv_rev, mul_assoc] using trace_step (ih h) e

theorem traced_pos (ht : K.IsTriangle a b c) :
    Traced K a (FreeGroup.mk (dart a b) * FreeGroup.mk (dart b c) *
      (FreeGroup.mk (dart a c))⁻¹) (oriented ℤ [a, b, c]) := by
  have hs := (Fill.edge ht.isEdge₁₂).split (.edge ht.isEdge₂₃) ht
  simpa only [List.nil_append, List.singleton_append, spell, List.append_nil,
    ← FreeGroup.mul_mk, zero_add] using close_fill hs ht.isEdge₁₃

theorem traced_neg (ht : K.IsTriangle a b c) :
    Traced K a (FreeGroup.mk (dart a b) * FreeGroup.mk (dart b c) *
      (FreeGroup.mk (dart a c))⁻¹)⁻¹ (-oriented ℤ [a, b, c]) := by
  have ht' : K.IsTriangle a c b := by
    obtain ⟨s, hs, ha, hb, hc⟩ := K.isTriangle_iff.mp ht
    exact K.isTriangle_iff.mpr ⟨s, hs, ha, hc, hb⟩
  have he : oriented ℤ [a, c, b] = -oriented ℤ [a, b, c] := oriented_swap ℤ [a] c b []
  rw [mul_inv_rev, inv_inv, mul_inv_rev, ← dart_inv b c, ← mul_assoc, ← he]
  exact traced_pos ht'

end NeuralCodes.Cells
