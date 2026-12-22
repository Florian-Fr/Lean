module

public import NeuralCodes.Polygon

/-!
# Grafting triangular fillings along a boundary edge

A cut of the intermediate vertex list selects an edge of the polygonal
path. Replacing this edge by another filled path adds the signed chains
of the two fillings.
-/

@[expose] public section

namespace NeuralCodes.Cells

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {a b : V} {p q r : List V} {z t : Finset V →₀ ℤ}

omit [LinearOrder V] in
private theorem cut_split {l m : List V} (he : p ++ q = l ++ b :: m) :
    (∃ u, l = p ++ u ∧ q = u ++ b :: m) ∨ (∃ u, p = l ++ b :: u ∧ m = u ++ q) := by
  rcases List.append_eq_append_iff.mp he with h | ⟨_ | ⟨x, u⟩, rfl, h⟩
  · exact .inl h
  · exact .inl ⟨[], by simp, h.symm⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact .inr ⟨u, rfl, rfl⟩

/-- Insert a filled path at the cut between the prefix and suffix of a polygon. -/
theorem graft_add (h : Fill K a b (p ++ q) z)
    (h' : Fill K (p.getLast?.getD a) (q.head?.getD b) r t) :
    Fill K a b (p ++ r ++ q) (z + t) := by
  generalize he : p ++ q = l at h
  induction h generalizing p q with
  | edge =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he
    simpa using h'
  | @split a b c l m x y hl hm ht ihl ihm =>
    rcases cut_split he with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · have hd : (u ++ b :: m).head?.getD c = u.head?.getD b := by cases u <;> rfl
      rw [hd] at h'
      have hnew := Fill.split (ihl h' rfl) hm ht
      simpa only [List.append_assoc, add_assoc, add_comm, add_left_comm] using hnew
    · have hd : (l ++ b :: u).getLast?.getD a = u.getLast?.getD b := by
        rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _), List.getLast?_cons]
        rfl
      rw [hd] at h'
      have hnew := Fill.split hl (ihm h' rfl) ht
      simpa only [List.append_assoc, List.cons_append, add_assoc, add_comm, add_left_comm]
        using hnew

/-- A graft with zero signed chain leaves the original chain unchanged. -/
theorem graft (h : Fill K a b (p ++ q) z)
    (h' : Fill K (p.getLast?.getD a) (q.head?.getD b) r 0) :
    Fill K a b (p ++ r ++ q) z := by
  simpa only [add_zero] using graft_add h h'

end NeuralCodes.Cells
