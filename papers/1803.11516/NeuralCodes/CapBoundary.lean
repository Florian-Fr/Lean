module

public import NeuralCodes.CellStep

/-!
# Boundary of the chain between two disks

For two triangulations of the same polygon the difference of their two-chains
is a cycle. Coning each disk from a different apex and joining the apices over
the common path leaves only the tetrahedron over the closing edge.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

variable {K L : Cx} {a b : ℕ} {p : List ℕ} {c d : Chains}

theorem Disk.mono (h : Disk K a b p c) (e : K ≤ L) : Disk L a b p c := by
  induction h with
  | edge he => exact .edge (e he)
  | split _ _ ht ih jh => exact .split ih jh (e ht)

/-- The two-chain of the disk is supported on triangles of the complex. -/
theorem Disk.support (h : Disk K a b p c) : supp ℤ (aug K) 3 c := by
  let T := Finsupp.supported ℤ ℤ (faces (aug K) 3)
  induction h with
  | edge => exact T.zero_mem
  | @split a b c _ _ _ _ _ _ ht ih jh =>
    refine T.add_mem (T.add_mem ih jh) ?_
    apply (supp_iff ℤ).mpr
    intro t hne
    have e : t = [a,b,c].toFinset := by
      by_contra he
      exact hne (oriented_apply_of_ne ℤ he)
    have hn : [a,b,c].Nodup := by
      by_contra he
      exact hne (by rw [oriented_of_not_nodup ℤ he]; rfl)
    rw [e, List.toFinset_card_of_nodup hn]
    exact ⟨Or.inr (by simpa using ht), rfl⟩

private theorem line_split (a b : ℕ) (p q : List ℕ) :
    line a (p ++ b :: q) = line a (p ++ [b]) + line b q := by
  induction p generalizing a with
  | nil => simp only [List.nil_append, line, add_zero]
  | cons x p ih => simp only [List.cons_append, line, ih, add_assoc]

private theorem triangle_boundary (a b c : ℕ) :
    bd ℤ (oriented ℤ [a,b,c]) =
      oriented ℤ [b,c] - oriented ℤ [a,c] + oriented ℤ [a,b] := by
  simp only [oriented_cons, oriented_nil, bd_cone_eq, map_sub, bd_single_one, bdFace,
    Finset.sum_empty, map_zero, sub_zero]
  abel

/-- The oriented boundary follows the path and returns along its closing edge. -/
theorem Disk.boundary (h : Disk K a b p c) :
    bd ℤ c = line a (p ++ [b]) - oriented ℤ [a,b] := by
  induction h with
  | edge => simp only [map_zero, List.nil_append, line, add_zero, sub_self]
  | @split a b c p q _ _ _ _ _ ih jh =>
    rw [map_add, map_add, ih, jh, triangle_boundary, List.append_assoc, List.cons_append,
      line_split a b p (q ++ [c])]
    abel

/-- The two cones and the strip over the boundary path realize the cycle
up to the boundary of a single tetrahedron. -/
theorem cap_boundary (h : Disk K a b p c) (h' : Disk K a b p d) (s t : ℕ) :
    bd ℤ (oriented ℤ [s,t,a,b]) = (c - d) +
      bd ℤ (cone ℤ t d + cone ℤ s (cone ℤ t (line a (p ++ [b]))) - cone ℤ s c) := by
  have e : bd ℤ (line a (p ++ [b])) = bd ℤ (oriented ℤ [a,b]) := by
    have hz := bd_bd ℤ c
    rw [h.boundary, map_sub] at hz
    exact sub_eq_zero.mp hz
  rw [oriented_cons, oriented_cons]
  simp only [map_add, map_sub, bd_cone_eq, h.boundary, h'.boundary, e]
  abel

end NeuralCodes.Cells
