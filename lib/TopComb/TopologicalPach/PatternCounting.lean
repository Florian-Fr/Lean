module

public import TopComb.TopologicalPach.PatternMean
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Patterns of transversals
Following Mubayi, arXiv:2611.33108, Section 3. A pattern records which choices
of one entry from each row of an array give an element of a fixed relation. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable {s : ℕ}

/-- Whether all transversals from a prescribed pattern lie in a relation. -/
def patternArrays (A : Finset (ι → V)) (J : Finset (ι → Fin s)) :
    Finset (ι → Fin s → V) :=
  univ.filter fun X => ∀ a ∈ J, (fun i => X i (a i)) ∈ A

@[simp] theorem mem_patternArrays {A : Finset (ι → V)} {J : Finset (ι → Fin s)}
    {X : ι → Fin s → V} :
    X ∈ patternArrays A J ↔ ∀ a ∈ J, (fun i => X i (a i)) ∈ A := by
  simp [patternArrays]

/-- The pattern realized by an array. -/
def realizedPattern (A : Finset (ι → V)) (X : ι → Fin s → V) :
    Finset (ι → Fin s) := univ.filter fun a => (fun i => X i (a i)) ∈ A

/-- Copy the fiber of the pattern at position `u` in row `i` to every position in that row. -/
def copyPattern (J : Finset (ι → Fin s)) (i : ι) (u : Fin s) :
    Finset (ι → Fin s) := univ.filter fun a => Function.update a i u ∈ J

private def rowValue (i : ι) (Y : {j // j ≠ i} → Fin s → V) (v : V)
    (a : ι → Fin s) : ι → V := fun j =>
  if h : j = i then v else Y ⟨j, h⟩ (a j)

private def rowNeighbors (A : Finset (ι → V)) (J : Finset (ι → Fin s)) (i : ι)
    (Y : {j // j ≠ i} → Fin s → V) (u : Fin s) : Finset V :=
  univ.filter fun v => ∀ a ∈ J, a i = u → rowValue i Y v a ∈ A

private theorem rowNeighbors_copy (A : Finset (ι → V)) (J : Finset (ι → Fin s))
    (i : ι) (Y : {j // j ≠ i} → Fin s → V) (u v : Fin s) :
    rowNeighbors A (copyPattern J i u) i Y v = rowNeighbors A J i Y u := by
  ext x
  simp only [rowNeighbors, copyPattern, mem_filter, mem_univ, true_and]
  constructor
  · intro h a ha hai
    have ha' : Function.update (Function.update a i v) i u ∈ J := by
      rw [Function.update_idem, ← hai, Function.update_eq_self]
      exact ha
    have hz := h (Function.update a i v) ha' (Function.update_self _ _ _)
    convert hz using 1
    ext j
    by_cases hj : j = i
    · subst j; simp [rowValue]
    · simp [rowValue, hj, Function.update_of_ne]
  · intro h a ha _
    have hz := h (Function.update a i u) ha (Function.update_self _ _ _)
    convert hz using 1
    ext j
    by_cases hj : j = i
    · subst j; simp [rowValue]
    · simp [rowValue, hj, Function.update_of_ne]

private theorem card_patternArrays_eq_sum (A : Finset (ι → V))
    (J : Finset (ι → Fin s)) (i : ι) :
    #(patternArrays A J) =
      ∑ Y : {j // j ≠ i} → Fin s → V, ∏ u : Fin s, #(rowNeighbors A J i Y u) := by
  classical
  let G (Y : {j // j ≠ i} → Fin s → V) := Fintype.piFinset (rowNeighbors A J i Y)
  have hcount : #(univ.sigma G) = ∑ Y, ∏ u : Fin s, #(rowNeighbors A J i Y u) := by
    simp [G, card_sigma]
  rw [← hcount]
  let e := Equiv.funSplitAt i (Fin s → V)
  have hmem (X : ι → Fin s → V) :
      X ∈ patternArrays A J ↔ (e X).1 ∈ G (e X).2 := by
    simp only [mem_patternArrays, G, Fintype.mem_piFinset, rowNeighbors, mem_filter,
      mem_univ, true_and]
    have he (a : ι → Fin s) :
        (fun j => X j (a j)) = rowValue i (e X).2 ((e X).1 (a i)) a := by
      ext j
      by_cases hj : j = i
      · subst j; simp [e, Equiv.funSplitAt, rowValue]
      · simp [e, Equiv.funSplitAt, rowValue, hj]
    constructor
    · intro h u a ha hau
      rw [← hau, ← he]
      exact h a ha
    · intro h a ha
      rw [he]
      exact h (a i) a ha rfl
  refine card_nbij' (fun X => ⟨(e X).2, (e X).1⟩)
    (fun p => e.symm (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro X hX
    simp [(hmem X).1 (mem_coe.1 hX)]
  · intro p hp
    apply mem_coe.2
    rw [hmem, e.apply_symm_apply]
    simpa using hp
  · intro X _
    simp
  · intro p _
    simp

/-- When the relation is nonempty, a constant array satisfies any prescribed pattern. -/
theorem patternArrays_pos {A : Finset (ι → V)} (hA : A.Nonempty) (J : Finset (ι → Fin s)) :
    0 < (#(patternArrays A J) : ℝ) := by
  obtain ⟨a, ha⟩ := hA
  exact_mod_cast card_pos.2 ⟨fun i _ => a i, mem_patternArrays.2 fun _ _ => ha⟩

/-- The copying inequality in logarithmic form. Repeating a fiber across a row and applying
equal-exponent Hölder bounds the number of arrays satisfying the original pattern. -/
theorem log_pattern_copy_le {A : Finset (ι → V)} (hA : A.Nonempty)
    (hs : 0 < s) (J : Finset (ι → Fin s)) (i : ι) :
    (s:ℝ) * log (#(patternArrays A J):ℝ) ≤
      ∑ u : Fin s, log (#(patternArrays A (copyPattern J i u)):ℝ) := by
  let f := fun u (Y : {j // j ≠ i} → Fin s → V) => (#(rowNeighbors A J i Y u):ℝ)
  have hcount : (#(patternArrays A J):ℝ) = ∑ Y, ∏ u, f u Y := by
    unfold f; exact_mod_cast card_patternArrays_eq_sum A J i
  have hc (u : Fin s) : (#(patternArrays A (copyPattern J i u)):ℝ) = ∑ Y, f u Y ^ s := by
    rw [card_patternArrays_eq_sum A (copyPattern J i u) i]
    simp [rowNeighbors_copy, f]
  rw [hcount]
  simp_rw [hc]
  exact log_sum_prod_le hs f (fun _ _ => by positivity)
    (hcount ▸ patternArrays_pos hA J)
    (fun u => hc u ▸ patternArrays_pos hA (copyPattern J i u))

end TopComb.TopologicalPach
