module

public import NeuralCodes.Connected
public import NeuralCodes.Examples

/-!
# Closed convex fields for the code of Proposition 2.16

The triangle with vertices `(-1,0)`, `(1,0)` and `(0,1)` is split down the middle. In the
paper's numbering, take the base for field 1, the left and right sloping edges for fields
2 and 5, and the closed left and right halves of the triangle for fields 3 and 4.
-/

@[expose] public section

open Set

namespace NeuralCodes

private def triangle : Set (E 2) :=
  {p | 0 ≤ p 1} ∩ {p | p 1 - p 0 ≤ 1} ∩ {p | p 1 + p 0 ≤ 1}

private def closedField (i : Fin 5) : Set (E 2) :=
  triangle ∩ ![{p | p 1 = 0}, {p | p 1 - p 0 = 1}, {p | p 0 ≤ 0},
    {p | 0 ≤ p 0}, {p | p 1 + p 0 = 1}] i

private theorem closedField_props (i : Fin 5) :
    IsClosed (closedField i) ∧ Convex ℝ (closedField i) := by
  have hx : IsLinearMap ℝ fun p : E 2 => p 0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hy : IsLinearMap ℝ fun p : E 2 => p 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hl : IsLinearMap ℝ fun p : E 2 => p 1 - p 0 :=
    ⟨fun p q => by simp only [PiLp.add_apply]; ring, fun c p => by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩
  have hr : IsLinearMap ℝ fun p : E 2 => p 1 + p 0 :=
    ⟨fun p q => by simp only [PiLp.add_apply]; ring, fun c p => by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩
  have hT : IsClosed triangle :=
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hconv : Convex ℝ triangle :=
    ((convex_halfSpace_ge hy 0).inter (convex_halfSpace_le hl 1)).inter (convex_halfSpace_le hr 1)
  refine ⟨hT.inter ?_, hconv.inter ?_⟩
  · fin_cases i <;> simp <;> first
    | exact isClosed_eq (by fun_prop) continuous_const
    | exact isClosed_le (by fun_prop) (by fun_prop)
  · fin_cases i
    · exact convex_hyperplane hy 0
    · exact convex_hyperplane hl 1
    · exact convex_halfSpace_le hx 0
    · exact convex_halfSpace_ge hx 0
    · exact convex_hyperplane hr 1

open Classical in
private noncomputable def closedWord (p : E 2) : Finset (Fin 5) :=
  Finset.univ.filter fun i => p ∈ closedField i

private theorem mem_closedWord (p : E 2) (i : Fin 5) : i ∈ closedWord p ↔ p ∈ closedField i := by
  simp [closedWord]

private theorem closedWord_mem (p : E 2) : closedWord p ∈ example513 := by
  have patterns : ∀ w : Finset (Fin 5), (0 ∈ w → 2 ∈ w ∨ 3 ∈ w) →
      (1 ∈ w → 2 ∈ w) → (4 ∈ w → 3 ∈ w) →
      (1 ∈ w → 3 ∈ w → 4 ∈ w) → (4 ∈ w → 2 ∈ w → 1 ∈ w) →
      (0 ∈ w → 1 ∈ w → 4 ∉ w) → w ∈ example513 := by decide +kernel
  apply patterns
  all_goals simp [mem_closedWord, closedField]
  · intro hp _
    exact (le_total (p 0) 0).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
  · intro hp hl
    have hr : p 1 + p 0 ≤ 1 := hp.2
    exact ⟨hp, by linarith⟩
  · intro hp hr
    have hl : p 1 - p 0 ≤ 1 := hp.1.2
    exact ⟨hp, by linarith⟩
  · intro hp hl _ hx
    have hr : p 1 + p 0 ≤ 1 := hp.2
    exact ⟨hp, by linarith⟩
  · intro hp hr _ hx
    have hl : p 1 - p 0 ≤ 1 := hp.1.2
    exact ⟨hp, by linarith⟩
  · intro _ hy _ hl _ hr
    linarith

private theorem exists_closedWord_eq {σ : Finset (Fin 5)} (hσ : σ ∈ example513) :
    ∃ p : E 2, closedWord p = σ := by
  simp only [example513, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  refine ⟨pt 0 1, ?_⟩; rotate_left
  refine ⟨pt (-1) 0, ?_⟩; rotate_left
  refine ⟨pt 0 0, ?_⟩; rotate_left
  refine ⟨pt 1 0, ?_⟩; rotate_left
  refine ⟨pt (-1/2) 0, ?_⟩; rotate_left
  refine ⟨pt (1/2) 0, ?_⟩; rotate_left
  refine ⟨pt (-1/2) (1/2), ?_⟩; rotate_left
  refine ⟨pt 0 (1/2), ?_⟩; rotate_left
  refine ⟨pt (1/2) (1/2), ?_⟩; rotate_left
  refine ⟨pt (-1/4) (1/2), ?_⟩; rotate_left
  refine ⟨pt (1/4) (1/2), ?_⟩; rotate_left
  refine ⟨pt 0 2, ?_⟩; rotate_left
  all_goals
    ext i
    fin_cases i <;> norm_num [mem_closedWord, closedField, triangle]

/-- **Observation following Proposition 2.16.** The code of Example 5.13 has a realization
by closed convex sets in the plane. -/
theorem closed_example_2_16 : ∃ R : Realization example513 2,
    ∀ i, IsClosed (R.U i) ∧ Convex ℝ (R.U i) :=
  ⟨Realization.ofCodeFun example513 closedField closedWord (fun p i => (mem_closedWord p i).symm)
    (fun _ => ⟨exists_closedWord_eq, fun ⟨p, hp⟩ => hp ▸ closedWord_mem p⟩), closedField_props⟩

end NeuralCodes
