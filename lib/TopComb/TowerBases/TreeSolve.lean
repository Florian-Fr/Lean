module

public import TopComb.TowerBases.LeafOrder

/-!
# Solving incidence systems by leaf substitution

Theorem 57 of Dey–Russold, arXiv:2505.08755. At a leaf the coefficient
is the remaining demand divided by the incident sign. Subtract the
corresponding edge contribution and continue with the smaller forest.
The resulting map is linear even on inconsistent right hand sides.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

universe u

namespace TopComb.TowerBases.Leaf

variable {k : Type} [Field k] {I E V : Type u} [AddCommGroup V] [Module k V]
    (B : Basis I k V) (C : E → V)

/-- Divide a coordinate by the nonzero pivot sign. -/
def pivot (i : I) (e : E) : V →ₗ[k] k := (B.coord i (C e))⁻¹ • B.coord i

/-- Update the demand at the endpoints of `e`. -/
def subtractEdge (i : I) (e : E) : V →ₗ[k] V :=
  LinearMap.id - (pivot B C i e).smulRight (C e)

/-- Record the pivot value, then solve the smaller system. -/
def solve : List (I × E) → V →ₗ[k] (E →₀ k)
  | [] => 0
  | (i,e) :: L => Finsupp.lsingle e ∘ₗ pivot B C i e +
      solve L ∘ₗ subtractEdge B C i e

theorem step (i : I) (e : E) (L : List (I × E)) (x : V) :
    solve B C ((i,e) :: L) x = Finsupp.single e (pivot B C i e x) +
      solve B C L (x - pivot B C i e x • C e) := rfl

theorem update_coord (i j : I) (e : E) (x : V) :
    B.coord j (subtractEdge B C i e x) = B.coord j x - pivot B C i e x * B.coord j (C e) := by
  simp only [subtractEdge,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    map_sub,map_smul,smul_eq_mul]

variable {B C} {S : Finset E} {L : List (I × E)}

theorem Schedule.single (h : Schedule B C S L) {e : E} (he : e ∈ S) :
    solve B C L (C e) = Finsupp.single e 1 := by
  induction h with
  | nil => simp at he
  | @step S L i f hf _ ih =>
    rw [TopComb.TowerBases.Leaf.step]
    by_cases hfe : e = f
    · subst f
      have hv : pivot B C i e (C e) = 1 := inv_mul_cancel₀ (leaf_mem hf).2
      rw [hv,one_smul,sub_self,map_zero,add_zero]
    · have hz : B.coord i (C e) = 0 := by
        by_contra hn
        have hm : e ∈ incident B C S i := mem_filter.mpr ⟨he,hn⟩
        rw [hf,mem_singleton] at hm
        exact hfe hm
      have hv : pivot B C i f (C e) = 0 := by
        rw [pivot, LinearMap.smul_apply, hz, smul_zero]
      rw [hv,Finsupp.single_zero,zero_add,zero_smul,sub_zero]
      exact ih (mem_erase.mpr ⟨hfe,he⟩)

theorem Schedule.solves (h : Schedule B C S L) {b : V}
    (hb : b ∈ Submodule.span k (Set.range (fun e : S => C e.val))) :
    Finsupp.linearCombination k C (solve B C L b) = b := by
  let D := Finsupp.linearCombination k C ∘ₗ solve B C L - LinearMap.id
  have hk : Submodule.span k (Set.range (fun e : S => C e.val)) ≤ LinearMap.ker D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Finsupp.linearCombination k C (solve B C L (C e.val)) - C e.val = 0
    rw [h.single e.property,Finsupp.linearCombination_single,one_smul,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hk hb))

variable (B C) [Fintype I] [Fintype E]

/-- Initialization visits the vertices and edges and counts the nonzero entries.
Each pivot incurs a queue operation, a solve, degree updates and updates of
the right hand side at the endpoints. -/
def work (L : List (I × E)) : ℕ :=
  Fintype.card I + Fintype.card E + (∑ e, weight B (C e)) +
    2 * L.length + 2 * visits B C L

theorem work_le (he : ∀ e, Edge B (C e)) (L : List (I × E))
    (h : Schedule B C univ L) : work B C L ≤ Fintype.card I + 9 * Fintype.card E := by
  have hw : ∑ e, weight B (C e) ≤ Fintype.card E * 2 := by
    simpa using (sum_le_sum (s := univ) (g := fun _ => 2) (fun e _ => weight_le B (he e)))
  have hv := visits_le B C he L
  have hl : L.length = Fintype.card E := h.length.trans card_univ
  unfold work
  omega

/-- LeafOrder and TreeSolve on a forest, including components meeting the
deleted row. Each edge is pivoted exactly once. -/
theorem tree_solve (hi : LinearIndependent k C) (he : ∀ e, Edge B (C e)) :
    ∃ L : List (I × E), Schedule B C univ L ∧ (L.map Prod.snd).Nodup ∧
      work B C L ≤ Fintype.card I + 9 * Fintype.card E ∧
      ∀ b ∈ Submodule.span k (Set.range C), ∑ e, solve B C L b e • C e = b := by
  obtain ⟨L,hL⟩ := schedule_exists B C hi he univ
  refine ⟨L,hL,hL.once,work_le B C he L hL,fun b hb => ?_⟩
  have h : Finsupp.linearCombination k C (solve B C L b) = b :=
    hL.solves (by
      have hr : Set.range (fun e : (univ : Finset E) => C e.val) = Set.range C := by
        ext
        exact ⟨fun ⟨i,h⟩ => ⟨i.val,h⟩, fun ⟨e,he⟩ => ⟨⟨e,mem_univ _⟩,he⟩⟩
      rwa [hr])
  rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype _ _ (by simp)] at h
  exact h

/-- Every linear solution operator sending forest columns to the prescribed
unit rows is computed on its image by the same leaf substitutions. -/
theorem tree_coordinates {W : Type u} [AddCommGroup W] [Module k W]
    (hi : LinearIndependent k C) (he : ∀ e, Edge B (C e))
    (T : V →ₗ[k] W) (w : E → W) (ht : ∀ e, T (C e) = w e) :
    ∃ L : List (I × E), Schedule B C univ L ∧
      work B C L ≤ Fintype.card I + 9 * Fintype.card E ∧
      ∀ b ∈ Submodule.span k (Set.range C),
        T b = Finsupp.linearCombination k w (solve B C L b) := by
  obtain ⟨L,hL,_,hc,_⟩ := tree_solve B C hi he
  refine ⟨L,hL,hc,fun b hb => ?_⟩
  refine LinearMap.eqOn_span (f := T) (g := Finsupp.linearCombination k w ∘ₗ solve B C L) ?_ hb
  rintro _ ⟨e,rfl⟩
  rw [LinearMap.comp_apply,hL.single (mem_univ e),Finsupp.linearCombination_single,
    one_smul,ht]

end TopComb.TowerBases.Leaf
