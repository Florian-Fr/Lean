module

public import NeuralCodes.CentralRel
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Identities of relators from centralization

Each conjugate of a centralizing relation is a pair of opposite occurrences of
one relator. Thus a relator that vanishes on centralizing the family admits an
identity with signed count one for itself and zero for every other index.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I J : Type}

/-- A relator or its inverse conjugated by the specified word. -/
def conjugate (r : J → FreeGroup I) (p : FreeGroup I × J × Bool) :=
  p.1 * (if p.2.2 then r p.2.1 else (r p.2.1)⁻¹) * p.1⁻¹

variable [DecidableEq J]

/-- Signed contribution to the count of relator `j`. -/
def count (j : J) (p : FreeGroup I × J × Bool) : ℤ :=
  if p.2.1 = j then (if p.2.2 then 1 else -1) else 0

/-- Each element of the normal closure admits a factorization with zero signed counts. -/
theorem balanced (r : J → FreeGroup I) {x : FreeGroup I}
    (hx : x ∈ Subgroup.normalClosure (centralize (Set.range r))) :
    ∃ L : List (FreeGroup I × J × Bool), (L.map (conjugate r)).prod = x ∧
      ∀ i, (L.map (count i)).sum = 0 := by
  unfold Subgroup.normalClosure at hx
  induction hx using Subgroup.closure_induction'' with
  | one => exact ⟨[], rfl, fun _ => rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨L, hL, hL'⟩ := ihx
    obtain ⟨M, hM, hM'⟩ := ihy
    exact ⟨L ++ M, by simp [hL, hM], fun i => by simp [hL', hM']⟩
  | mem x hx =>
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    refine ⟨[(c, j, true), (c * FreeGroup.of i, j, false)], ?_, ?_⟩
    · simp [conjugate, centralRel, mul_assoc]
    · intro k
      by_cases h : j = k <;> simp [count, h]
  | inv_mem x hx =>
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    refine ⟨[(c * FreeGroup.of i, j, true), (c, j, false)], ?_, ?_⟩
    · simp [conjugate, centralRel, mul_assoc]
    · intro k
      by_cases h : j = k <;> simp [count, h]

/-- Vanishing after centralization gives an identity with a prescribed signed count. -/
theorem spherical (r : J → FreeGroup I) (j : J)
    (h : PresentedGroup.mk (centralize (Set.range r)) (r j) = 1) :
    ∃ L : List (FreeGroup I × J × Bool), (L.map (conjugate r)).prod = 1 ∧
      ∀ i, (L.map (count i)).sum = if j = i then 1 else 0 := by
  obtain ⟨L, hL, hL'⟩ := balanced r (Subgroup.inv_mem _ (PresentedGroup.mk_eq_one_iff.mp h))
  refine ⟨(1, j, true) :: L, ?_, ?_⟩
  · rw [List.map_cons, List.prod_cons, hL]
    simp [conjugate]
  · intro i
    simp only [List.map_cons, List.sum_cons, hL', add_zero]
    rfl

end NeuralCodes.Rabin
