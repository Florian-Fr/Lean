module

public import NeuralCodes.SphericalIdentity
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Realizing cycles by identities of relators

First form a product of powers of the relators with the prescribed signed counts.
The cycle condition kills this product in every abelian group. If it also vanishes
after centralization, an inverse product with zero signed counts completes the identity.
-/

@[expose] public section

namespace NeuralCodes.Cells

open Rabin

variable {I J : Type} [DecidableEq J]

private theorem powers (r : J → FreeGroup I) (c : J →₀ ℤ) :
    ∃ l : List (FreeGroup I × J × Bool),
      PresentedGroup.mk (Set.range r) (l.map (conjugate r)).prod = 1 ∧
      (∀ (G : Type) [CommGroup G] (f : FreeGroup I →* G),
        f (l.map (conjugate r)).prod = c.prod (fun j z => f (r j) ^ z)) ∧
      ∀ i, (l.map (count i)).sum = c i := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨[], by simp, fun G _ f => by simp, fun _ => rfl⟩
  | add c d hc hd =>
    obtain ⟨l, hl, el, cl⟩ := hc
    obtain ⟨m, hm, em, cm⟩ := hd
    refine ⟨l ++ m, ?_, ?_, fun i => by simp [cl, cm]⟩
    · rw [List.map_append, List.prod_append, map_mul, hl, hm, one_mul]
    · intro G _ f
      rw [List.map_append, List.prod_append, map_mul, el, em]
      exact (Finsupp.prod_add_index (fun _ _ => zpow_zero _)
        (fun _ _ _ _ => zpow_add _ _ _)).symm
  | single j z =>
    have h : PresentedGroup.mk (Set.range r) (r j) = 1 :=
      PresentedGroup.one_of_mem ⟨j, rfl⟩
    cases z with
    | ofNat n =>
      refine ⟨List.replicate n (1, j, true), ?_, ?_, ?_⟩
      · simp [conjugate, h]
      · intro G _ f
        rw [Finsupp.prod_single_index (zpow_zero _)]
        simp [conjugate]
      · intro i
        by_cases e : j = i <;> simp [count, e]
    | negSucc n =>
      refine ⟨List.replicate (n + 1) (1, j, false), ?_, ?_, ?_⟩
      · simp [conjugate, h]
      · intro G _ f
        rw [Finsupp.prod_single_index (zpow_zero _)]
        simp [conjugate, zpow_negSucc]
      · intro i
        by_cases e : j = i <;> simp [count, e]
        omega

/-- The vanishing criterion for the central extension realizes every integral cycle. -/
theorem realize_cycle (r : J → FreeGroup I) (c : J →₀ ℤ)
    (h : ∀ (G : Type) [CommGroup G] (f : FreeGroup I →* G),
      c.prod (fun j z => f (r j) ^ z) = 1)
    (hv : ∀ w, PresentedGroup.mk (Set.range r) w = 1 →
      (∀ (G : Type) [CommGroup G] (f : FreeGroup I →* G), f w = 1) →
      PresentedGroup.mk (centralize (Set.range r)) w = 1) :
    ∃ l : List (FreeGroup I × J × Bool), (l.map (conjugate r)).prod = 1 ∧
      ∀ i, (l.map (count i)).sum = c i := by
  obtain ⟨l, hl, el, cl⟩ := powers r c
  have hz := hv _ hl (fun G _ f => (el G f).trans (h G f))
  obtain ⟨m, em, cm⟩ := balanced r (Subgroup.inv_mem _ (PresentedGroup.mk_eq_one_iff.mp hz))
  exact ⟨l ++ m, by simp [em], fun i => by simp [cl, cm]⟩

end NeuralCodes.Cells
