module

public import TopComb.Convex.TverbergCenterSharp
import Mathlib.Data.Fin.Tuple.Basic

/-! # Disjoint chains through a point, following §3 of arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset

/-- At most `d` disjoint sets of at most `d` labels can contribute to the same point
in a suitable linear realization of the labels. -/
theorem generic (X : Type) [Finite X] (d : ℕ) :
    ∃ e : X → Fin d → ℝ, ∀ (u : Fin d → ℝ) (s : Fin (d+1) → Finset X),
      (∀ i j, i ≠ j → Disjoint (s i) (s j)) → (∀ i, #(s i) ≤ d) →
      ¬ ∀ i, u ∈ convexHull ℝ (e '' (s i : Set X)) := by
  classical
  obtain ⟨m, ⟨a⟩⟩ := Finite.exists_equiv_fin X
  obtain ⟨p, hp⟩ := exists_strongGenPos d m
  refine ⟨p ∘ a, fun u s hd hc h => ?_⟩
  apply hp.not_nonempty_iInter_convexHull (r := d+1) (by omega)
    (fun i => (s i).image a) ?_ ?_
  · exact ⟨u, Set.mem_iInter.mpr fun i => by simpa [Set.image_image, coe_image] using h i⟩
  · intro i j hij
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, he⟩ := mem_image.mp hy
    exact disjoint_left.mp (hd i j hij) hu (a.injective he ▸ hv)
  · calc
      _ ≤ ∑ _ : Fin (d+1), d := sum_le_sum fun i _ => card_image_le.trans (hc i)
      _ = _ := by simp [mul_comm]

variable {X V : Type} {d : ℕ}

/-- If no `d+1` members have disjoint label sets, their witnesses at `d` selected
vertices cover all of them. -/
theorem exists_blocking {Y : Type} (Good : Y → Prop) (lab : Y → Finset X)
    (hits : Y → V → Prop) (v : Y → V)
    (key : ∀ y z, Good y → Good z → ¬ hits z (v y) → Disjoint (lab y) (lab z))
    (bound : ∀ f : Fin (d+1) → Y, (∀ i, Good (f i)) →
      (∀ i j, i ≠ j → Disjoint (lab (f i)) (lab (f j))) → False) :
    ∃ T : Finset V, #T ≤ d ∧ ∀ y, Good y → ∃ a ∈ T, hits y a := by
  classical
  by_contra! h
  have ind (m : ℕ) (hm : m ≤ d+1) : ∃ f : Fin m → Y, (∀ i, Good (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (lab (f i)) (lab (f j)) := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨f, hf, hd⟩ := ih (by omega)
      obtain ⟨z, hz, havoid⟩ := h (univ.image (v ∘ f))
        (card_image_le.trans (by simp; omega))
      have aux (i) := key (f i) z (hf i) hz (havoid _ (mem_image_of_mem (v ∘ f) (mem_univ i)))
      refine ⟨Fin.cons z f, ?_, ?_⟩
      · intro i
        cases i using Fin.cases <;> simp [hz, hf]
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · simp
        · rename_i j
          intro _; simpa using (aux j).symm
        · rename_i i
          simpa using aux i
        · rename_i i j
          simpa using hd i j
  obtain ⟨f, hf, hd⟩ := ind (d+1) le_rfl
  exact bound f hf hd

end TopComb.TopologicalPach
