module

public import TopComb.Tverberg.Constraints.Method

@[expose] public section

/-!
# Weak colored Tverberg theorems

A color class of fewer than `2r` vertices gives an unavoidable complex:
faces using at most one vertex of that color. Intersecting these complexes
is exactly the rainbow condition.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N c : ℕ}

/-- A face is rainbow exactly when it has at most one vertex in each
color class. -/
theorem rainbow_iff_card_fibers_le_one (col : Fin (N + 1) → Fin c)
    (σ : Finset (Fin (N + 1))) :
    Set.InjOn col (σ : Set (Fin (N + 1))) ↔
      ∀ t, (σ ∩ univ.filter (fun v => col v = t)).card ≤ 1 := by
  classical
  constructor
  · intro h t
    apply card_le_one.mpr
    intro a ha b hb
    rcases mem_inter.mp ha with ⟨ha, hta⟩
    rcases mem_inter.mp hb with ⟨hb, htb⟩
    exact h ha hb (((mem_filter.mp hta).2).trans ((mem_filter.mp htb).2).symm)
  · intro h a ha b hb hab
    exact card_le_one.mp (h (col a)) a
      (mem_inter.mpr ⟨ha, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩) b
      (mem_inter.mpr ⟨hb, mem_filter.mpr ⟨mem_univ _, hab.symm⟩⟩)

/-- The single-color constraint, including the colored Radon theorem
when `r = 2`. -/
theorem exists_tvPartition_one_color (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 2) ≤ N) (S : Finset (Fin (N + 1)))
    (hS : S.card < 2 * r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, (σ i ∩ S).card ≤ 1 := by
  obtain ⟨σ, hσ, hK⟩ := exists_tvPartition_mem_unavoidable_one hpp hN f hf
    (cxAtMost S 1) (tvUnavoidable_cxAtMost S 1 hS f)
  exact ⟨σ, hσ, fun i => (hK i).2⟩

/-- The weak colored Tverberg theorem for any number of colors. The
color-count lower bound in the paper is only a feasibility condition,
so it is unnecessary as an additional hypothesis. -/
theorem exists_rainbow_tvPartition (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1 + c) ≤ N) (col : Fin (N + 1) → Fin c)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card < 2 * r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1))) := by
  classical
  let K : Fin c → Cx N := fun t => cxAtMost (univ.filter fun v => col v = t) 1
  obtain ⟨σ, hσ, hK⟩ := exists_tvPartition_mem_unavoidable hpp hN f hf K
    (fun t => tvUnavoidable_cxAtMost _ 1 (hcol t) f)
  exact ⟨σ, hσ, fun i => (rainbow_iff_card_fibers_le_one col (σ i)).mpr
    (fun t => (hK i t).2)⟩

end TopComb
