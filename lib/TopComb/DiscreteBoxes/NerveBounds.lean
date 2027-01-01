module

public import TopComb.DiscreteBoxes.Directional
public import TopComb.DiscreteBoxes.Collapse
public import TopComb.Leray.MatroidCollapsible
public import TopComb.Leray.FractionalHelly

/-!
# Consequences of collapsibility for discrete nerves

The chain presentation of H-convex sets gives the collapse bound in Section 5 of
arXiv:2404.14308. Applying the matroid and fractional Helly theorems for collapsible
complexes gives the bounds for boxes and H-convex sets.
-/

@[expose] public section

open Finset TopComb.Leray TopComb.SetChain

namespace TopComb.DiscreteBoxes

variable {d k : ℕ} {V X : Type*} {B : V → Set (Fin d → ℝ)} {H : Fin k → Fin d → ℝ}

section Matroid

variable [Finite V]

/-- The collapsibility assertion after Theorem 5.3 of arXiv:2404.14308. -/
theorem isCollapsible_sNerve_hConvex (hB : ∀ v, IsHConvex H (B v))
    (S : Set (Fin d → ℝ)) : IsCollapsible (k - 1) (sNerve B S) := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isHConvex hB
  simpa only [Fintype.card_fin] using A.isCollapsible_sNerve S

private theorem matroid_of_collapse {F : V → Set X} {S : Set X}
    (hc : IsCollapsible k (sNerve F S)) (M : Matroid V)
    (h : ∀ s : Finset V, M.Indep s → ∃ x ∈ S, ∀ v ∈ s, x ∈ F v) :
    ∃ t : Finset V, M.eRk (t : Set V) = M.eRank ∧ M.eRk ((t : Set V)ᶜ) ≤ k ∧
      ∃ x ∈ S, ∀ v ∈ t, x ∈ F v := by
  obtain ⟨t, ht, hr, hrc⟩ := hc.exists_eRk_eq_and_eRk_compl_le
    (isLowerSet_nerveFaces _) M (fun s hs => mem_sNerve.2 (h s hs))
  exact ⟨t, hr, hrc, mem_sNerve.1 ht⟩

/-- **Matroid colorful Halman theorem**, Theorem 3.3 of arXiv:2404.14308. The
subfamily meeting `S` together may also be required to span `M`. -/
theorem matroidHalman (hB : ∀ v, Piercing.IsIntervalProduct (B v))
    (S : Set (Fin d → ℝ)) (M : Matroid V)
    (h : ∀ s : Finset V, M.Indep s → ∃ x ∈ S, ∀ v ∈ s, x ∈ B v) :
    ∃ t : Finset V, M.eRk (t : Set V) = M.eRank ∧ M.eRk ((t : Set V)ᶜ) ≤ ↑(2 * d - 1) ∧
      ∃ x ∈ S, ∀ v ∈ t, x ∈ B v :=
  matroid_of_collapse (isCollapsible_sNerve hB S) M h

/-- **Matroid colorful Helly for H-convex sets**, Theorem 5.4 of arXiv:2404.14308. -/
theorem matroidHalman_hConvex (hB : ∀ v, IsHConvex H (B v))
    (S : Set (Fin d → ℝ)) (M : Matroid V)
    (h : ∀ s : Finset V, M.Indep s → ∃ x ∈ S, ∀ v ∈ s, x ∈ B v) :
    ∃ t : Finset V, M.eRk (t : Set V) = M.eRank ∧ M.eRk ((t : Set V)ᶜ) ≤ ↑(k - 1) ∧
      ∃ x ∈ S, ∀ v ∈ t, x ∈ B v :=
  matroid_of_collapse (isCollapsible_sNerve_hConvex hB S) M h

end Matroid

section Fractional

variable [Fintype V] {α : ℝ}

private theorem fractional_of_collapse {F : V → Set X} {S : Set X}
    (hc : IsCollapsible (k - 1) (sNerve F S)) (hk : 0 < k)
    (hn : k ≤ Fintype.card V) (hα : 0 < α) (h : α * (Fintype.card V).choose k ≤
      {s : Finset V | #s = k ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ F v}.ncard) :
    ∃ t : Finset V, (1 - (1 - α) ^ (1 / (k : ℝ))) * Fintype.card V ≤ #t ∧
      ∃ x ∈ S, ∀ v ∈ t, x ∈ F v := by
  have hfaces : α * (Fintype.card V).choose (k - 1 + 1) ≤
      (faces (sNerve F S) (k - 1 + 1)).ncard := by
    rw [Nat.sub_add_cancel hk]
    exact h.trans (Nat.cast_le.2 (Set.ncard_le_ncard fun s hs => ⟨mem_sNerve.2 hs.2, hs.1⟩))
  obtain ⟨t, ht, hsize⟩ := hc.exists_card_ge (isLowerSet_nerveFaces _)
    (by rwa [Nat.sub_add_cancel hk]) hα hfaces
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk] at hsize
  exact ⟨t, hsize, mem_sNerve.1 ht⟩

/-- **Fractional Halman theorem for `2d` boxes**, the consequence of collapsibility
in Theorem 3.2 of arXiv:2404.14308 with Kalai's exponent `1/(2d)`. -/
theorem fractionalHalman_two_mul (hd : 0 < d)
    (hB : ∀ v, Piercing.IsIntervalProduct (B v)) (S : Set (Fin d → ℝ))
    (hn : 2 * d ≤ Fintype.card V) (hα : 0 < α) (h : α * (Fintype.card V).choose (2 * d) ≤
      {s : Finset V | #s = 2 * d ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ B v}.ncard) :
    ∃ t : Finset V, (1 - (1 - α) ^ (1 / (↑(2 * d) : ℝ))) * Fintype.card V ≤ #t ∧
      ∃ x ∈ S, ∀ v ∈ t, x ∈ B v :=
  fractional_of_collapse (isCollapsible_sNerve hB S) (by positivity) hn hα h

/-- The fractional bound for `k` H-convex sets from the collapse in Section 5 of
arXiv:2404.14308. -/
theorem fractionalHalman_card_hConvex (hk : 0 < k)
    (hB : ∀ v, IsHConvex H (B v)) (S : Set (Fin d → ℝ))
    (hn : k ≤ Fintype.card V) (hα : 0 < α) (h : α * (Fintype.card V).choose k ≤
      {s : Finset V | #s = k ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ B v}.ncard) :
    ∃ t : Finset V, (1 - (1 - α) ^ (1 / (k : ℝ))) * Fintype.card V ≤ #t ∧
      ∃ x ∈ S, ∀ v ∈ t, x ∈ B v :=
  fractional_of_collapse (isCollapsible_sNerve_hConvex hB S) hk hn hα h

end Fractional

end TopComb.DiscreteBoxes
