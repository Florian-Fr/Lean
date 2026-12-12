module

public import TopComb.Tverberg.Tverberg
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# The Tverberg property at a specified simplex dimension

`TverbergAt r d N` means that every continuous map `Δ_N → ℝ^d` identifies points from
`r` pairwise disjoint nonempty faces. This is the property whose least `N` is the
Tverberg number in Blagojević–Frick–Ziegler, arXiv:1510.07984, §5.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N M : ℕ}

/-- Every continuous map `Δ_N → ℝ^d` has an `r`-fold Tverberg point. -/
def TverbergAt (r d N : ℕ) : Prop :=
  ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) →
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ

/-- The Tverberg property is exactly the nonexistence of an almost embedding. -/
theorem tverbergAt_iff_not_exists_isAlmostEmb :
    TverbergAt r d N ↔
      ¬ ∃ F : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r F := by
  classical
  simp only [TverbergAt, IsAlmostEmb]
  push Not
  tauto

/-- With no faces requested, the property holds, including in dimension zero. -/
theorem tverbergAt_zero (d N : ℕ) : TverbergAt 0 d N := by
  intro f _hf
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    0, fun i => Fin.elim0 i⟩

/-- Unrestricted faces are faces with the ambient dimension as their bound. -/
theorem tverbergAt_iff_topPrescribableAt :
    TverbergAt r d N ↔ TopPrescribableAt r d N (fun _ => N) := by
  constructor
  · intro h f hf
    obtain ⟨σ, hne, hd, hm⟩ := h f hf
    exact ⟨σ, ⟨fun i => ⟨hne i, by simpa using card_le_univ (σ i)⟩, hd⟩, hm⟩
  · intro h f hf
    obtain ⟨σ, hσ, hm⟩ := h f hf
    exact ⟨σ, fun i => (hσ.1 i).1, hσ.2, hm⟩

/-- The Tverberg property persists when the simplex dimension increases. -/
theorem TverbergAt.mono (h : TverbergAt r d M) (hMN : M ≤ N) : TverbergAt r d N := by
  intro f hf
  obtain ⟨σ, hσ, hm⟩ := (tverbergAt_iff_topPrescribableAt.1 h).mono hMN f hf
  exact ⟨σ, fun i => (hσ.1 i).1, hσ.2, hm⟩

/-- The prime-power Tverberg theorem, allowing a larger simplex. -/
theorem tverbergAt_of_isPrimePow (hpp : IsPrimePow r) (hN : (r - 1) * (d + 1) ≤ N) :
    TverbergAt r d N :=
  (show TverbergAt r d ((r - 1) * (d + 1)) from topological_tverberg hpp d).mono hN

end TopComb
