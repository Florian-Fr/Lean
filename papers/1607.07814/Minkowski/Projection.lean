module

public import Minkowski.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Lines and dimension reduction for Minkowski complexes -/

@[expose] public section

namespace Minkowski

open Set
open scoped Pointwise

variable {α : Type*} {d : ℕ}
variable {P : α → Set (Fin d → ℝ)} {μ : Fin d → ℝ} {σ τ : Finset α}

/-- Lemma 5. If the union is a face, every point where the two partial sums
meet a line through the threshold lies on the same open side of the threshold. -/
theorem same_side [DecidableEq α] (hP : Admissible P) (h : σ ∪ τ ∈ mcx P μ) (v : Fin d → ℝ) {t₁ t₂ : ℝ}
    (h₁ : μ + t₁ • v ∈ (∑ i ∈ σ, P i) ∪ ∑ i ∈ τ, P i)
    (h₂ : μ + t₂ • v ∈ (∑ i ∈ σ, P i) ∪ ∑ i ∈ τ, P i) : 0 < t₁ * t₂ := by
  let S := ∑ i ∈ σ ∪ τ, P i
  let line := AffineMap.lineMap (k := ℝ) μ (μ + v)
  have eval (t : ℝ) : line t = μ + t • v := by
    simp [line, AffineMap.lineMap_apply_module', add_comm]
  have sub : (∑ i ∈ σ, P i) ∪ (∑ i ∈ τ, P i) ⊆ S :=
    union_subset (sum_subset_sum_of_zero_mem (fun i => (hP i).2.2) Finset.subset_union_left)
      (sum_subset_sum_of_zero_mem (fun i => (hP i).2.2) Finset.subset_union_right)
  have mem {t : ℝ} (ht : μ + t • v ∈ (∑ i ∈ σ, P i) ∪ ∑ i ∈ τ, P i) : t ∈ line ⁻¹' S := by
    simpa only [mem_preimage, eval] using sub ht
  have interval := ((hP.convex_sum (σ ∪ τ)).affine_preimage line).ordConnected.uIcc_subset (mem h₁) (mem h₂)
  by_contra! nonpos
  have between : (0 : ℝ) ∈ uIcc t₁ t₂ := by
    rw [mem_uIcc]
    rcases mul_nonpos_iff.mp nonpos with hsign | hsign
    · exact Or.inr ⟨hsign.2, hsign.1⟩
    · exact Or.inl hsign
  have : line 0 ∈ S := interval between
  exact h (by simpa [line] using this)

/-- Lemma 6. Projecting along a line that misses the partial sum of every
face realizes the same complex in one fewer dimension. -/
theorem ctd_lt {Δ : Set (Finset α)} (hP : Admissible P) (hΔ : mcx P μ = Δ)
    {v : Fin d → ℝ} (hv : v ≠ 0)
    (hℓ : ∀ σ ∈ Δ, ∀ t : ℝ, μ + t • v ∉ ∑ i ∈ σ, P i) : ctd Δ < d := by
  classical
  let L := ℝ ∙ v
  have rank : Module.finrank ℝ ((Fin d → ℝ) ⧸ L) + 1 = d := by
    simpa [L, finrank_span_singleton hv] using L.finrank_quotient_add_finrank
  let e : ((Fin d → ℝ) ⧸ L) ≃ₗ[ℝ] (Fin (d - 1) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let π : (Fin d → ℝ) →ₗ[ℝ] (Fin (d - 1) → ℝ) := e.toLinearMap.comp L.mkQ
  let Q (i : α) := π '' P i
  have hQ : Admissible Q := fun i =>
    ⟨(hP i).1.linear_image π, (hP i).2.1.image π.continuous_of_finiteDimensional,
      ⟨0, (hP i).2.2, π.map_zero⟩⟩
  have image_sum (s : Finset α) : π '' (∑ i ∈ s, P i) = ∑ i ∈ s, Q i :=
    Set.image_finsetSum π s P
  have same : mcx Q (π μ) = Δ := by
    ext s
    change π μ ∉ ∑ i ∈ s, Q i ↔ s ∈ Δ
    rw [← image_sum]
    constructor
    · intro hn
      rw [← hΔ]
      exact fun hm => hn ⟨μ, hm, rfl⟩
    · rintro hs ⟨x, hx, eq⟩
      have quot_eq : L.mkQ x = L.mkQ μ := e.injective eq
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq L).mp quot_eq)
      apply hℓ s hs t
      rwa [ht, add_sub_cancel]
  have real : RealizableIn Δ (d - 1) := ⟨Q, π μ, hQ, same⟩
  have bound := real.ctd_le
  omega

end Minkowski
