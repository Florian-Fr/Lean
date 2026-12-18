module

public import TopComb.MassPartition.CubeTriangulation
public import TopComb.Nerve.ComplementDual

@[expose] public section

/-!
# A `W_k`-map from `Z_{d,k}` to the order complex of the free faces

With the triangulation `T = tri d k` of `(S^d)^k` and its subcomplex `L = lcx d k` triangulating
`Y_{d,k}^{>1}` (`CubeTriangulation.lean`), let `S = T ∖ L` (`freeS d k`), the faces of `T` not in
`L`; `W_k` acts on them by `g • σ` (`smul_mem_freeS`). The order complex `N = Δ(S)` is the full
subcomplex of the barycentric subdivision of `T` on the faces outside `L`; its realization lies in
`Finset (Cell d k) → ℝ`.

* `freeMap`: `x ↦ dual S (triHomeo⁻¹ x)`, the push of `|T| ∖ |L| = Z_{d,k}` away from `|L|`;
* `freeMap_mem`, `continuousOn_freeMap`, `freeMap_wkAct`: it maps `Z_{d,k}` continuously and
  `W_k`-equivariantly into `|N|`.

This is step 2 of the plan for Theorem 6.1 of arXiv:1502.02975 (Section 6), in the form that the
existence of equivariant maps needs: a `W_k`-map `Z_{d,k} → |N|` (the inclusion `|N| ⊂ |T| ∖ |L|`
and the homotopy are not formalized here).
-/

noncomputable section

open Finset TopComb.AKS TopComb.ProductChains TopComb.ComplementDual Classical Pointwise

namespace TopComb.MassPartition

variable {d k : ℕ}

/-- The faces of `T` outside `L`. -/
def freeS (d k : ℕ) : Set (Finset (Cell d k)) := tri d k \ lcx d k

/-- The barycenter of a face. -/
def bary (σ : Finset (Cell d k)) : Cell d k → ℝ := fun c => if c ∈ σ then (σ.card : ℝ)⁻¹ else 0

theorem supp_bary {σ : Finset (Cell d k)} (hσ : σ.Nonempty) : supp (bary σ) = σ := by
  ext c
  rw [mem_supp, bary]
  have : (σ.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (card_pos.2 hσ).ne')
  by_cases hc : c ∈ σ <;> simp [hc, this]

theorem bary_mem {σ : Finset (Cell d k)} (hσ : σ ∈ tri d k) : bary σ ∈ Realization (tri d k) := by
  have hne := hσ.1.1
  have h1 : ∑ c, bary σ c = 1 := by
    simp only [bary]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 hne).ne')
  refine ⟨fun c => ?_, h1, by rw [supp_bary hne]; exact hσ⟩
  simp only [bary]
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

theorem supp_pAct (g : Wk k) (z : Cell d k → ℝ) : supp (pAct g z) = g • supp z := by
  ext c
  rw [mem_supp, pAct, ← mem_supp, ← inv_smul_mem_iff]

theorem smul_mem_tri {σ : Finset (Cell d k)} (hσ : σ ∈ tri d k) (g : Wk k) : g • σ ∈ tri d k := by
  have := (pAct_mem_tri (bary_mem hσ) g).2.2
  rwa [supp_pAct, supp_bary hσ.1.1] at this

/-- **`W_k` acts on the faces outside `L`.** -/
theorem smul_mem_freeS {σ : Finset (Cell d k)} (hσ : σ ∈ freeS d k) (g : Wk k) :
    g • σ ∈ freeS d k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `L` is empty for `k = 0`
    refine ⟨smul_mem_tri hσ.1 g, fun ⟨_, s, _⟩ => s.elim0⟩
  have : NeZero k := ⟨hk.ne'⟩
  refine ⟨smul_mem_tri hσ.1 g, fun hL => hσ.2 ?_⟩
  let z : Realization (tri d k) := ⟨bary σ, bary_mem hσ.1⟩
  have hz : triHomeo d k z ∈ freeConfig d k := by
    rw [mem_freeConfig_triHomeo_iff]
    change supp (bary σ) ∉ lcx d k
    rw [supp_bary hσ.1.1.1]
    exact hσ.2
  have hz' := wkAct_mem_freeConfig g hz
  rw [← triHomeo_pAct, mem_freeConfig_triHomeo_iff] at hz'
  exact absurd (by rwa [supp_pAct, supp_bary hσ.1.1.1]) hz'

/-- The `W_k`-map `Z_{d,k} → |Δ(T ∖ L)|`. -/
def freeMap (d k : ℕ) [NeZero k] (x : Fin k → Examples.Sphere d) : Finset (Cell d k) → ℝ :=
  dual (freeS d k) ((triHomeo d k).symm x).1

theorem supp_triHomeo_symm_mem [NeZero k] {x : Fin k → Examples.Sphere d}
    (hx : x ∈ freeConfig d k) : supp ((triHomeo d k).symm x).1 ∈ freeS d k := by
  refine ⟨((triHomeo d k).symm x).2.2.2, ?_⟩
  rw [← mem_freeConfig_triHomeo_iff, Homeomorph.apply_symm_apply]
  exact hx

theorem freeMap_mem [NeZero k] {x : Fin k → Examples.Sphere d} (hx : x ∈ freeConfig d k) :
    freeMap d k x ∈ Realization (chainCx (freeS d k)) := by
  have hz := ((triHomeo d k).symm x).2
  exact dual_mem_realization hz.1 hz.2.2.1.1 (supp_triHomeo_symm_mem hx)

theorem continuousOn_freeMap [NeZero k] : ContinuousOn (freeMap d k) (freeConfig d k) := by
  refine (continuousOn_dual (freeS d k)).comp
    (continuous_subtype_val.comp (triHomeo d k).symm.continuous).continuousOn fun x hx => ?_
  have hz := ((triHomeo d k).symm x).2
  exact sum_wt_pos hz.1 hz.2.2.1.1 (supp_triHomeo_symm_mem hx)

theorem triHomeo_symm_wkAct [NeZero k] (g : Wk k) (x : Fin k → Examples.Sphere d) :
    ((triHomeo d k).symm (wkAct g x)).1 = pAct g ((triHomeo d k).symm x).1 := by
  have := triHomeo_pAct g ((triHomeo d k).symm x)
  rw [Homeomorph.apply_symm_apply] at this
  rw [← this, Homeomorph.symm_apply_apply]

/-- **`freeMap` is `W_k`-equivariant.** -/
theorem freeMap_wkAct [NeZero k] (g : Wk k) (x : Fin k → Examples.Sphere d) :
    freeMap d k (wkAct g x) = pAct g (freeMap d k x) := by
  rw [freeMap, triHomeo_symm_wkAct, dual_pAct (fun g σ hσ => smul_mem_freeS hσ g)]
  rfl

end TopComb.MassPartition
