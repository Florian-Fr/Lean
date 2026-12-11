module

public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# The linear model for local realization

* `TopComb.MW.L4.LR.exists_linModel`: a coordinate-plane model `LinModel q d m` with block sizes
  `d - mᵢ`, when these add up to at most `d`.
* `TopComb.MW.L4.LR.lr_numerics`: in the range of local realization (`r = q + 1 ≥ 3`) the block count
  `c_L = ∑ (d - n i.succ)` satisfies the range of `FrOntoLinStmt` and fits into `ℝ^d`.
* `LinModel.norm_ι` (the fixed sheets are isometric) and `LinModel.perp_sub_eq_zero` (a common
  point of all the placed fixed planes lies in `z₀ + Y`).
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

namespace LR

/-- The block function of a model given by `Fin d ≃ (Σ i, Fin (a i)) ⊕ Fin e`. -/
def blkOf {q d e : ℕ} {a : Fin q → ℕ} (E : Fin d ≃ (Σ i, Fin (a i)) ⊕ Fin e) (j : Fin d) :
    Option (Fin q) :=
  Sum.elim (fun s => some s.1) (fun _ => none) (E j)

theorem card_blkOf_eq {q d e : ℕ} {a : Fin q → ℕ} (E : Fin d ≃ (Σ i, Fin (a i)) ⊕ Fin e)
    (i : Fin q) : Fintype.card {j // blkOf E j = some i} = a i := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Equiv.sum_comp E.symm, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  simp only [blkOf, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Option.some.injEq,
    reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp

theorem card_blkOf_ne_none {q d e : ℕ} {a : Fin q → ℕ} (E : Fin d ≃ (Σ i, Fin (a i)) ⊕ Fin e) :
    (Finset.univ.filter fun j => blkOf E j ≠ none).card = ∑ i, a i := by
  classical
  rw [Finset.card_filter, ← Equiv.sum_comp E.symm, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [blkOf]

/-- **The coordinate-plane model** with block sizes `d - mᵢ`. -/
theorem exists_linModel {q d : ℕ} (m : Fin q → ℕ) (hm : ∀ i, m i ≤ d)
    (hsum : ∑ i, (d - m i) ≤ d) :
    ∃ L : LinModel q d m, (Finset.univ.filter fun j => L.blk j ≠ none).card = ∑ i, (d - m i) := by
  classical
  set a : Fin q → ℕ := fun i => d - m i
  have hcard : Fintype.card (Fin d) = Fintype.card ((Σ i, Fin (a i)) ⊕ Fin (d - ∑ i, a i)) := by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma]
    exact (Nat.add_sub_cancel' hsum).symm
  let E : Fin d ≃ (Σ i, Fin (a i)) ⊕ Fin (d - ∑ i, a i) := Fintype.equivOfCardEq hcard
  have hc : ∀ i, Fintype.card {j // blkOf E j ≠ some i} = m i := fun i => by
    rw [Fintype.card_subtype_compl, card_blkOf_eq, Fintype.card_fin]
    have := hm i
    simp only [a]
    omega
  exact ⟨⟨blkOf E, fun i => (Fintype.equivFinOfCardEq (hc i)).symm⟩, card_blkOf_ne_none E⟩

/-- **The numerics of the model**: for `r = q + 1 ≥ 3` sheets in the range of local realization, the
block count `c_L = ∑ (d - n i.succ)` is at most `d` and satisfies `3 ≤ c_L`, `n₀ + 3 ≤ 2 c_L`. -/
theorem lr_numerics {q d : ℕ} {n : Fin (q + 1) → ℕ} (hq : 2 ≤ q) (hmono : Monotone n)
    (hW : WhitneyRange (q + 1) d n) (hlow : q * d ≤ ∑ i, n i + 1) (hcod : ∀ i, n i + 3 ≤ d) :
    ∑ i : Fin q, (d - n i.succ) ≤ d ∧ 3 ≤ ∑ i : Fin q, (d - n i.succ) ∧
      n 0 + 3 ≤ 2 * ∑ i : Fin q, (d - n i.succ) := by
  set c := ∑ i : Fin q, (d - n i.succ) with hcdef
  set S := ∑ i : Fin q, n i.succ with hSdef
  set N := n (Fin.last q)
  have hsum : ∑ i, n i = n 0 + S := Fin.sum_univ_succ n
  have hcS : c + S = q * d := by
    rw [hcdef, hSdef, ← Finset.sum_add_distrib]
    have : ∀ i : Fin q, d - n i.succ + n i.succ = d := fun i => Nat.sub_add_cancel
      (by have := hcod i.succ; omega)
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSN : S ≤ q * N := by
    have : S ≤ ∑ _i : Fin q, N := Finset.sum_le_sum fun i _ => hmono (Fin.le_last _)
    simpa using this
  have hWN := hW (Fin.last q)
  have hW0 := hW 0
  rw [hsum] at hWN hW0 hlow
  have hN := hcod (Fin.last q)
  have h0 := hcod 0
  have hqN : q * (n 0 + S + N + 3) ≤ q * ((q + 1) * d) := Nat.mul_le_mul_left q hWN
  have key : (q + 1) * S + q * n 0 + 3 * q ≤ q * ((q + 1) * d) := by nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · by_contra hc
    nlinarith
  · nlinarith

end LR

/-- The fixed sheets of the model are isometric. -/
theorem LinModel.norm_ι {q d : ℕ} {n : Fin q → ℕ} (L : LinModel q d n) (i : Fin q)
    (x : Fin (n i) → ℝ) : ‖L.ι i x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
  · simp only [LinModel.ι]
    split_ifs
    · simp
    · exact norm_le_pi_norm x _
  · have h := norm_le_pi_norm (L.ι i x) (L.emb i k).1
    have he : L.ι i x (L.emb i k).1 = x k := by
      simp [LinModel.ι, (L.emb i k).2]
    rwa [he] at h

/-- A common point of all the (placed) fixed planes lies in `z₀ + Y`. -/
theorem LinModel.perp_sub_eq_zero {q d : ℕ} {n : Fin q → ℕ} (L : LinModel q d n)
    {y z₀ : Fin d → ℝ} {ρ : ℝ} (u : ∀ i, Fin (n i) → ℝ) (hy : ∀ i, y = z₀ + ρ • L.ι i (u i)) :
    L.perp (y - z₀) = 0 := by
  funext j
  simp only [LinModel.perp, Pi.zero_apply]
  split_ifs with h
  · rfl
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
    rw [hy i]
    simp [LinModel.ι, hi]

end TopComb.MW.L4
