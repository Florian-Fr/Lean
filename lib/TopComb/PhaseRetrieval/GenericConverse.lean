module

public import TopComb.PhaseRetrieval.Generic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Phase retrieval at the minimal rank-one measurement count

For `2r − 1` real rank-one measurements, phase retrieval is equivalent to every `r` measuring
vectors being linearly independent. This is Corollaries 2.6 and 2.7(1) of Balan–Casazza–Edidin,
*On signal reconstruction without phase*, cited in the proof of Corollary 5.1 of
arXiv:2609.26723.
-/

@[expose] public section

namespace TopComb.PhaseRetrieval

open Matrix

/-- Corollary 2.7(1) of Balan–Casazza–Edidin, cited in arXiv:2609.26723: at `2r − 1`
rank-one measurements, phase retrieval forces every `r` measuring vectors to be independent. -/
theorem DoesPR.fullSpark {r : ℕ} {w : Fin (2 * r - 1) → Fin r → ℝ}
    (h : DoesPR (fun i => vecMulVec (w i) (w i))) : FullSpark w := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro e
    exact ne_of_eq_of_ne (Matrix.det_fin_zero (A := Matrix.of fun i j => w (e i) j))
      one_ne_zero
  intro e hdet
  let M : Matrix (Fin r) (Fin r) ℝ := fun i j => w (e i) j
  obtain ⟨u, hu, hMu⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  have hN := h.nonsingular (fun i =>
    Matrix.isHermitian_iff_isSymm.mp (vecMulVec_self_posSemidef (w i)).isHermitian)
  let C : Matrix {i : Fin (2 * r - 1) // i ∉ Set.range e} (Fin r) ℝ :=
    fun i j => w i.1 j
  have hC : Function.Injective C.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    apply (hN u v ?_).resolve_left hu
    intro i
    rw [dotProduct_vecMulVec_self_mulVec]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      have hzero : w (e j) ⬝ᵥ u = 0 := congrFun hMu j
      rw [dotProduct_comm u _, hzero, zero_mul]
    · have hzero : w i ⬝ᵥ v = 0 := congrFun hv ⟨i, hi⟩
      rw [hzero, mul_zero]
  have hc : Fintype.card {i : Fin (2 * r - 1) // i ∉ Set.range e} =
      (2 * r - 1) - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    change (2 * r - 1) - Fintype.card (Set.range e) = (2 * r - 1) - r
    rw [Fintype.card_range e, Fintype.card_fin]
  have hdim : r ≤ (2 * r - 1) - r := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hc] using
      LinearMap.finrank_le_finrank_of_injective hC
  omega

/-- Corollaries 2.6 and 2.7(1) of Balan–Casazza–Edidin, cited in arXiv:2609.26723:
`2r − 1` real rank-one measurements do phase retrieval exactly when they are full spark. -/
theorem doesPR_rankOne_iff_fullSpark {r : ℕ} {w : Fin (2 * r - 1) → Fin r → ℝ} :
    DoesPR (fun i => vecMulVec (w i) (w i)) ↔ FullSpark w :=
  ⟨DoesPR.fullSpark, fun h => h.doesPR le_rfl⟩

end TopComb.PhaseRetrieval
