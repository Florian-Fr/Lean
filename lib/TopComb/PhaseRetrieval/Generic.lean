module

public import TopComb.PhaseRetrieval.General
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generic real rank-one phase retrieval

A family of vectors in `ℝ^r` is full spark if every `r` selected vectors are linearly independent.
For at least `2r − 1` vectors, this condition implies phase retrieval by their rank-one forms:
if every product `⟪wᵢ, u⟫⟪wᵢ, v⟫` vanishes, at least `r` vectors are orthogonal to `u` or to
`v`, forcing that vector to be zero.

This is Corollary 2.6 of R. Balan, P. G. Casazza and D. Edidin, *On signal reconstruction
without phase*, Appl. Comput. Harmon. Anal. 20 (2006), 345–356. Its genericity consequence is
cited in the proof of Corollary 5.1 of arXiv:2609.26723.
-/

@[expose] public section

namespace TopComb.PhaseRetrieval

open Matrix Finset

variable {m r : ℕ}

/-- Every selection of `r` rows of a vector family in `ℝ^r` has nonzero determinant. -/
def FullSpark (w : Fin m → Fin r → ℝ) : Prop :=
  ∀ e : Fin r ↪ Fin m, Matrix.det (fun i j => w (e i) j) ≠ 0

/-- Any `r` selected measurements of a full-spark family determine a vector linearly. -/
theorem FullSpark.mulVec_injective {w : Fin m → Fin r → ℝ} (hw : FullSpark w)
    (e : Fin r ↪ Fin m) :
    Function.Injective (fun u : Fin r → ℝ => fun i => w (e i) ⬝ᵥ u) := by
  let M : Matrix (Fin r) (Fin r) ℝ := fun i j => w (e i) j
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (hw e)))

/-- A vector orthogonal to at least `r` rows of a full-spark family is zero. -/
theorem FullSpark.eq_zero_of_card_le {w : Fin m → Fin r → ℝ} (hw : FullSpark w)
    (s : Finset (Fin m)) (hs : r ≤ #s) {u : Fin r → ℝ}
    (hu : ∀ i ∈ s, w i ⬝ᵥ u = 0) : u = 0 := by
  classical
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin r) (by simpa only [Fintype.card_fin] using hs)
  apply hw.mulVec_injective e
  funext i
  change w (e i) ⬝ᵥ u = w (e i) ⬝ᵥ 0
  rw [dotProduct_zero]
  exact hu (e i) (he ⟨i, rfl⟩)

/-- Corollary 2.6 of Balan–Casazza–Edidin, *On signal reconstruction without phase*:
at least `2r − 1` full-spark vectors give nonsingular rank-one forms. This criterion yields
the genericity assertion cited in the proof of Corollary 5.1 of arXiv:2609.26723. -/
theorem FullSpark.nonsingular {w : Fin m → Fin r → ℝ} (hw : FullSpark w)
    (hm : 2 * r - 1 ≤ m) : Nonsingular (fun i => vecMulVec (w i) (w i)) := by
  classical
  intro u v huv
  have hprod : ∀ i, w i ⬝ᵥ u = 0 ∨ w i ⬝ᵥ v = 0 := by
    intro i
    have hi := huv i
    rw [dotProduct_vecMulVec_self_mulVec, dotProduct_comm u (w i)] at hi
    exact mul_eq_zero.mp hi
  let S := univ.filter fun i : Fin m => w i ⬝ᵥ u = 0
  let T := univ.filter fun i : Fin m => w i ⬝ᵥ v = 0
  have hST : S ∪ T = univ := by
    ext i
    simpa [S, T] using hprod i
  have hcard : m ≤ #S + #T := by
    calc
      m = #(S ∪ T) := by rw [hST, card_univ, Fintype.card_fin]
      _ ≤ #S + #T := card_union_le _ _
  by_cases hS : r ≤ #S
  · exact Or.inl (hw.eq_zero_of_card_le S hS fun i hi => (mem_filter.mp hi).2)
  · exact Or.inr (hw.eq_zero_of_card_le T (by omega) fun i hi => (mem_filter.mp hi).2)

/-- Corollary 2.6 of Balan–Casazza–Edidin, *On signal reconstruction without phase*:
at least `2r − 1` full-spark vectors give phase retrieval by rank-one measurements. This is
the criterion for the genericity assertion cited in Corollary 5.1 of arXiv:2609.26723. -/
theorem FullSpark.doesPR {w : Fin m → Fin r → ℝ} (hw : FullSpark w)
    (hm : 2 * r - 1 ≤ m) : DoesPR (fun i => vecMulVec (w i) (w i)) :=
  (hw.nonsingular hm).doesPR fun i =>
    Matrix.isHermitian_iff_isSymm.mp (vecMulVec_self_posSemidef (w i)).isHermitian

end TopComb.PhaseRetrieval

