module

public import AdmissiblePrescribable.Prime.TargetComplex
public import AdmissiblePrescribable.Basic.Rep

@[expose] public section

/-!
# The radial map `W ∖ 0 → |K|` (Blueprint App. C.3)

For `y ∈ W_r^{⊕d}` put `m_j(y) = max_i y_{i,j}` (`colMax`), `a_{j,i}(y) = m_j(y) - y_{i,j} ≥ 0`
(`gap`), and `A(y) = ∑_{j,i} a_{j,i}(y)` (`gapSum`). For `y ≠ 0` we have `A(y) > 0`
(`gapSum_pos`), and `Φ(y)_{(j,i)} = a_{j,i}(y) / A(y)` (`radial`) is a probability vector whose
block slices miss the maximizing labels, so it is a point of `|K|` (`radial_mem_realization`).
`Φ` is continuous on `W ∖ 0` (`continuousOn_radial`) and `𝔖_r`-equivariant (`radial_tupAct`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r d : ℕ} [NeZero r]

/-- `m_j(y) = max_i y_{i,j}` (Blueprint C.3). -/
def colMax (y : Fin r → Fin d → ℝ) (j : Fin d) : ℝ :=
  univ.sup' univ_nonempty fun i => y i j

/-- `a_{j,i}(y) = m_j(y) - y_{i,j}`, indexed by the vertex `⟨j, i⟩` of `K` (Blueprint C.3). -/
def gap (y : Fin r → Fin d → ℝ) (w : Σ _ : Fin d, Fin r) : ℝ :=
  colMax y w.1 - y w.2 w.1

/-- `A(y) = ∑_{j,i} a_{j,i}(y)` (Blueprint C.3). -/
def gapSum (y : Fin r → Fin d → ℝ) : ℝ :=
  ∑ w, gap y w

/-- The radial map `Φ(y)_{(j,i)} = a_{j,i}(y) / A(y)` (Blueprint C.3). -/
def radial (y : Fin r → Fin d → ℝ) (w : Σ _ : Fin d, Fin r) : ℝ :=
  gap y w / gapSum y

theorem le_colMax (y : Fin r → Fin d → ℝ) (i : Fin r) (j : Fin d) : y i j ≤ colMax y j :=
  le_sup' (fun i => y i j) (mem_univ i)

theorem gap_nonneg (y : Fin r → Fin d → ℝ) (w : Σ _ : Fin d, Fin r) : 0 ≤ gap y w :=
  sub_nonneg.mpr (le_colMax y w.2 w.1)

/-- Every block has a label attaining the maximum, where `a_{j,i} = 0`. -/
theorem exists_gap_eq_zero (y : Fin r → Fin d → ℝ) (j : Fin d) : ∃ i, gap y ⟨j, i⟩ = 0 := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => y i j
  exact ⟨i, by simp only [gap, colMax, hi, sub_self]⟩

/-- `A(y) > 0` for `y ∈ W ∖ 0` (Blueprint C.3): a block with a nonzero entry sums to `0`, so its
entries are not all equal to their maximum. -/
theorem gapSum_pos {y : Fin r → Fin d → ℝ} (hy : y ∈ Wne r d) : 0 < gapSum y := by
  obtain ⟨hW, hne⟩ := hy
  obtain ⟨i, j, hij⟩ : ∃ i j, y i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun i => funext fun j => h i j)
  have hsum : ∑ i, y i j = 0 := mem_W_iff_forall.mp hW j
  obtain ⟨i', hi'⟩ : ∃ i', gap y ⟨j, i'⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have hall : ∀ i', y i' j = colMax y j := fun i' => by
      have := h i'
      simp only [gap] at this
      linarith
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have h0 : colMax y j = 0 := by
      rw [Finset.sum_congr rfl fun i' _ => hall i', sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hr
    exact hij (by rw [hall i, h0])
  exact Finset.sum_pos' (fun w _ => gap_nonneg y w)
    ⟨⟨j, i'⟩, mem_univ _, lt_of_le_of_ne (gap_nonneg _ _) (Ne.symm hi')⟩

theorem radial_nonneg (y : Fin r → Fin d → ℝ) (w : Σ _ : Fin d, Fin r) : 0 ≤ radial y w :=
  div_nonneg (gap_nonneg y w) (sum_nonneg fun w _ => gap_nonneg y w)

theorem sum_radial {y : Fin r → Fin d → ℝ} (hy : y ∈ Wne r d) : ∑ w, radial y w = 1 := by
  simp only [radial, ← Finset.sum_div]
  exact div_self (gapSum_pos hy).ne'

/-- `Φ(y)` is a point of `|K|` (Blueprint C.3). -/
theorem radial_mem_realization (hr : 2 ≤ r) {y : Fin r → Fin d → ℝ} (hy : y ∈ Wne r d) :
    Finsupp.equivFunOnFinite.symm (radial y) ∈
      (targetCx r d hr).standardGeometricComplex.space := by
  rw [TauCeti.mem_standardGeometricComplex_space_iff]
  refine ⟨fun w => radial_nonneg y w, ?_, ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact sum_radial hy
  · rw [mem_targetCx]
    refine ⟨Finsupp.support_nonempty_iff.mpr fun h0 => ?_, fun j => ?_⟩
    · have h := sum_radial hy
      have h' : ∀ w, radial y w = 0 := fun w => by
        simpa using DFunLike.congr_fun h0 w
      simp [h'] at h
    · obtain ⟨i, hi⟩ := exists_gap_eq_zero y j
      refine ⟨i, ?_⟩
      rw [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm, not_not, radial, hi,
        zero_div]

theorem continuous_colMax (j : Fin d) : Continuous fun y : Fin r → Fin d → ℝ => colMax y j :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ =>
    (continuous_apply j).comp (continuous_apply i)

theorem continuous_gap (w : Σ _ : Fin d, Fin r) :
    Continuous fun y : Fin r → Fin d → ℝ => gap y w :=
  (continuous_colMax w.1).sub ((continuous_apply w.1).comp (continuous_apply w.2))

/-- `Φ` is continuous on `W ∖ 0` (Blueprint C.3). -/
theorem continuousOn_radial :
    ContinuousOn (fun y : Fin r → Fin d → ℝ => radial y) (Wne r d) := by
  have hA : Continuous fun y : Fin r → Fin d → ℝ => gapSum y :=
    continuous_finsetSum _ fun w _ => continuous_gap w
  refine continuousOn_pi.mpr fun w => ?_
  exact (continuous_gap w).continuousOn.div hA.continuousOn fun y hy => (gapSum_pos hy).ne'

theorem colMax_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) (j : Fin d) :
    colMax (tupAct π y) j = colMax y j := by
  refine le_antisymm (sup'_le _ _ fun i _ => le_colMax y _ j) (sup'_le _ _ fun i _ => ?_)
  have h := le_colMax (tupAct π y) (π i) j
  simpa [tupAct] using h

theorem gapSum_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    gapSum (tupAct π y) = gapSum y := by
  simp only [gapSum, gap, Fintype.sum_sigma, colMax_tupAct]
  refine sum_congr rfl fun j _ => ?_
  exact Equiv.sum_comp π.symm (fun i => colMax y j - y i j)

/-- `Φ` is `𝔖_r`-equivariant: `Φ(π • y)_{(j,i)} = Φ(y)_{(j,π⁻¹ i)}` (Blueprint C.3). -/
theorem radial_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ)
    (w : Σ _ : Fin d, Fin r) : radial (tupAct π y) w = radial y ⟨w.1, π.symm w.2⟩ := by
  simp only [radial, gapSum_tupAct, gap, colMax_tupAct]
  rfl

end AdmissiblePrescribable

end
