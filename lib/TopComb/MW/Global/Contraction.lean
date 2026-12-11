module

public import TopComb.MW.Global.Cell
public import TopComb.MW.Global.Model
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# Contracting configurations into a star-shaped ball

Let `β ⊆ ℝ^d` be star-shaped about `q` with `closedBall q ρ ⊆ β`. The homotopy
`c_s(y) = q + ((1 - s) + s λ(y)) (y - q)`, `λ(y) = min 1 (ρ / maxᵢ ‖yᵢ - q‖)`, of
`(ℝ^d)^r − δ_r` starts at the identity, keeps `β^r − δ_r` (`contr_mem_offDiag`), and ends in
`(closedBall q ρ)^r ⊆ β^r` (`contr_one_mem`). It is used to move maps into `β^r − δ_r`, the target
of the local theorems.
-/

namespace TopComb.MW

open Set Metric

variable {r d : ℕ}

/-- `maxᵢ ‖yᵢ - q‖`. -/
noncomputable def radiusFrom (q : Fin d → ℝ) (y : Fin r → Fin d → ℝ) : ℝ := ‖fun j => y j - q‖

/-- The contraction factor `(1 - s) + s · min 1 (ρ / maxᵢ ‖yᵢ - q‖)`. -/
noncomputable def contrFactor (q : Fin d → ℝ) (ρ s : ℝ) (y : Fin r → Fin d → ℝ) : ℝ :=
  (1 - s) + s * min 1 (ρ / radiusFrom q y)

/-- The contraction `c_s`. -/
noncomputable def contr (q : Fin d → ℝ) (ρ s : ℝ) (y : Fin r → Fin d → ℝ) : Fin r → Fin d → ℝ :=
  fun i => q + contrFactor q ρ s y • (y i - q)

theorem contr_zero (q : Fin d → ℝ) (ρ : ℝ) (y : Fin r → Fin d → ℝ) : contr q ρ 0 y = y := by
  funext i; simp [contr, contrFactor]

theorem radiusFrom_pos {q : Fin d → ℝ} {y : Fin r → Fin d → ℝ} (hy : y ∈ Ydel r d) :
    0 < radiusFrom q y := by
  obtain ⟨i, j, hij⟩ := hy
  rw [radiusFrom, norm_pos_iff]
  intro h
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [Pi.zero_apply, sub_eq_zero] at hi hj
  exact hij (hi.trans hj.symm)

theorem contrFactor_pos {q : Fin d → ℝ} {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Fin r → Fin d → ℝ} (hy : y ∈ Ydel r d) : 0 < contrFactor q ρ s y := by
  have hm : 0 < min 1 (ρ / radiusFrom q y) := lt_min one_pos (div_pos hρ (radiusFrom_pos hy))
  have hm1 : min 1 (ρ / radiusFrom q y) ≤ 1 := min_le_left _ _
  unfold contrFactor
  rcases eq_or_lt_of_le hs.2 with h | h
  · subst h; simpa using hm
  · nlinarith [hs.1]

theorem contrFactor_le_one {q : Fin d → ℝ} {ρ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (y : Fin r → Fin d → ℝ) : contrFactor q ρ s y ≤ 1 := by
  have hm1 : min 1 (ρ / radiusFrom q y) ≤ 1 := min_le_left _ _
  unfold contrFactor
  nlinarith [hs.1]

theorem contr_mem_Ydel {q : Fin d → ℝ} {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Fin r → Fin d → ℝ} (hy : y ∈ Ydel r d) : contr q ρ s y ∈ Ydel r d := by
  obtain ⟨i, j, hij⟩ := hy
  refine ⟨i, j, fun h => hij ?_⟩
  have hμ := (contrFactor_pos (q := q) hρ hs ⟨i, j, hij⟩).ne'
  have h' : contrFactor q ρ s y • (y i - q) = contrFactor q ρ s y • (y j - q) :=
    add_left_cancel h
  have := smul_right_injective _ hμ h'
  simpa using this

theorem contr_mem_of_star {β : Set (Fin d → ℝ)} {q : Fin d → ℝ}
    (hstar : ∀ y ∈ β, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q y s ∈ β) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ∈ Icc (0 : ℝ) 1) {y : Fin r → Fin d → ℝ} (hy : y ∈ Ydel r d)
    (hyβ : ∀ i, y i ∈ β) (i : Fin r) : contr q ρ s y i ∈ β := by
  have h := hstar (y i) (hyβ i) _ ⟨(contrFactor_pos (q := q) hρ hs hy).le, contrFactor_le_one hs y⟩
  rw [AffineMap.lineMap_apply_module'] at h
  simpa [contr, add_comm] using h

theorem contr_one_mem {q : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin r → Fin d → ℝ}
    (hy : y ∈ Ydel r d) (i : Fin r) : contr q ρ 1 y i ∈ closedBall q ρ := by
  have hR := radiusFrom_pos (q := q) hy
  rw [mem_closedBall, dist_eq_norm]
  simp only [contr, contrFactor, sub_self, zero_add, one_mul, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (le_min zero_le_one (div_pos hρ hR).le)]
  have hyi : ‖y i - q‖ ≤ radiusFrom q y := norm_le_pi_norm (fun j => y j - q) i
  calc min 1 (ρ / radiusFrom q y) * ‖y i - q‖ ≤ ρ / radiusFrom q y * radiusFrom q y :=
        mul_le_mul (min_le_right _ _) hyi (norm_nonneg _) (div_pos hρ hR).le
    _ = ρ := div_mul_cancel₀ ρ hR.ne'

theorem continuousOn_contr (q : Fin d → ℝ) (ρ : ℝ) :
    ContinuousOn (fun p : ℝ × (Fin r → Fin d → ℝ) => contr q ρ p.1 p.2) (univ ×ˢ Ydel r d) := by
  have hR : ContinuousOn (fun p : ℝ × (Fin r → Fin d → ℝ) => ρ / radiusFrom q p.2)
      (univ ×ˢ Ydel r d) :=
    continuousOn_const.div (by unfold radiusFrom; fun_prop) fun p hp => (radiusFrom_pos hp.2).ne'
  have hf : ContinuousOn (fun p : ℝ × (Fin r → Fin d → ℝ) => contrFactor q ρ p.1 p.2)
      (univ ×ˢ Ydel r d) := by
    unfold contrFactor
    exact (continuous_const.sub continuous_fst).continuousOn.add
      (continuous_fst.continuousOn.mul (ContinuousOn.inf continuousOn_const hR))
  refine continuousOn_pi.2 fun i => ?_
  exact continuousOn_const.add (hf.smul ((continuous_apply i |>.comp continuous_snd).sub
    continuous_const).continuousOn)

/-- The contraction homotopy keeps `β^r − δ_r`. -/
theorem contr_mem_offDiag {β : Set (Fin d → ℝ)} {q : Fin d → ℝ}
    (hstar : ∀ y ∈ β, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q y s ∈ β) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ∈ Icc (0 : ℝ) 1) {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d β) :
    contr q ρ s y ∈ OffDiag r d β :=
  ⟨contr_mem_of_star hstar hρ hs hy.2 hy.1, contr_mem_Ydel hρ hs hy.2⟩

end TopComb.MW
