module

public import AdmissiblePrescribable.PLTop.Surgery.Chart
public import AdmissiblePrescribable.PLTop.PLKit.FrameSteps

@[expose] public section

/-!
# The twisted `F`-domain box (C1♭)

The box of C1♭ in `F`'s domain is `ψ(t, y) = u + t e + ε Disp(t, y)`, where `Disp` is a step
frame (`exists_steps_of_blk` with `L = e`) from `[αX₀ | H_N]` to `[αY₀ | H_N^Y]`. Both legs are
then straight in box coordinates. `twistBox_injOn`: for small `ε`, `ψ` is injective on
`[-T, 1 + T] × [-1, 1]^{p-1}`. This is `injective_thin_tube` with the base `t ↦ u + t e`, so
`ψ` has a PL inverse on its image (`PLGen.exists_chart_inverse`).
-/

noncomputable section

open Set Matrix Metric

namespace AdmissiblePrescribable

variable {p p' : ℕ}

/-- The vector `e` as a one-column matrix. -/
def colOf (e : Fin p → ℝ) : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ => e i

theorem colOf_mulVec (e : Fin p → ℝ) (w : Fin 1 → ℝ) : colOf e *ᵥ w = w 0 • e := by
  ext i
  simp [colOf, mulVec, dotProduct, mul_comm]

/-- **The twisted box is injective.** -/
theorem twistBox_injOn {S : Steps p p'} (hab : ∀ k, S.a k < S.b k) {u e : Fin p → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hmar : ∀ s, ∀ N ∈ S.frames s, ∀ z w, ‖z‖ + ‖w‖ ≤ C * ‖N *ᵥ z + colOf e *ᵥ w‖) (T : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      InjOn (fun x : ℝ × (Fin p' → ℝ) => u + x.1 • e + ε • S.disp x.1 x.2)
        (Icc (-T) (1 + T) ×ˢ {z | ∀ i, |z i| ≤ 1}) := by
  have he : e ≠ 0 := by
    intro he0
    obtain ⟨N, hN, -⟩ := S.disp_mem hab 0 (z := 0) (by simp)
    have := hmar 0 N hN 0 (fun _ => 1)
    rw [colOf_mulVec, he0, smul_zero, mulVec_zero, add_zero, norm_zero, norm_zero, mul_zero,
      zero_add] at this
    have h1 : ‖(fun _ => 1 : Fin 1 → ℝ)‖ = 1 := by simp [Pi.norm_def]
    linarith
  obtain ⟨L, -, hL⟩ := S.exists_disp_lip hab
  obtain ⟨C₀, -, hC₀⟩ := S.exists_disp_le hab
  set G : ℝ → Fin p → ℝ := fun t => u + t • e
  have hGinj : InjOn G (Icc (-T) (1 + T)) := fun t _ t' _ htt => by
    have : (t - t') • e = 0 := by
      simp only [G] at htt
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel htt
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right he)
  obtain ⟨ε₀, hε₀, hinj⟩ := injective_thin_tube (box := {z : Fin p' → ℝ | ∀ i, |z i| ≤ 1})
    (D := S.disp) (𝓜 := framesL S) (G := G) (σ := id) (Lσ := 1) isCompact_Icc
    (by fun_prop) hGinj (fun b b' => by simp [Real.norm_eq_abs])
    (fun s z hz z' hz' => by
      obtain ⟨N, hN, heq⟩ := S.exists_disp_sub hab s hz hz'
      exact ⟨_, ⟨N, hN, rfl⟩, by simpa using heq⟩)
    (fun s s' z _ => hL s s' z) (fun s z hz => hC₀ s z hz) one_pos hC
    (fun b _ b' _ _ => by
      refine ⟨ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e, ?_, ?_⟩
      · simp only [G, ContinuousLinearMap.smulRight_apply]
        rw [show (1 : ℝ →L[ℝ] ℝ) (b' - b) = b' - b from rfl, sub_smul]
        abel
      · rintro _ ⟨N, hN, rfl⟩ w z
        have := hmar (id b') N hN z (fun _ => w)
        rw [colOf_mulVec] at this
        have hw : ‖(fun _ : Fin 1 => w)‖ = ‖w‖ := by
          simp [Pi.norm_def, Real.norm_eq_abs]
        rw [hw, add_comm] at this
        simpa [add_comm] using this)
  refine ⟨ε₀, hε₀, fun ε hε x hx x' hx' heq => ?_⟩
  obtain ⟨h1, h2⟩ := hinj ε hε x.1 hx.1 x'.1 hx'.1 x.2 hx.2 x'.2 hx'.2 (by
    simpa [G, add_assoc] using heq)
  exact Prod.ext h1 h2

end AdmissiblePrescribable
