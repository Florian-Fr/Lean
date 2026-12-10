module

public import AdmissiblePrescribable.PLTop.Surgery.MFrames

@[expose] public section

/-!
# The end frames of the instantiation (C1♭)

`exists_end_frames`: at an end (`X` or `Y`) with transverse affine sheets `AF`, `AG` and the core
direction `e` (`AF e ∉ range AG`), there are `M`-frames `α`, `β` (`AF α = AG β`, a basis of the
pull-back) and a complement `H` with

* the box frame `[α | H | e]` positive, and
* the fibre frame `[AF (s e) | AF H | AG]` positive.

`catV hkr z w = Sum.elim z w ∘ blkEquiv hkr` packs `(z, w)` for `catC`.
-/

noncomputable section

open Set Matrix Module

namespace AdmissiblePrescribable

/-- Packing two vectors for `catC`. -/
def catV {k r n : ℕ} (hkr : k + r = n) (z : Fin k → ℝ) (w : Fin r → ℝ) : Fin n → ℝ :=
  Sum.elim z w ∘ blkEquiv hkr

theorem catC_mulVec_catV {m k r n : ℕ} (hkr : k + r = n) (B : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ) (z : Fin k → ℝ) (w : Fin r → ℝ) :
    catC hkr B R *ᵥ catV hkr z w = B *ᵥ z + R *ᵥ w :=
  catC_mulVec hkr B R z w

theorem catV_zero {k r n : ℕ} (hkr : k + r = n) : catV hkr (0 : Fin k → ℝ) (0 : Fin r → ℝ) = 0 := by
  ext i; simp only [catV, Function.comp_apply, Pi.zero_apply]
  rcases (blkEquiv hkr) i <;> rfl

theorem catV_smul {k r n : ℕ} (hkr : k + r = n) (a : ℝ) (z : Fin k → ℝ) (w : Fin r → ℝ) :
    a • catV hkr z w = catV hkr (a • z) (a • w) := by
  ext i; simp only [catV, Function.comp_apply, Pi.smul_apply]
  rcases (blkEquiv hkr) i <;> rfl

theorem catV_add {k r n : ℕ} (hkr : k + r = n) (z z' : Fin k → ℝ) (w w' : Fin r → ℝ) :
    catV hkr z w + catV hkr z' w' = catV hkr (z + z') (w + w') := by
  ext i; simp only [catV, Function.comp_apply, Pi.add_apply]
  rcases (blkEquiv hkr) i <;> rfl

theorem catV_injective {k r n : ℕ} (hkr : k + r = n) {z z' : Fin k → ℝ} {w w' : Fin r → ℝ}
    (h : catV hkr z w = catV hkr z' w') : z = z' ∧ w = w' := by
  constructor
  · ext i
    have := congrFun h ((blkEquiv hkr).symm (Sum.inl i))
    simpa [catV] using this
  · ext i
    have := congrFun h ((blkEquiv hkr).symm (Sum.inr i))
    simpa [catV] using this

theorem norm_catV_le {k r n : ℕ} (hkr : k + r = n) {z : Fin k → ℝ} {w : Fin r → ℝ} {a : ℝ}
    (hz : ‖z‖ ≤ a) (hw : ‖w‖ ≤ a) : ‖catV hkr z w‖ ≤ a := by
  have ha : 0 ≤ a := (norm_nonneg z).trans hz
  refine (pi_norm_le_iff_of_nonneg ha).2 fun i => ?_
  simp only [catV, Function.comp_apply]
  rcases (blkEquiv hkr) i with j | j
  · exact (norm_le_pi_norm z j).trans hz
  · exact (norm_le_pi_norm w j).trans hw

theorem norm_catV_eq {k r n : ℕ} (hkr : k + r = n) (z : Fin k → ℝ) (w : Fin r → ℝ) :
    ‖catV hkr z w‖ = max ‖z‖ ‖w‖ := by
  refine le_antisymm (norm_catV_le hkr (le_max_left _ _) (le_max_right _ _)) (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have := norm_le_pi_norm (catV hkr z w) ((blkEquiv hkr).symm (Sum.inl j))
    simpa [catV] using this
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have := norm_le_pi_norm (catV hkr z w) ((blkEquiv hkr).symm (Sum.inr j))
    simpa [catV] using this

variable {p q d k n r : ℕ}

/-- **The end frames.** -/
theorem exists_end_frames (hpq : p + q = k + d) (hn : n + 1 = p) (hkr : k + r = n)
    (hd : r + 1 + q = d) (hk : 0 < k) (hr : 0 < r)
    (AF : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (AG : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (hAF : Function.Injective AF) (hAG : Function.Injective AG)
    (hsup : LinearMap.range AF ⊔ LinearMap.range AG = ⊤) {e : Fin p → ℝ}
    (he : AF e ∉ LinearMap.range AG) {s : ℝ} (hs : s ≠ 0) :
    ∃ (α : Matrix (Fin p) (Fin k) ℝ) (β : Matrix (Fin q) (Fin k) ℝ) (H : Matrix (Fin p) (Fin r) ℝ),
      Function.Injective α.mulVec ∧ Function.Injective β.mulVec ∧
      (∀ m, AF (α *ᵥ m) = AG (β *ᵥ m)) ∧
      (∀ x y, AF x = AG y → ∃ m, x = α *ᵥ m ∧ y = β *ᵥ m) ∧
      0 < (blk hn (catC hkr α H) (colOf e)).det ∧
      0 < (blk hd (LinearMap.toMatrix' AF * ncol s e H) (LinearMap.toMatrix' AG)).det := by
  obtain ⟨α₀, β₀, hα₀, hαβ₀, hpb₀⟩ := exists_M_frames AF AG hAG hsup hpq
  have hAGm : Function.Injective (LinearMap.toMatrix' AG).mulVec := by
    intro y y' h; apply hAG; simpa [LinearMap.toMatrix'_mulVec] using h
  have hmv : ∀ x, LinearMap.toMatrix' AF *ᵥ x = AF x := fun x => LinearMap.toMatrix'_mulVec AF x
  have hmvG : ∀ y, LinearMap.toMatrix' AG *ᵥ y = AG y := fun y => LinearMap.toMatrix'_mulVec AG y
  obtain ⟨X, H, hXX, hbox, hfib⟩ := exists_flipped_frames (AF := LinearMap.toMatrix' AF)
    (AG := LinearMap.toMatrix' AG) hn hkr hd hk hr hAGm hα₀
    (fun m => by rw [hmv, hmvG]; exact hαβ₀ m)
    (fun x y h => by
      rw [hmv, hmvG] at h
      obtain ⟨m, hm, -⟩ := hpb₀ x y h
      exact ⟨m, hm⟩)
    (fun y h => he ⟨y, by rw [hmv, hmvG] at h; exact h.symm⟩) hs
  have hXinv : ∀ m, X *ᵥ (X *ᵥ m) = m := fun m => by rw [mulVec_mulVec, hXX, one_mulVec]
  have hαβ : ∀ m, AF ((α₀ * X) *ᵥ m) = AG ((β₀ * X) *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hαβ₀]
  have hαinj : Function.Injective (α₀ * X).mulVec := fun m m' h => by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at h
    have := hα₀ h
    rw [← hXinv m, ← hXinv m', this]
  refine ⟨α₀ * X, β₀ * X, H, hαinj, ?_, hαβ, ?_, hbox, hfib⟩
  · intro m m' h
    apply hαinj
    apply hAF
    rw [hαβ, hαβ]
    exact congrArg AG h
  · intro x y h
    obtain ⟨m, rfl, rfl⟩ := hpb₀ x y h
    exact ⟨X *ᵥ m, by rw [← mulVec_mulVec, hXinv], by rw [← mulVec_mulVec, hXinv]⟩

end AdmissiblePrescribable
