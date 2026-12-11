module

public import TopComb.MW.PLB.Finger.Exists

@[expose] public section

/-!
# `FingerStmt` (C9b)

`TopComb.MW.L4.fingerStmt : FingerStmt`, and the strengthened form `TopComb.MW.L4.fingerStmt'` that also
gives the rest of what `FrOntoLinStmt` needs of the moving tip `K₀`: `K₀` is continuous (affine)
and maps `[-1,1]^{n₀}` into `D = closedBall z₀ ρ`. `FingerStmt` itself carries a properness clause:
`K₀` is proper in `D`, `K₀ x ∈ ∂D → x ∈ ∂[-1,1]^{n₀}`.

## Construction (files `Finger/*.lean`)

* `Map`: the finger `F' = F + τa (c − p) + τb (m − c) + τ₂ (z₀ + ρ o − m) + M (clamp_g (x − x₀))`,
  PL because every term is a PL scalar times a constant vector (2612's `PLKit`).
* `Choice`: an affine cell of each `Fᵢ` in the open cube (Baire); generic points and generic
  two-segment paths (2612's `Codim`).
* `Axes`: block coordinates of the model.
* `Setup`: the verification. Near `z₀`, sheets `0` and `1` differ in the coordinate `ax 0`
  (sheet `0`'s tip is offset by `ρ/2` there; sheet `1` lies in the coordinate plane killing it);
  far from `z₀`, a Lebesgue-number margin around `Aⱼ ∪ Γⱼ` excludes `r`-fold points.
* `Exists`: the choice of all parameters.

The model tip is `K₀ x = z₀ + ρ (σ/2 · e_{j*} + J x)`, with `j*` in block `0` and `J` a coordinate
isometry avoiding `j*`. It misses `Y` because its `j*`-coordinate is `± ρ/2 ≠ 0`.
-/

noncomputable section

namespace TopComb.MW.L4

open Set Metric Function Finger

/-- **`FingerStmt`, strengthened**: in addition, the moving tip `K₀` is continuous and maps the
cube into `D` (both needed by `FrOntoLinStmt`); its properness in `D` is the last
clause, as in `FingerStmt`. -/
theorem fingerStmt' (q d : ℕ) (n : Fin (q + 1) → ℕ) (F : CubeFamily (q + 1) d n)
    (hP : IsProperFamily F) (hPL : ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i)))
    (hRF : RFoldFree F) (hn : ∀ i, n i + 2 ≤ d) (L : LinModel q d (fun i => n i.succ)) :
    ∃ (F' : CubeFamily (q + 1) d n) (z₀ : Fin d → ℝ) (ρ : ℝ) (zc : ∀ i, Fin (n i) → ℝ) (ρc : ℝ)
      (K₀ : (Fin (n 0) → ℝ) → Fin d → ℝ),
      0 < ρ ∧ closedBall z₀ ρ ⊆ ball 0 1 ∧ 0 < ρc ∧ (∀ i, closedBall (zc i) ρc ⊆ ball 0 1) ∧
      IsProperFamily F' ∧ (∀ i, TauCeti.IsPiecewiseAffineOn (F' i) (Cube (n i))) ∧
      RFoldFree F' ∧ (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧
      (∀ i, ∀ x ∈ Cube (n i), F' i x ∈ closedBall z₀ ρ ↔ x ∈ closedBall (zc i) ρc) ∧
      (∀ i : Fin q, ∀ x ∈ closedBall (0 : Fin (n i.succ) → ℝ) 1,
        F' i.succ (zc i.succ + ρc • x) = z₀ + ρ • L.ι i x) ∧
      (∀ x ∈ closedBall (0 : Fin (n 0) → ℝ) 1, F' 0 (zc 0 + ρc • x) = K₀ x) ∧
      (∀ s ∈ Cube (n 0), L.perp (K₀ s - z₀) ≠ 0) ∧
      Continuous K₀ ∧ MapsTo K₀ (Cube (n 0)) (closedBall z₀ ρ) ∧
      (∀ s ∈ Cube (n 0), K₀ s ∈ sphere z₀ ρ → s ∈ CubeBd (n 0)) := by
  -- `q = 0` is vacuous: one map is never `1`-fold free
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exfalso
    obtain ⟨i, j, hij⟩ := hRF 0 (mem_closedBall_self zero_le_one)
    have : i = j := Fin.ext (by have := i.2; have := j.2; omega)
    exact hij (by rw [this])
  obtain ⟨S, hSF, hSe, hSo, hblk⟩ := exists_setup F hP hPL hRF hn L hq
  subst hSF
  have hρR := S.ρ_le_R
  -- the moving tip
  set K₀ : (Fin (n 0) → ℝ) → Fin d → ℝ := fun v => S.z₀ + S.ρ • (S.o 0 + embL (S.e 0) v)
    with hK₀
  have hK₀norm : ∀ v, ‖K₀ v - S.z₀‖ = S.ρ * max ‖S.o 0‖ ‖v‖ := fun v => by
    rw [hK₀, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos S.hρ,
      Setup.norm_model]
  have hFc : ∀ i, ∀ y ∈ closedBall (0 : Fin (n i) → ℝ) 1,
      S.F i y ∈ closedBall 0 1 ∧ (S.F i y ∈ sphere 0 1 ↔ y ∈ sphere 0 1) :=
    fun i y hy => ⟨(hP i).2.1 hy, (hP i).2.2 y hy⟩
  refine ⟨S.F', S.z₀, S.ρ, S.x, S.w, K₀, S.hρ, ?_, S.hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith [S.hR])).trans S.hball4
  · exact fun i => (closedBall_subset_closedBall (by linarith [S.hw])).trans (S.hxball i)
  · intro i
    refine ⟨((S.fd i).isPiecewiseAffineOn_finger (hPL i)).continuousOn, fun y hy => ?_,
      fun y hy => ?_⟩
    · exact (S.proper i (hFc i y hy)).1
    · exact (S.proper i (hFc i y hy)).2
  · exact fun i => (S.fd i).isPiecewiseAffineOn_finger (hPL i)
  · intro x hx
    exact S.rFoldFree hFc x fun i => mem_closedBall_zero_iff.2
      ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx))
  · exact fun i y hy => S.F'_eq_on_sphere i hy
  · exact fun i y hy => S.mem_D_iff i hy
  · intro l v hv
    have hv' : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.1 hv).trans (by norm_num)
    rw [S.F'_model l.succ v hv', hSo l, zero_add, L.ι_eq_embL]
    rw [show S.e l.succ = L.coord l from funext (hSe l)]
  · intro v hv
    exact S.F'_model 0 v ((mem_closedBall_zero_iff.1 hv).trans (by norm_num))
  · intro s _ h0
    have h := congrFun h0 (S.ax 0)
    have ho0 := S.ho0
    simp only [L4.LinModel.perp, hblk, ↓reduceIte, Pi.zero_apply, hK₀, add_sub_cancel_left,
      Pi.smul_apply, Pi.add_apply, embL_apply_of_forall_ne s fun k => S.he_ax 0 k, add_zero,
      smul_eq_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact S.hρ.ne' h
    · rw [h, abs_zero] at ho0
      norm_num at ho0
  · rw [hK₀]
    fun_prop
  · intro s hs
    rw [mem_closedBall, dist_eq_norm, hK₀norm]
    have := max_le ((S.norm_o 0).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      (mem_closedBall_zero_iff.1 hs)
    nlinarith [S.hρ]
  · intro s hs hsph
    rw [mem_sphere, dist_eq_norm, hK₀norm] at hsph
    have h1 : max ‖S.o 0‖ ‖s‖ = 1 := by
      have := S.hρ
      field_simp at hsph
      nlinarith [hsph]
    have h2 := S.norm_o 0
    rw [mem_sphere_zero_iff_norm]
    rcases max_choice ‖S.o 0‖ ‖s‖ with h | h <;> rw [h] at h1
    · linarith
    · exact h1

/-- **`FingerStmt` holds** (C9b). -/
theorem fingerStmt : FingerStmt := by
  intro q d n F hP hPL hRF hn L
  obtain ⟨F', z₀, ρ, zc, ρc, K₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, -, h13⟩ :=
    fingerStmt' q d n F hP hPL hRF hn L
  exact ⟨F', z₀, ρ, zc, ρc, K₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h12⟩

end TopComb.MW.L4
