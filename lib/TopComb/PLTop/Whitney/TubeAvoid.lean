module

public import TopComb.PLTop.Whitney.FrameGeneric

@[expose] public section

/-!
# Avoidance by the thin tube over the core

The sweep of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the thin tube
`W b + ε Fr b z` over the core `W`. It must miss `F(b_F)` off the moved box, miss `G(b_G)` where
`F'` runs, and lie in `{h < 0}`. This file proves the general facts used for this.

* `exists_tube_avoid`, `exists_tube_neg`: where the core misses a closed set (lies in an open
  sublevel set), so does a thin tube over it (compactness).
* `tube_eq_of_injOn`: near the arc `α` of `F` the sheet `F` itself is a tube of a fixed radius
  `ρ` over the edge `σ = 0` (`F (fchart t w) = α t + D t w`); if the tube of radius `ρ` is
  injective, a point of a thinner tube on the sheet lies on the edge, at the matching point of the
  sheet.
* `dimH_bad_point_le`: the parameters `π = (c', e')` for which a point `c' + s e'` of the segment
  rail (scaled by `κ`) lies on a given Lipschitz family form a set of dimension
  `≤ dim X + dim V`. For the middle of the core and the sheets `F` (dimension `p`) and `G`
  (dimension `q`) this is `≤ d + p + 2 < 2d` (resp. `d + q + 2 < 2d`): for generic `π` the open
  bands of the core miss `F(b_F)` and `G(b_G)`.
-/

noncomputable section

open Set Metric Module
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ Z] in
/-- **A thin tube misses what its core misses.** If `W` is continuous on a compact `B` and
`W(B)` misses a closed set `S`, then `W b + ε Fr b z ∉ S` for `b ∈ B`, `‖z‖ ≤ 1`, all small `ε`
(with `Fr` bounded). -/
theorem exists_tube_avoid {E : Type*} [TopologicalSpace E] {B : Set E} (hB : IsCompact B)
    {W : E → V} (hW : ContinuousOn W B) {S : Set V} (hS : IsClosed S) (hWS : ∀ b ∈ B, W b ∉ S)
    {Fr : E → Z → V} {CF : ℝ} (hFr : ∀ b ∈ B, ∀ z ∈ closedBall (0 : Z) 1, ‖Fr b z‖ ≤ CF) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ b ∈ B, ∀ z ∈ closedBall (0 : Z) 1,
      W b + ε • Fr b z ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ h => h⟩
  have hcont : ContinuousOn (fun b => infDist (W b) S) B :=
    (continuous_infDist_pt S).comp_continuousOn hW
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_isCompact hB hcont
    fun b hb => (hS.notMem_iff_infDist_pos hSne).1 (hWS b hb)
  set CF' := max CF 0 + 1 with hCF'
  have hCF'0 : 0 < CF' := by positivity
  refine ⟨m / (2 * CF'), by positivity, fun ε hε b hb z hz hmem => ?_⟩
  have h1 : infDist (W b) S ≤ dist (W b) (W b + ε • Fr b z) := infDist_le_dist_of_mem hmem
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hε.1] at h1
  have h2 : ε * ‖Fr b z‖ ≤ m / (2 * CF') * CF' :=
    mul_le_mul hε.2 ((hFr b hb z hz).trans ((le_max_left CF 0).trans (by linarith)))
      (norm_nonneg _) (by positivity)
  have h3 : m / (2 * CF') * CF' = m / 2 := by field_simp
  have := hmle b hb
  linarith

omit [NormedSpace ℝ Z] in
/-- **A thin tube stays in an open sublevel set.** If `h` is continuous and `h ∘ W < 0` on a
compact `B`, then `h (W b + ε Fr b z) < 0` for `b ∈ B`, `‖z‖ ≤ 1`, all small `ε`. -/
theorem exists_tube_neg {E : Type*} [TopologicalSpace E] {B : Set E} (hB : IsCompact B)
    {W : E → V} (hW : ContinuousOn W B) {h : V → ℝ} (hh : Continuous h)
    (hWh : ∀ b ∈ B, h (W b) < 0) {Fr : E → Z → V} {CF : ℝ}
    (hFr : ∀ b ∈ B, ∀ z ∈ closedBall (0 : Z) 1, ‖Fr b z‖ ≤ CF) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ b ∈ B, ∀ z ∈ closedBall (0 : Z) 1,
      h (W b + ε • Fr b z) < 0 := by
  obtain ⟨ε₀, hε₀, hav⟩ := exists_tube_avoid hB hW (S := {x | 0 ≤ h x})
    (isClosed_le continuous_const hh) (fun b hb hmem => absurd (hWh b hb) (not_lt.2 hmem)) hFr
  exact ⟨ε₀, hε₀, fun ε hε b hb z hz => not_le.1 (hav ε hε b hb z hz)⟩

/-- **A thinner tube meets a tube of radius `ρ` only at matching points.** If the tube of radius
`ρ` over `W` is injective on `B × B̄(0, 1)`, a point `W b + ε Fr b z` (`ε ≤ ρ`, `‖z‖ ≤ 1`) equal
to `W b' + Fr b' w` (`‖w‖ ≤ ρ`) has `b = b'` and `w = ε z`. -/
theorem tube_eq_of_injOn {E : Type*} {B : Set E} {W : E → V} {Fr : E → Z →L[ℝ] V} {ρ : ℝ}
    (hρ : 0 < ρ) (hinj : InjOn (fun x : E × Z => W x.1 + ρ • Fr x.1 x.2) (B ×ˢ closedBall 0 1))
    {ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) {b b' : E} (hb : b ∈ B) (hb' : b' ∈ B) {z w : Z}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ ρ) (h : W b + ε • Fr b z = W b' + Fr b' w) :
    b = b' ∧ w = ε • z := by
  have e1 : W b + ρ • Fr b ((ε / ρ) • z) = W b + ε • Fr b z := by
    rw [map_smul, smul_smul, mul_div_cancel₀ _ hρ.ne']
  have e2 : W b' + ρ • Fr b' (ρ⁻¹ • w) = W b' + Fr b' w := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hm1 : (b, (ε / ρ) • z) ∈ B ×ˢ closedBall (0 : Z) 1 := ⟨hb, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ε / ρ * ‖z‖ ≤ 1 * 1 :=
          mul_le_mul ((div_le_one hρ).2 hερ) hz (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1⟩
  have hm2 : (b', ρ⁻¹ • w) ∈ B ×ˢ closedBall (0 : Z) 1 := ⟨hb', by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ),
      inv_mul_le_iff₀ hρ, mul_one]
    exact hw⟩
  have := hinj hm1 hm2 (by simp only; rw [e1, e2, h])
  simp only [Prod.mk.injEq] at this
  refine ⟨this.1, ?_⟩
  have h2 := congrArg (fun u => ρ • u) this.2
  simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, mul_div_cancel₀ _ hρ.ne'] at h2
  exact h2.symm

/-- **Generic segment points avoid a Lipschitz family.** If `κ`, `s`, `b` are Lipschitz and
bounded on `P`, the parameters `π = (c', e')` with `κ x (c' + s x e') = b x` for some `x ∈ P`
with `κ x ≠ 0` form a set of Hausdorff dimension `≤ dim X + dim V`. -/
theorem dimH_bad_point_le [FiniteDimensional ℝ V] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {P : Set X} {κ s : X → ℝ} {b : X → V} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hκ : ∀ x ∈ P, ∀ x' ∈ P, |κ x - κ x'| ≤ L * dist x x') (hκb : ∀ x ∈ P, |κ x| ≤ C)
    (hs : ∀ x ∈ P, ∀ x' ∈ P, |s x - s x'| ≤ L * dist x x') (hsb : ∀ x ∈ P, |s x| ≤ C)
    (hb : ∀ x ∈ P, ∀ x' ∈ P, ‖b x - b x'‖ ≤ L * dist x x') (hbb : ∀ x ∈ P, ‖b x‖ ≤ C) :
    dimH {π : V × V | ∃ x ∈ P, κ x ≠ 0 ∧ κ x • (π.1 + s x • π.2) = b x} ≤
      (finrank ℝ X + finrank ℝ V : ℕ) := by
  have hsub : {π : V × V | ∃ x ∈ P, κ x ≠ 0 ∧ κ x • (π.1 + s x • π.2) = b x} ⊆
      {e : V × V | ∃ x ∈ P, κ x ≠ 0 ∧ ∃ y : V,
        e = (κ x)⁻¹ • (pairOp (-(κ x * s x)) (κ x) y + (b x, 0))} := by
    rintro π ⟨x, hx, hκx, he⟩
    refine ⟨x, hx, hκx, π.2, Prod.ext ?_ ?_⟩
    · simp only [pairOp_apply, Prod.smul_fst, Prod.fst_add]
      rw [← he]
      have e1 : (κ x)⁻¹ * -(κ x * s x) = -s x := by field_simp
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hκx, one_smul, e1]
      module
    · simp only [pairOp_apply, Prod.smul_snd, Prod.snd_add, add_zero, smul_smul,
        inv_mul_cancel₀ hκx, one_smul]
  refine (dimH_mono hsub).trans ?_
  have hD : ∀ x x' : X, 0 ≤ dist x x' := fun _ _ => dist_nonneg
  refine dimH_image_inv_lin_le (L := (2 * C + 1) * L) (C := C * C + 2 * C) (by positivity)
    (by positivity) (fun x hx x' hx' => (hκ x hx x' hx').trans (by
      nlinarith [mul_nonneg (mul_nonneg hC hL) (hD x x')])) (fun x hx x' hx' => ?_)
    (fun x hx => ?_)
    (fun x hx x' hx' => ?_) (fun x hx => ?_)
  · rw [pairOp_sub]
    refine (norm_pairOp_le _ _).trans ?_
    rw [neg_sub_neg, abs_sub_comm (κ x' * s x')]
    have h1 := abs_mul_sub_mul_le (κ x) (κ x') (s x) (s x')
    have h2 := hκ x hx x' hx'
    have h3 := hs x hx x' hx'
    have h4 := hsb x hx
    have h5 := hκb x' hx'
    have h6 := hD x x'
    have h7 : |κ x - κ x'| * |s x| ≤ (L * dist x x') * C :=
      mul_le_mul h2 h4 (abs_nonneg _) (by positivity)
    have h8 : |κ x'| * |s x - s x'| ≤ C * (L * dist x x') :=
      mul_le_mul h5 h3 (abs_nonneg _) hC
    nlinarith
  · refine (norm_pairOp_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h4 := hsb x hx
    have h5 := hκb x hx
    nlinarith [abs_nonneg (κ x), abs_nonneg (s x)]
  · rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
    refine max_le ((hb x hx x' hx').trans ?_) (by have := hD x x'; positivity)
    nlinarith [mul_nonneg (mul_nonneg hC hL) (hD x x')]
  · rw [Prod.norm_def, norm_zero]
    refine max_le ((hbb x hx).trans ?_) (by positivity)
    nlinarith

end InjMove

end TopComb
