module

public import TopComb.PLTop.Whitney.SlabArc
public import TopComb.PLTop.Whitney.PlanarAvoid
public import TopComb.PLTop.Whitney.CoreBad
public import TopComb.PLTop.GenericCone

@[expose] public section

/-!
# Avoidance by the concrete core

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the rail surface
`W_π = railW 3 (coreRail α βs nf κ μ t₂ t₃ c' e')` (`PLTop/Whitney/CoreRails.lean`), with the
parameter `π = (c', e')` of the `c`-rail. Its sweep must miss `F(b_F)` off the moved box, miss
`G(b_G)` and stay in `{h < 0}`. This file reduces these three conditions to the rigid part of the
core (the arc `σ = 0`, the planar ends and the slab band, which do not depend on `π`).

* `railW_coreRail_eq_seg`: `W_π b = W_0 b + κ(b) (c' + segPos t₃ t e')` with
  `κ(t, σ) = tent (σ - 1) lam₁ t` (the `c`-rail moves along the segment `c' + segPos e'`).
* `exists_bad_core_avoid`: for `π` outside a set of dimension `≤ 2 + dim E + dim V`, a point of
  the core on a Lipschitz image `f(P)` (the sheet `F(b_F)` or `G(b_G)`) has `κ = 0`, i.e. lies on
  the rigid part (`dimH_bad_point_le`, `PLTop/Whitney/TubeAvoid.lean`).
* `rigid_eq_slab`: off the arc, the rigid part is a part of the thin slab
  `Ψ(x, y) = β x + y N x` with `0 < x < 1`, `|y| ≤ M`; `slab_mem_fset`: the thin slab meets the
  points of `F` only at `x = 0` or `x = 1` (so the rigid part meets `F(b_F)` only on the arc).
* `exists_tube_avoid_slab`: a thin tube over the core misses a closed set `S` (the points of `G`)
  except at core points of `S` with `z = 0`, if the core misses `S` on a compact part `Bm` and is
  slab-exact (with the slab frame) off `Bm`, and the slab misses `S` off its centre curve.
* `railW_near_cone`: the rail surface lies near the cone from `c` over a set `Λ` if the rails
  `A₀`, `A₂` are near points `l` of `Λ` and `A₁` near the matching points `lineMap c l θ`, and the
  slab band is near `Λ` (with `exists_tube_neg` this keeps the tube in `{h < 0}`).
-/

noncomputable section

open Set Metric Module Matrix

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The core as a family along the segment rail -/

/-- The position on the segment rail: `0` up to `t₃`, `t - t₃` in the middle, `1 - 2t₃` from
`1 - t₃` on. -/
def segPos (t₃ t : ℝ) : ℝ := min (max (t - t₃) 0) (1 - 2 * t₃)

theorem lam₂_eq_segPos {t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃) (t : ℝ) :
    lam₂ t₂ t₃ t = segPos t₃ t * lam₁ t₂ t₃ t := by
  rcases le_total t t₃ with h | h
  · obtain ⟨h1, h2⟩ := lam_of_le h₂₃ h₃ h
    rw [h1, h2, segPos, max_eq_right (by linarith), min_eq_left (by linarith), zero_mul]
  rcases le_total t (1 - t₃) with h' | h'
  · obtain ⟨h1, h2⟩ := lam_mid h₂₃ h h'
    rw [h1, h2, segPos, max_eq_left (by linarith), min_eq_left (by linarith), mul_one]
  · obtain ⟨h1, h2⟩ := lam_of_ge h₂₃ h₃ h'
    rw [h1, h2, segPos, max_eq_left (by linarith), min_eq_right (by linarith)]

theorem abs_segPos_sub_le (t₃ t t' : ℝ) : |segPos t₃ t - segPos t₃ t'| ≤ |t - t'| := by
  unfold segPos
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  ring_nf

theorem segPos_mem {t₃ : ℝ} (h₃ : t₃ ≤ 1 - t₃) (h0 : 0 ≤ t₃) (t : ℝ) :
    segPos t₃ t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- **The core along the segment rail.** -/
theorem railW_coreRail_eq_seg (α βs nf : ℝ → V) {κ μ t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃)
    (h₃ : t₃ ≤ 1 - t₃) (π : V × V) (b : ℝ × ℝ) :
    railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2) b =
      railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b +
        (tent (b.2 - 1) * lam₁ t₂ t₃ b.1) • (π.1 + segPos t₃ b.1 • π.2) := by
  rw [railW_coreRail_eq_famW α βs nf h₂₃ h₃ π b, famW, lam₂_eq_segPos h₂₃ h₃, smul_add,
    smul_smul, add_assoc]
  congr 2
  ring_nf

/-- On the rigid part the core does not depend on `π`. -/
theorem railW_coreRail_eq_zero (α βs nf : ℝ → V) {κ μ t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃)
    (h₃ : t₃ ≤ 1 - t₃) (π : V × V) {b : ℝ × ℝ} (hb : tent (b.2 - 1) * lam₁ t₂ t₃ b.1 = 0) :
    railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2) b =
      railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b := by
  rw [railW_coreRail_eq_seg α βs nf h₂₃ h₃ π b, hb, zero_smul, add_zero]

/-- **Generic `π`: the core meets a Lipschitz image only on its rigid part.** -/
theorem exists_bad_core_avoid [FiniteDimensional ℝ V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α βs nf : ℝ → V} {κ μ t₂ t₃ : ℝ}
    (h₂₃ : t₂ < t₃) (h0 : 0 ≤ t₃) (h₃ : t₃ ≤ 1 - t₃) {S : Set (ℝ × ℝ)} {L C : ℝ} (hL : 0 ≤ L)
    (hC : 0 ≤ C)
    (hW : ∀ b ∈ S, ∀ b' ∈ S, ‖railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b -
      railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b'‖ ≤ L * dist b b')
    (hWb : ∀ b ∈ S, ‖railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b‖ ≤ C)
    {P : Set E} {f : E → V} (hf : ∀ u ∈ P, ∀ u' ∈ P, ‖f u - f u'‖ ≤ L * dist u u')
    (hfb : ∀ u ∈ P, ‖f u‖ ≤ C) :
    ∃ B : Set (V × V), dimH B ≤ (2 + finrank ℝ E + finrank ℝ V : ℕ) ∧ ∀ π ∉ B, ∀ b ∈ S,
      ∀ u ∈ P, railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2) b = f u →
        tent (b.2 - 1) * lam₁ t₂ t₃ b.1 = 0 := by
  set W₀ := railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) with hW₀
  set K : ℝ := 2 + 1 / (t₃ - t₂) with hK
  have hK0 : 0 ≤ K := by have := sub_pos.2 h₂₃; positivity
  have hφ := lipschitzOnWith_phi h₂₃ (lam := lam₁ t₂ t₃)
    (fun t t' => (abs_lam_sub_le h₂₃ h0 h₃ t t').1)
    (fun t => by
      rw [abs_of_nonneg (lam_mem (t₂ := t₂) h0 h₃ t).1.1]
      exact (lam_mem (t₂ := t₂) h0 h₃ t).1.2) univ
  have hd : ∀ x x' : (ℝ × ℝ) × E, dist x.1 x'.1 ≤ dist x x' ∧ dist x.2 x'.2 ≤ dist x x' :=
    fun x x' => ⟨dist_fst_le' x x', by rw [Prod.dist_eq]; exact le_max_right _ _⟩
  set L' := 2 * L + K + 1 with hL'
  have hL'0 : 0 ≤ L' := by positivity
  set C' := 2 * C + 2 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hfin : finrank ℝ ((ℝ × ℝ) × E) = 2 + finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hB := dimH_bad_point_le (V := V) (X := (ℝ × ℝ) × E) (P := S ×ˢ P)
    (κ := fun x => tent (x.1.2 - 1) * lam₁ t₂ t₃ x.1.1) (s := fun x => segPos t₃ x.1.1)
    (b := fun x => f x.2 - W₀ x.1) hL'0 hC'0
    (fun x _ x' _ => by
      have h1 : dist (tent (x.1.2 - 1) * lam₁ t₂ t₃ x.1.1)
          (tent (x'.1.2 - 1) * lam₁ t₂ t₃ x'.1.1) ≤ K * dist x.1 x'.1 :=
        hφ.dist_le_mul _ (mem_univ _) _ (mem_univ _)
      rw [Real.dist_eq] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left (hd x x').1 hK0).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    (fun x _ => by
      rw [abs_mul, abs_of_nonneg (tent_nonneg _), abs_of_nonneg (lam_mem (t₂ := t₂) h0 h₃ _).1.1]
      have := tent_le_one (x.1.2 - 1)
      have := (lam_mem (t₂ := t₂) h0 h₃ x.1.1).1.2
      have := (lam_mem (t₂ := t₂) h0 h₃ x.1.1).1.1
      nlinarith)
    (fun x _ x' _ => by
      have h1 := abs_segPos_sub_le t₃ x.1.1 x'.1.1
      have h2 : |x.1.1 - x'.1.1| ≤ dist x x' := by
        rw [← Real.dist_eq]; exact (dist_fst_le' x.1 x'.1).trans (hd x x').1
      exact h1.trans (h2.trans (le_mul_of_one_le_left dist_nonneg (by linarith))))
    (fun x _ => by
      rw [abs_of_nonneg (segPos_mem h₃ h0 _).1]
      exact (segPos_mem h₃ h0 _).2.trans (by linarith))
    (fun x hx x' hx' => by
      rw [show f x.2 - W₀ x.1 - (f x'.2 - W₀ x'.1) = (f x.2 - f x'.2) - (W₀ x.1 - W₀ x'.1) by
        abel]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hf _ hx.2 _ hx'.2
      have h2 := hW _ hx.1 _ hx'.1
      have h3 : L * dist x.2 x'.2 ≤ L * dist x x' := mul_le_mul_of_nonneg_left (hd x x').2 hL
      have h4 : L * dist x.1 x'.1 ≤ L * dist x x' := mul_le_mul_of_nonneg_left (hd x x').1 hL
      have h5 : 0 ≤ (K + 1) * dist x x' := by positivity
      nlinarith)
    (fun x hx => by
      refine (norm_sub_le _ _).trans ?_
      have := hfb _ hx.2
      have := hWb _ hx.1
      linarith)
  rw [hfin] at hB
  refine ⟨_, hB, fun π hπ b hb u hu he => ?_⟩
  by_contra hne
  refine hπ ⟨(b, u), ⟨hb, hu⟩, hne, ?_⟩
  simp only
  rw [railW_coreRail_eq_seg α βs nf h₂₃ h₃ π b] at he
  rw [← he]
  abel

/-! ### The core near the cone -/

/-- **The rail surface near a cone.** -/
theorem railW_near_cone {A : ℕ → ℝ → V} {c : V} {Λ : Set V} {η t σ : ℝ}
    (h0 : ∃ l ∈ Λ, ∃ θ ∈ Icc (0 : ℝ) 1, dist (A 0 t) l ≤ η ∧
      dist (A 1 t) (AffineMap.lineMap c l θ) ≤ η)
    (h2 : ∃ l ∈ Λ, ∃ θ ∈ Icc (0 : ℝ) 1, dist (A 2 t) l ≤ η ∧
      dist (A 1 t) (AffineMap.lineMap c l θ) ≤ η)
    (h3 : ∀ r ∈ Icc (0 : ℝ) 1, ∃ l ∈ Λ, dist (A 2 t + r • (A 3 t - A 2 t)) l ≤ η)
    (hσ : σ ∈ Icc (0 : ℝ) 3) : ∃ w ∈ coneOver c Λ, dist (railW 3 A (t, σ)) w ≤ η := by
  -- a convex combination of near points is near the combination
  have comb : ∀ (P Q P' Q' : V) (r : ℝ), r ∈ Icc (0 : ℝ) 1 → dist P P' ≤ η → dist Q Q' ≤ η →
      dist (P + r • (Q - P)) (P' + r • (Q' - P')) ≤ η := by
    intro P Q P' Q' r hr hP hQ
    rw [dist_eq_norm] at hP hQ ⊢
    have e : P + r • (Q - P) - (P' + r • (Q' - P')) = (1 - r) • (P - P') + r • (Q - Q') := by
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hr.2]), abs_of_nonneg hr.1]
    nlinarith [hr.1, hr.2]
  have hcone : ∀ l ∈ Λ, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      l + r • (AffineMap.lineMap c l θ - l) ∈ coneOver c Λ := by
    intro l hl θ hθ r hr
    refine ⟨l, hl, 1 - r * (1 - θ), ⟨by nlinarith [hr.2, hθ.1, hθ.2, hr.1],
      by nlinarith [hr.1, hθ.2]⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    module
  rcases le_total σ 1 with hσ1 | hσ1
  · obtain ⟨l, hl, θ, hθ, hd0, hd1⟩ := h0
    rw [railW_band (j := 0) (by norm_num) A t (by norm_num; exact ⟨hσ.1, hσ1⟩), railU]
    refine ⟨_, hcone l hl θ hθ σ ⟨hσ.1, hσ1⟩, ?_⟩
    simpa using comb _ _ _ _ σ ⟨hσ.1, hσ1⟩ hd0 hd1
  rcases le_total σ 2 with hσ2 | hσ2
  · obtain ⟨l, hl, θ, hθ, hd2, hd1⟩ := h2
    rw [railW_band (j := 1) (by norm_num) A t (by norm_num; exact ⟨hσ1, hσ2⟩), railU]
    refine ⟨_, hcone l hl θ hθ (2 - σ) ⟨by linarith, by linarith⟩, ?_⟩
    have e1 : A 1 t + (σ - ((1 : ℕ) : ℝ)) • (A (1 + 1) t - A 1 t) =
        A 2 t + (2 - σ) • (A 1 t - A 2 t) := by
      norm_num; module
    rw [e1]
    exact comb _ _ _ _ (2 - σ) ⟨by linarith, by linarith⟩ hd2 hd1
  · rw [railW_band (j := 2) (by norm_num) A t (by norm_num; exact ⟨hσ2, hσ.2⟩), railU]
    obtain ⟨l, hl, hd⟩ := h3 (σ - 2) ⟨by linarith, by linarith [hσ.2]⟩
    exact ⟨l, subset_coneOver c Λ hl, by simpa using hd⟩

/-! ### The slab and the points of `F` and `G` -/

/-- **The thin slab meets the points of `F` only at its ends** `x = 0`, `x = 1`. -/
theorem slab_mem_fset {d p q : ℕ} (hpq : p + q = d) {β N : ℝ → Fin d → ℝ}
    {Fset : Set (Fin d → ℝ)} {X Y : Fin d → ℝ} {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ}
    {AG₀ AG₁ : Matrix (Fin d) (Fin q) ℝ} {u₀ u₁ : Fin q → ℝ} {e₀ : Fin p → ℝ}
    {x₁ M η δ CN : ℝ}
    (hdet₀ : (blk hpq P₀ AG₀).det ≠ 0) (hdet₁ : (blk hpq P₁ AG₁).det ≠ 0) (hu₀ : u₀ ≠ 0)
    (hu₁ : u₁ ≠ 0)
    (hβX : ∀ x ∈ Icc 0 x₁, β x = X + x • (AG₀ *ᵥ u₀) ∧ N x = P₀ *ᵥ e₀)
    (hβY : ∀ x ∈ Icc (1 - x₁) 1, β x = Y + (1 - x) • (AG₁ *ᵥ u₁) ∧ N x = P₁ *ᵥ e₀)
    (hFX : ∀ w ∈ Fset, dist w X < η → ∃ z, w = X + P₀ *ᵥ z)
    (hFY : ∀ w ∈ Fset, dist w Y < η → ∃ z, w = Y + P₁ *ᵥ z)
    (hδ : ∀ x ∈ Icc x₁ (1 - x₁), ∀ w ∈ Fset, δ ≤ dist (β x) w)
    (hNb : ∀ x ∈ Icc (0 : ℝ) 1, ‖N x‖ ≤ CN)
    (hηX : x₁ * ‖AG₀ *ᵥ u₀‖ + M * ‖P₀ *ᵥ e₀‖ < η)
    (hηY : x₁ * ‖AG₁ *ᵥ u₁‖ + M * ‖P₁ *ᵥ e₀‖ < η) (hMδ : M * CN < δ)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ M) (hmem : β x + y • N x ∈ Fset) :
    x = 0 ∨ x = 1 := by
  rcases le_or_gt x x₁ with h1 | h1
  · -- near `X`
    left
    obtain ⟨hβ, hN⟩ := hβX x ⟨hx.1, h1⟩
    rw [hβ, hN] at hmem
    have hd : dist (X + x • (AG₀ *ᵥ u₀) + y • (P₀ *ᵥ e₀)) X < η := by
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hηX
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
      gcongr
    obtain ⟨z, hz⟩ := hFX _ hmem hd
    have e1 : P₀ *ᵥ z = x • (AG₀ *ᵥ u₀) + y • (P₀ *ᵥ e₀) := by
      rw [add_assoc] at hz; exact (add_left_cancel hz).symm
    have h0 : P₀ *ᵥ (z - y • e₀) + AG₀ *ᵥ (-(x • u₀)) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_neg, mulVec_smul, e1]; abel
    have := (eq_zero_of_det_blk_ne_zero hpq hdet₀ h0).2
    rw [neg_eq_zero, smul_eq_zero] at this
    exact this.resolve_right hu₀
  rcases le_or_gt (1 - x₁) x with h2 | h2
  · -- near `Y`
    right
    obtain ⟨hβ, hN⟩ := hβY x ⟨h2, hx.2⟩
    rw [hβ, hN] at hmem
    have hd : dist (Y + (1 - x) • (AG₁ *ᵥ u₁) + y • (P₁ *ᵥ e₀)) Y < η := by
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hηY
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)]
      gcongr
      linarith
    obtain ⟨z, hz⟩ := hFY _ hmem hd
    have e1 : P₁ *ᵥ z = (1 - x) • (AG₁ *ᵥ u₁) + y • (P₁ *ᵥ e₀) := by
      rw [add_assoc] at hz; exact (add_left_cancel hz).symm
    have h0 : P₁ *ᵥ (z - y • e₀) + AG₁ *ᵥ (-((1 - x) • u₁)) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_neg, mulVec_smul, e1]; abel
    have := (eq_zero_of_det_blk_ne_zero hpq hdet₁ h0).2
    rw [neg_eq_zero, smul_eq_zero] at this
    linarith [this.resolve_right hu₁]
  · -- the middle
    exfalso
    have := hδ x ⟨h1.le, h2.le⟩ _ hmem
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at this
    have hN := hNb x hx
    nlinarith [abs_nonneg y, norm_nonneg (N x)]

theorem norm_cons_le {n : ℕ} (y : ℝ) (w : Fin n → ℝ) :
    ‖(Fin.cons y w : Fin (n + 1) → ℝ)‖ ≤ max |y| ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, Real.norm_eq_abs]; exact le_max_left _ _
  · simp only [Fin.cons_succ]; exact (norm_le_pi_norm w j).trans (le_max_right _ _)

/-- **The thin tube misses the points of `G`** except at core points of `G` with `z = 0`. -/
theorem exists_tube_avoid_slab {d p' : ℕ} {B Bm : Set (ℝ × ℝ)} (hBm : IsCompact Bm)
    {W : ℝ × ℝ → Fin d → ℝ} (hWc : ContinuousOn W Bm)
    {Fr : ℝ × ℝ → (Fin p' → ℝ) →L[ℝ] Fin d → ℝ} {CF : ℝ} (hFrb : ∀ c ∈ Bm, ‖Fr c‖ ≤ CF)
    {S : Set (Fin d → ℝ)} (hS : IsClosed S) (hWm : ∀ c ∈ Bm, W c ∉ S)
    {β : ℝ → Fin d → ℝ} {Nf : ℝ → Matrix (Fin d) (Fin (p' + 1)) ℝ} {M r₀ : ℝ} (hr₀ : 0 < r₀)
    (hMr : M ≤ r₀)
    (hslab : ∀ x ∈ Icc (0 : ℝ) 1, ∀ z : Fin (p' + 1) → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
      β x + Nf x *ᵥ z ∉ S)
    (hrig : ∀ c ∈ B, c ∉ Bm → c.2 ≠ 0 → ∃ x ∈ Icc (0 : ℝ) 1, ∃ y : ℝ, |y| ≤ M ∧
      W c = β x + y • (Nf x *ᵥ Pi.single 0 1) ∧ Fr c = tailFrame (Nf x))
    {ε' : ℝ} (hε' : 0 < ε')
    (hedge : ∀ c ∈ B, c.2 = 0 → ∀ z ∈ closedBall (0 : Fin p' → ℝ) 1, ∀ ε ∈ Ioc 0 ε',
      W c + ε • Fr c z ∈ S → z = 0 ∧ W c ∈ S) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ c ∈ B, ∀ z ∈ closedBall (0 : Fin p' → ℝ) 1,
      W c + ε • Fr c z ∈ S → z = 0 ∧ W c ∈ S := by
  obtain ⟨ε₁, hε₁, hav⟩ := exists_tube_avoid hBm hWc hS hWm (Fr := fun c z => Fr c z) (CF := CF)
    (fun c hc z hz => ((Fr c).le_opNorm z).trans (by
      have := mem_closedBall_zero_iff.1 hz
      nlinarith [hFrb c hc, norm_nonneg (Fr c)]))
  refine ⟨min ε₁ (min ε' r₀), lt_min hε₁ (lt_min hε' hr₀), fun ε hε c hc z hz hmem => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hε2 : ε ≤ ε' := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ r₀ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hcm : c ∈ Bm
  · exact absurd hmem (hav ε ⟨hε.1, hε1⟩ c hcm z hz)
  by_cases h0 : c.2 = 0
  · exact hedge c hc h0 z hz ε ⟨hε.1, hε2⟩ hmem
  obtain ⟨x, hx, y, hy, hW, hF⟩ := hrig c hc hcm h0
  have e : W c + ε • Fr c z = β x + Nf x *ᵥ Fin.cons y (ε • z) := by
    rw [hW, hF, ← map_smul, ← planeL_cons_add_tail, add_assoc]
  rw [e] at hmem
  by_cases hz0 : (Fin.cons y (ε • z) : Fin (p' + 1) → ℝ) = 0
  · have hy0 : y = 0 := by simpa using congrFun hz0 0
    have hz0' : ε • z = 0 := funext fun j => by simpa using congrFun hz0 j.succ
    refine ⟨(smul_eq_zero.1 hz0').resolve_left hε.1.ne', ?_⟩
    rw [hW, hy0, zero_smul, add_zero]
    rw [hz0, mulVec_zero, add_zero] at hmem
    exact hmem
  · exfalso
    refine hslab x hx _ hz0 ?_ hmem
    refine (norm_cons_le _ _).trans (max_le (hy.trans hMr) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
    calc ε * ‖z‖ ≤ r₀ * 1 := mul_le_mul hε3 (mem_closedBall_zero_iff.1 hz) (norm_nonneg _) hr₀.le
      _ = r₀ := mul_one r₀

/-! ### The ends of the core and its rigid part -/

/-- **Near `X` the rails are the lifted planar rails.** -/
theorem coreRail_eq_liftX {α βs nf β N : ℝ → V} {s : ℝ → ℝ} {κ μ t₂ t₃ a x₁ : ℝ} {X g n₀ : V}
    (h₃ : t₃ ≤ 1 / 2) (hs0 : ∀ t ∈ Icc a t₃, 0 ≤ s t) (hsX : ∀ t ∈ Icc a t₃, s t ≤ x₁)
    (hβs : ∀ t, βs t = β (s t)) (hnf : ∀ t, nf t = N (s t))
    (hβX : ∀ x ∈ Icc 0 x₁, β x = X + x • g ∧ N x = n₀)
    (hαX : ∀ t ∈ Icc a t₃, α t = X + (-t) • n₀) (c' e' : V) {t : ℝ} (ht : t ∈ Icc a t₃)
    {i : ℕ} (hi : i ≤ 3) :
    coreRail α βs nf κ μ t₂ t₃ c' e' i t =
      liftRails X g n₀ (c' - (1 / 2 : ℝ) • (α t₃ + (βs t₃ + depth κ μ t₃ • nf t₃)))
        (globRail s (depth κ μ) μ) (liftW t₂ t₃) i t := by
  have ht' : t ≤ 1 / 2 := by linarith [ht.2]
  have hx : s t ∈ Icc 0 x₁ := ⟨hs0 t ht, hsX t ht⟩
  have eα : α t = X + planeL g n₀ (endR t) := by
    rw [hαX t ht]; simp only [endR, ht', ↓reduceIte, planeL_apply]; simp
  have e2 : βs t + depth κ μ t • nf t = X + planeL g n₀ (s t, depth κ μ t) := by
    rw [hβs, hnf, (hβX _ hx).1, (hβX _ hx).2, planeL_apply]; simp [add_assoc]
  have e3 : βs t + (depth κ μ t + 2 * μ) • nf t =
      X + planeL g n₀ (s t, depth κ μ t + 2 * μ) := by
    rw [hβs, hnf, (hβX _ hx).1, (hβX _ hx).2, planeL_apply]; simp [add_assoc]
  interval_cases i
  · simp only [coreRail, liftRails, globRail, eα]; simp
  · simp only [coreRail, liftRails, globRail, cRail, ht.2, ↓reduceIte]
    rw [eα, e2, map_smul, map_add]
    module
  · simp only [coreRail, liftRails, globRail, e2]; simp
  · simp only [coreRail, liftRails, globRail, e3]; simp

/-- **Near `Y` the rails are the mirrored lifted planar rails.** -/
theorem coreRail_eq_liftY {α βs nf β N : ℝ → V} {s : ℝ → ℝ} {κ μ t₂ t₃ b x₁ : ℝ} {Y gY n₁ : V}
    (h₂₃ : t₂ < t₃) (h₃ : t₃ < 1 / 2) (hs1 : ∀ t ∈ Icc (1 - t₃) b, s t ≤ 1)
    (hsY : ∀ t ∈ Icc (1 - t₃) b, 1 - x₁ ≤ s t)
    (hβs : ∀ t, βs t = β (s t)) (hnf : ∀ t, nf t = N (s t))
    (hβY : ∀ x ∈ Icc (1 - x₁) 1, β x = Y + (1 - x) • gY ∧ N x = n₁)
    (hαY : ∀ t ∈ Icc (1 - t₃) b, α t = Y + (t - 1) • n₁) (c' e' : V) {t : ℝ}
    (ht : t ∈ Icc (1 - t₃) b) {i : ℕ} (hi : i ≤ 3) :
    coreRail α βs nf κ μ t₂ t₃ c' e' i t =
      liftRails Y gY n₁ (c' + (1 - 2 * t₃) • e' -
          (1 / 2 : ℝ) • (α (1 - t₃) + (βs (1 - t₃) + depth κ μ (1 - t₃) • nf (1 - t₃))))
        (fun i t => mir (globRail s (depth κ μ) μ i t)) (fun t => liftW t₂ t₃ (1 - t)) i t := by
  have ht' : ¬ t ≤ 1 / 2 := by linarith [ht.1]
  have hx : s t ∈ Icc (1 - x₁) 1 := ⟨hsY t ht, hs1 t ht⟩
  have hmid : ∀ e w : ℝ × ℝ, mir ((1 / 2 : ℝ) • (e + w)) = (1 / 2 : ℝ) • (mir e + mir w) := by
    intro e w; simp only [mir_apply]; ext <;> simp <;> ring
  have eα : ∀ t ∈ Icc (1 - t₃) b, α t = Y + planeL gY n₁ (mir (endR t)) := fun t ht => by
    have ht' : ¬ t ≤ 1 / 2 := by linarith [ht.1]
    rw [hαY t ht]; simp only [endR, ht', ↓reduceIte, mir_apply, planeL_apply]; simp
  have e2 : ∀ t ∈ Icc (1 - t₃) b, βs t + depth κ μ t • nf t =
      Y + planeL gY n₁ (mir (s t, depth κ μ t)) := fun t ht => by
    have hx : s t ∈ Icc (1 - x₁) 1 := ⟨hsY t ht, hs1 t ht⟩
    rw [hβs, hnf, (hβY _ hx).1, (hβY _ hx).2, mir_apply, planeL_apply]; simp [add_assoc]
  have e3 : βs t + (depth κ μ t + 2 * μ) • nf t =
      Y + planeL gY n₁ (mir (s t, depth κ μ t + 2 * μ)) := by
    rw [hβs, hnf, (hβY _ hx).1, (hβY _ hx).2, mir_apply, planeL_apply]; simp [add_assoc]
  interval_cases i
  · simp only [coreRail, liftRails, globRail, eα t ht]; simp
  · simp only [coreRail, liftRails, globRail, cRail, (show ¬ t ≤ t₃ by linarith [ht.1]),
      ↓reduceIte]
    rw [eα t ht, e2 t ht, hmid, map_smul, map_add]
    split_ifs with h1
    · have e : t = 1 - t₃ := le_antisymm h1 ht.1
      rw [show 1 - t = t₃ by linarith, liftW_of_ge h₂₃ le_rfl]
      subst e
      rw [eα _ ht, e2 _ ht]
      module
    · module
  · simp only [coreRail, liftRails, globRail, e2 t ht]; simp
  · simp only [coreRail, liftRails, globRail, e3]; simp

/-- The first coordinate of the global core on the bands `σ ∈ [0, 2]`. -/
theorem globCore_fst (s z : ℝ → ℝ) (μ t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 2) :
    (railW 3 (globRail s z μ) (t, σ)).1 = (endR t).1 + σ / 2 * (s t - (endR t).1) := by
  rcases le_total σ 1 with h | h
  · rw [railW_band (j := 0) (by norm_num) _ t (by norm_num; exact ⟨hσ.1, h⟩), railU]
    simp only [globRail, Nat.cast_zero, sub_zero, zero_add, Prod.fst_add, Prod.smul_fst,
      Prod.fst_sub, smul_eq_mul]
    ring
  · rw [railW_band (j := 1) (by norm_num) _ t (by norm_num; exact ⟨h, hσ.2⟩), railU]
    simp only [globRail, Nat.cast_one, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    norm_num
    ring

/-- **The rigid part off the arc is part of the thin slab**: `W b = Ψ(Θ b)` with
`Θ b = railW 3 (globRail s z μ) b` in `(0, 1) × [-M, M]`; on the slab band `Θ b` has first
coordinate `s t`, near `X` at most `x₁`, near `Y` at least `1 - x₁`. -/
theorem rigid_eq_slab {α βs nf β N : ℝ → V} {s : ℝ → ℝ}
    {κ μ t₂ t₃ a b x₁ M : ℝ} {X Y g n₀ gY n₁ : V} (hκ : 0 < κ) (hμ : 0 < μ)
    (hκt : κ + μ ≤ t₂) (h₂₃ : t₂ < t₃) (h₃ : t₃ < 1 / 2) (ha : a ≤ 0) (hb : 1 ≤ b)
    (hs : StrictMonoOn s (Icc a b)) (hs01 : ∀ t ∈ Icc a b, 0 < s t ∧ s t < 1)
    (hsX : ∀ t ∈ Icc a t₃, s t ≤ x₁) (hsY : ∀ t ∈ Icc (1 - t₃) b, 1 - x₁ ≤ s t)
    (hβs : ∀ t, βs t = β (s t)) (hnf : ∀ t, nf t = N (s t))
    (hβX : ∀ x ∈ Icc 0 x₁, β x = X + x • g ∧ N x = n₀)
    (hβY : ∀ x ∈ Icc (1 - x₁) 1, β x = Y + (1 - x) • gY ∧ N x = n₁)
    (hαX : ∀ t ∈ Icc a t₃, α t = X + (-t) • n₀)
    (hαY : ∀ t ∈ Icc (1 - t₃) b, α t = Y + (t - 1) • n₁)
    (hM : 2 * max (-a) (b - 1) + t₃ + κ + 3 * μ ≤ M) (π : V × V) {t σ : ℝ}
    (ht : t ∈ Icc a b) (hσ : σ ∈ Icc (0 : ℝ) 3) (hr : tent (σ - 1) = 0 ∨ t ≤ t₂ ∨ 1 - t₂ ≤ t)
    (h0 : σ ≠ 0) :
    railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2) (t, σ) =
        β (railW 3 (globRail s (depth κ μ) μ) (t, σ)).1 +
          (railW 3 (globRail s (depth κ μ) μ) (t, σ)).2 •
            N (railW 3 (globRail s (depth κ μ) μ) (t, σ)).1 ∧
      (railW 3 (globRail s (depth κ μ) μ) (t, σ)).1 ∈ Ioo (0 : ℝ) 1 ∧
      |(railW 3 (globRail s (depth κ μ) μ) (t, σ)).2| ≤ M ∧
      ((σ ∈ Icc (2 : ℝ) 3 ∧ (railW 3 (globRail s (depth κ μ) μ) (t, σ)).1 = s t) ∨
        (t ≤ t₂ ∧ (railW 3 (globRail s (depth κ μ) μ) (t, σ)).1 ≤ x₁) ∨
        (1 - t₂ ≤ t ∧ 1 - x₁ ≤ (railW 3 (globRail s (depth κ μ) μ) (t, σ)).1)) := by
  have hκμ : κ + μ ≤ 1 - (κ + μ) := by linarith
  have m1 := le_max_left (-a) (b - 1)
  have m2 := le_max_right (-a) (b - 1)
  have hzX : AntitoneOn (depth κ μ) (Icc a (1 / 2)) := fun t₁ h₁ t₂' h₂ h => by
    rw [depth_eq_max_lo (t := t₁) (by linarith [h₁.2]),
      depth_eq_max_lo (t := t₂') (by linarith [h₂.2])]
    exact max_le_max (by linarith) le_rfl
  have hzY : MonotoneOn (depth κ μ) (Icc (1 / 2) b) := fun t₁ h₁ t₂' h₂ h => by
    rw [depth_eq_max_hi (t := t₁) hκμ (by linarith [h₁.1]),
      depth_eq_max_hi (t := t₂') hκμ (by linarith [h₂.1])]
    exact max_le_max le_rfl (by linarith)
  have hzX' : ∀ t ∈ Icc a (1 / 2), 0 < depth κ μ t + t := fun t ht => by
    rw [depth_eq_max_lo (by linarith [ht.2])]
    linarith [le_max_left (κ - t) (-μ)]
  have hzY' : ∀ t ∈ Icc (1 / 2) b, 0 < depth κ μ t + (1 - t) := fun t ht => by
    rw [depth_eq_max_hi hκμ (by linarith [ht.1])]
    linarith [le_max_right (-μ) (t - (1 - κ))]
  have hzt := abs_depth_le hκ.le hμ.le ha ht
  obtain ⟨-, hΘb⟩ := injOn_globCore hμ ha hb hs hs01 hzX hzY hzX' hzY'
  set Θ := railW 3 (globRail s (depth κ μ) μ) with hΘdef
  have hst := hs01 t ht
  have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 (Ne.symm h0)
  have hlam : tent ((t, σ).2 - 1) * lam₁ t₂ t₃ (t, σ).1 = 0 := by
    simp only
    rcases hr with hr | hr | hr
    · rw [hr, zero_mul]
    · rw [(lam_of_le h₂₃ (by linarith) (by linarith)).1, liftW_of_le h₂₃ hr, mul_zero]
    · rw [(lam_of_ge h₂₃ (by linarith) (by linarith)).1, liftW_of_le h₂₃ (by linarith),
        mul_zero]
  rw [railW_coreRail_eq_zero α βs nf h₂₃ (by linarith) π hlam]
  rcases le_or_gt t t₂ with h | h
  · -- near `X`
    have htX : t ∈ Icc a t₃ := ⟨ht.1, by linarith⟩
    have ht2 : t ≤ 1 / 2 := by linarith
    obtain ⟨hx, hy⟩ := (hΘb t ht σ hσ).1 ht2
    have hxpos : 0 < (Θ (t, σ)).1 := by
      rcases le_total σ 2 with h2 | h2
      · rw [hΘdef, globCore_fst s _ μ t ⟨hσ.1, h2⟩]
        simp only [endR, ht2, ↓reduceIte]
        have := hst.1
        positivity
      · rw [hΘdef, globCore_high s _ μ t ⟨h2, hσ.2⟩]; exact hst.1
    have hx' : (Θ (t, σ)).1 ∈ Icc 0 x₁ := ⟨hx.1, hx.2.trans (hsX t htX)⟩
    refine ⟨?_, ⟨hxpos, hx.2.trans_lt hst.2⟩, ?_, .inr (.inl ⟨h, hx'.2⟩)⟩
    · rw [railW_congr (A' := liftRails X g n₀ _ (globRail s (depth κ μ) μ) (liftW t₂ t₃))
        fun i hi => coreRail_eq_liftX h₃.le (fun t ht => (hs01 t ⟨ht.1, by linarith [ht.2]⟩).1.le)
          hsX hβs hnf hβX hαX 0 0 htX hi,
        railW_lift (by norm_num) _ _ _ _ _ _ (by simpa using hσ), liftW_of_le h₂₃ h, mul_zero,
        zero_smul, add_zero, (hβX _ hx').1, (hβX _ hx').2, planeL_apply, add_assoc]
    · have : |t| ≤ max (-a) (b - 1) + t₂ := abs_le.2 ⟨by linarith [ht.1], by linarith⟩
      linarith
  rcases le_or_gt (1 - t₂) t with h' | h'
  · -- near `Y`
    have htY : t ∈ Icc (1 - t₃) b := ⟨by linarith, ht.2⟩
    have ht2 : 1 / 2 < t := by linarith
    obtain ⟨hx, hy⟩ := (hΘb t ht σ hσ).2 ht2
    have hxlt : (Θ (t, σ)).1 < 1 := by
      rcases le_total σ 2 with h2 | h2
      · rw [hΘdef, globCore_fst s _ μ t ⟨hσ.1, h2⟩]
        simp only [endR, not_le.2 ht2, ↓reduceIte]
        have := hst.2
        nlinarith
      · rw [hΘdef, globCore_high s _ μ t ⟨h2, hσ.2⟩]; exact hst.2
    have hx' : (Θ (t, σ)).1 ∈ Icc (1 - x₁) 1 := ⟨(hsY t htY).trans hx.1, hx.2⟩
    refine ⟨?_, ⟨hst.1.trans_le hx.1, hxlt⟩, ?_, .inr (.inr ⟨h', hx'.1⟩)⟩
    · rw [railW_congr (A' := liftRails Y gY n₁ _ (fun i t => mir (globRail s (depth κ μ) μ i t))
          (fun t => liftW t₂ t₃ (1 - t)))
        fun i hi => coreRail_eq_liftY h₂₃ h₃ (fun t ht => (hs01 t ⟨by linarith [ht.1], ht.2⟩).2.le)
          hsY hβs hnf hβY hαY 0 0 htY hi,
        railW_lift (by norm_num) _ _ _ _ _ _ (by simpa using hσ)]
      have hmir : railW 3 (fun i t => mir (globRail s (depth κ μ) μ i t)) (t, σ) =
          mir (Θ (t, σ)) :=
        railW_affine (by norm_num) ((1 : ℝ), (0 : ℝ)) mirL _ (b := (t, σ)) (by simpa using hσ)
      simp only
      rw [hmir, liftW_of_le h₂₃ (by linarith), mul_zero, zero_smul, add_zero,
        (hβY _ hx').1, (hβY _ hx').2, planeL_apply, mir_apply, add_assoc]
    · have : |1 - t| ≤ max (-a) (b - 1) + t₂ := abs_le.2 ⟨by linarith [ht.2], by linarith⟩
      linarith
  -- the slab band
  have hσ2 := eq_two_le_of_tent hσ h0 (by
    rcases hr with hr | hr | hr
    · exact hr
    · exact absurd hr (not_le.2 h)
    · exact absurd hr (not_le.2 h'))
  have hΘ : Θ (t, σ) = (s t, depth κ μ t + 2 * μ * (σ - 2)) := globCore_high s _ μ t hσ2
  refine ⟨?_, ?_, ?_, .inl ⟨hσ2, by rw [hΘ]⟩⟩
  · rw [hΘ, railW_band (j := 2) (by norm_num) _ t (by norm_num; exact hσ2), railU]
    simp only [coreRail, hβs, hnf, Nat.cast_ofNat]
    module
  · rw [hΘ]; exact hst
  · rw [hΘ]
    simp only
    have : 2 * μ * (σ - 2) ≤ 2 * μ := by nlinarith [hσ2.2]
    have : 0 ≤ 2 * μ * (σ - 2) := by nlinarith [hσ2.1]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg this]; linarith)

end InjMove

end TopComb
