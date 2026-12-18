module

public import TopComb.PLTop.Whitney.InjTube

@[expose] public section

/-!
# The injective move from the data

`InjParams.exists_move`: for the data `InjSetup` and the scale `InjParams`
(`PLTop/Whitney/InjSetup.lean`), some map `F'` is continuous and injective on `A`, equal to `F`
where `h ∘ F = 0`, has `h ∘ F' ≤ 0` on `A`, and misses `G(K)`. It is the sweep across the thin
tube over the generic core (`InjParams.exists_tube`, `exists_sweep`): the core meets `F(A)` only on
its edge (generic part by `exists_bad_core_avoid`, rigid part by `rigid_eq_slab` and
`slab_mem_fset`); the thin tube misses `G(K)` off the core points of `G(K)`
(`exists_tube_avoid_slab`), and the points of the sweep with `w = 0` are core points off `G(K)`;
the core lies near the cone over the Whitney circle (`railW_near_cone`, `InjParams.near_cone`), so
the thin tube lies in `{h < 0}` (`exists_tube_neg`).
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

theorem rigid_of_lam {t₂ t₃ σ t : ℝ} (h₂₃ : t₂ < t₃) (h : tent (σ - 1) * lam₁ t₂ t₃ t = 0) :
    tent (σ - 1) = 0 ∨ t ≤ t₂ ∨ 1 - t₂ ≤ t := by
  rcases mul_eq_zero.1 h with h | h
  · exact .inl h
  right
  have pos : ∀ x, t₂ < x → 0 < liftW t₂ t₃ x := fun x hx => by
    unfold liftW
    exact lt_max_of_lt_right (lt_min one_pos (div_pos (by linarith) (by linarith)))
  unfold lam₁ at h
  by_contra hc
  push Not at hc
  have := lt_min (pos t hc.1) (pos (1 - t) (by linarith [hc.2]))
  linarith

namespace InjParams

variable {d p' q : ℕ} {S : InjSetup d p' q} (P : InjParams S)

/-- The rigid part of the core is part of the thin slab (`rigid_eq_slab` for the data). -/
theorem rigid (π : (Fin d → ℝ) × (Fin d → ℝ)) {t σ : ℝ} (ht : t ∈ Icc P.a₀ P.b₀)
    (hσ : σ ∈ Icc (0 : ℝ) 3) (hr : tent (σ - 1) = 0 ∨ t ≤ P.t₂ ∨ 1 - P.t₂ ≤ t) (h0 : σ ≠ 0) :
    railW 3 (P.rails π) (t, σ) =
        S.β (P.Θ (t, σ)).1 + (P.Θ (t, σ)).2 • (S.Nf (P.Θ (t, σ)).1 *ᵥ e₀ p') ∧
      (P.Θ (t, σ)).1 ∈ Ioo (0 : ℝ) 1 ∧ |(P.Θ (t, σ)).2| ≤ P.M ∧
      ((σ ∈ Icc (2 : ℝ) 3 ∧ (P.Θ (t, σ)).1 = P.s t) ∨ (t ≤ P.t₂ ∧ (P.Θ (t, σ)).1 ≤ P.x₁) ∨
        (1 - P.t₂ ≤ t ∧ 1 - P.x₁ ≤ (P.Θ (t, σ)).1)) :=
  rigid_eq_slab (β := S.β) (N := fun x => S.Nf x *ᵥ e₀ p') P.κ_pos P.μ_pos P.κμ_le P.t₂_lt
    P.t₃_lt P.a₀_neg.le P.b₀_gt.le P.s_mono (fun t ht => P.s_mem ht)
    (fun t ht => P.s_le_x₁ (by linarith [ht.2, P.t₃_pos])) (fun t ht => P.s_ge (by
      linarith [ht.1, P.t₃_pos])) (fun _ => rfl) (fun _ => rfl) (fun x hx => P.βX hx)
    (fun x hx => P.βY hx) (fun t ht => P.αX ⟨ht.1, by linarith [ht.2, P.t₃_pos]⟩)
    (fun t ht => P.αY ⟨by linarith [ht.1, P.t₃_pos], ht.2⟩) P.core_M π ht hσ hr h0

theorem norm_n₀ : ‖S.P₀ *ᵥ e₀ p'‖ ≤ S.L := by
  rw [← (S.hβX 0 ⟨le_rfl, S.hxX.le⟩).2]; exact norm_N_le (S := S) 0

theorem norm_n₁ : ‖S.P₁ *ᵥ e₀ p'‖ ≤ S.L := by
  rw [← (S.hβY 1 ⟨by linarith [S.hxX], le_rfl⟩).2]; exact norm_N_le (S := S) 1

/-- Near `X` the rails `0`, `2` are near `X`. -/
theorem near_X (π : (Fin d → ℝ) × (Fin d → ℝ)) {t : ℝ} (ht : t ∈ Icc P.a₀ (2 * P.t₃)) :
    ‖P.rails π 0 t - S.X‖ ≤ P.M * S.L ∧ ‖P.rails π 2 t - S.X‖ ≤ S.δh / 16 + P.M * S.L := by
  have htI : t ∈ Icc P.a₀ P.b₀ := ⟨ht.1, by linarith [ht.2, P.two_t₃_le, S.hT₀4, P.b₀_gt]⟩
  have hn := norm_n₀ (S := S)
  have hL := S.hL
  have hM := P.hM
  have hx := P.βX ⟨(P.s_pos ht.1).le, P.s_le_x₁ ht.2⟩
  have hd := P.depth_mem htI
  have hst := P.s_mem htI
  have ht' : |t| ≤ P.M := abs_le.2 ⟨by unfold a₀ at ht; linarith [ht.1],
    by unfold t₃ at ht; linarith [ht.2]⟩
  constructor
  · simp only [rails, coreRail]
    rw [P.αX ht, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul ht' hn (norm_nonneg _) hM.le
  · simp only [rails, coreRail, βs, nf]
    rw [hx.1, hx.2, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hst.1]
    have h1 : P.s t * ‖S.AG₀ *ᵥ S.u₀‖ ≤ P.x₁ * (‖S.AG₀ *ᵥ S.u₀‖ + ‖S.AG₁ *ᵥ S.u₁‖) :=
      mul_le_mul (P.s_le_x₁ ht.2) (by linarith [norm_nonneg (S.AG₁ *ᵥ S.u₁)]) (norm_nonneg _)
        P.hx₁.le
    have h2 : |depth P.κ P.μ t| * ‖S.P₀ *ᵥ e₀ p'‖ ≤ P.M * S.L :=
      mul_le_mul (hd.trans (by linarith)) hn (norm_nonneg _) hM.le
    linarith [P.hx₁h]

/-- Near `Y` the rails `0`, `2` are near `Y`. -/
theorem near_Y (π : (Fin d → ℝ) × (Fin d → ℝ)) {t : ℝ} (ht : t ∈ Icc (1 - 2 * P.t₃) P.b₀) :
    ‖P.rails π 0 t - S.Y‖ ≤ P.M * S.L ∧ ‖P.rails π 2 t - S.Y‖ ≤ S.δh / 16 + P.M * S.L := by
  have htI : t ∈ Icc P.a₀ P.b₀ := ⟨by linarith [ht.1, P.two_t₃_le, S.hT₀4, P.a₀_neg], ht.2⟩
  have hn := norm_n₁ (S := S)
  have hL := S.hL
  have hM := P.hM
  have hx := P.βY ⟨P.s_ge ht.1, (P.s_lt ht.2).le⟩
  have hd := P.depth_mem htI
  have hst := P.s_mem htI
  have ht' : |t - 1| ≤ P.M := abs_le.2 ⟨by unfold t₃ at ht; linarith [ht.1],
    by unfold b₀ at ht; linarith [ht.2]⟩
  constructor
  · simp only [rails, coreRail]
    rw [P.αY ht, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ht' hn (norm_nonneg _) hM.le
  · simp only [rails, coreRail, βs, nf]
    rw [hx.1, hx.2, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith [hst.2] : (0 : ℝ) < 1 - P.s t)]
    have h1 : (1 - P.s t) * ‖S.AG₁ *ᵥ S.u₁‖ ≤ P.x₁ * (‖S.AG₀ *ᵥ S.u₀‖ + ‖S.AG₁ *ᵥ S.u₁‖) :=
      mul_le_mul (by linarith [P.s_ge ht.1]) (by linarith [norm_nonneg (S.AG₀ *ᵥ S.u₀)])
        (norm_nonneg _) P.hx₁.le
    have h2 : |depth P.κ P.μ t| * ‖S.P₁ *ᵥ e₀ p'‖ ≤ P.M * S.L :=
      mul_le_mul (hd.trans (by linarith)) hn (norm_nonneg _) hM.le
    linarith [P.hx₁h]

theorem lift_near {X c c₁ x y m₀ : Fin d → ℝ} {l ε ρ : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hx : ‖x - X‖ ≤ ε) (hy : ‖y - X‖ ≤ ε) (hm : ‖m₀ - X‖ ≤ ε) (hc : ‖c₁ - c‖ ≤ ρ) :
    dist ((1 / 2 : ℝ) • (x + y) + l • (c₁ - m₀)) (AffineMap.lineMap c X (1 - l)) ≤
      ε + ρ + ε := by
  rw [dist_eq_norm, AffineMap.lineMap_apply_module]
  have e : (1 / 2 : ℝ) • (x + y) + l • (c₁ - m₀) - ((1 - (1 - l)) • c + (1 - l) • X) =
      (1 / 2 : ℝ) • ((x - X) + (y - X)) + l • (c₁ - c) - l • (m₀ - X) := by module
  rw [e]
  have hl1 := hl.1
  have hl2 := hl.2
  have n1 : ‖(1 / 2 : ℝ) • ((x - X) + (y - X))‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have := norm_add_le (x - X) (y - X); linarith
  have n2 : ‖l • (c₁ - c)‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl2).trans hc
  have n3 : ‖l • (m₀ - X)‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl2).trans hm
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)

/-- **The core lies near the cone over the Whitney circle.** -/
theorem near_cone {π : (Fin d → ℝ) × (Fin d → ℝ)} (hπ : π ∈ ball (S.c, 0) (S.δh / 16))
    {b : ℝ × ℝ} (hb : b ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3) :
    ∃ w ∈ coneOver S.c S.Λ, dist (railW 3 (P.rails π) b) w ≤ S.δh / 2 := by
  rcases b with ⟨t, σ⟩
  rcases hb with ⟨ht, hσ⟩
  simp only at ht hσ
  have hπ' := mem_ball_iff_norm.1 hπ
  have hπ1 : ‖π.1 - S.c‖ < S.δh / 16 := (norm_fst_le _).trans_lt hπ'
  have hπ2 : ‖π.2‖ < S.δh / 16 := by
    have := (norm_snd_le (π - (S.c, 0))).trans_lt hπ'; simpa using this
  have hML : P.M * S.L < S.δh / 16 := by nlinarith [P.hMh, P.hM]
  have hL := S.hL
  have h3p := P.t₃_pos
  have h3' : P.t₃ ≤ 1 / 16 := by unfold t₃; linarith [P.M_le_quarter]
  have h23 := P.t₂_lt
  have hδ := S.hδh
  -- the slab band
  have h3 : ∀ r ∈ Icc (0 : ℝ) 1, ∃ l ∈ S.Λ,
      dist (P.rails π 2 t + r • (P.rails π 3 t - P.rails π 2 t)) l ≤ S.δh / 2 := by
    intro r hr
    obtain ⟨l, hl, hd⟩ := S.hβΛ (P.s t) ⟨(P.s_pos ht.1).le, (P.s_lt ht.2).le⟩
    refine ⟨l, hl, (dist_triangle _ (S.β (P.s t)) _).trans ?_⟩
    have e : P.rails π 2 t + r • (P.rails π 3 t - P.rails π 2 t) - S.β (P.s t) =
        (depth P.κ P.μ t + 2 * P.μ * r) • P.nf t := by
      simp only [rails, coreRail, βs]; module
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs]
    have hd' := P.depth_mem ht
    have hr' : |depth P.κ P.μ t + 2 * P.μ * r| ≤ P.M := by
      have : P.μ = P.M / 16 := rfl
      have a1 := abs_add_le (depth P.κ P.μ t) (2 * P.μ * r)
      have a2 : |2 * P.μ * r| = 2 * P.μ * r := abs_of_nonneg (by have := P.μ_pos; nlinarith [hr.1])
      have a3 : 2 * P.μ * r ≤ 2 * P.μ := by nlinarith [hr.2, P.μ_pos]
      linarith [P.hM]
    have := mul_le_mul hr' (norm_N_le (S := S) (P.s t)) (norm_nonneg _) P.hM.le
    simp only [nf] at this ⊢
    linarith
  have hε : P.M * S.L ≤ S.δh / 16 + P.M * S.L := by linarith
  rcases le_or_gt t P.t₃ with htX | htX
  · -- near `X`
    have hX := P.near_X π ⟨ht.1, by linarith⟩
    have hX₃ := P.near_X π (t := P.t₃) ⟨P.a₀_neg.le.trans h3p.le, by linarith⟩
    have hl := liftW_mem (t₂ := P.t₂) (t₃ := P.t₃) t
    have hr1 : P.rails π 1 t = (1 / 2 : ℝ) • (P.rails π 0 t + P.rails π 2 t) +
        liftW P.t₂ P.t₃ t • (π.1 - P.mX) := by
      simp only [rails, coreRail, cRail, htX, ↓reduceIte]; rfl
    have hm : ‖(1 / 2 : ℝ) • (P.rails π 0 P.t₃ + P.rails π 2 P.t₃) - S.X‖ ≤
        S.δh / 16 + P.M * S.L := by
      rw [show (1 / 2 : ℝ) • (P.rails π 0 P.t₃ + P.rails π 2 P.t₃) - S.X =
        (1 / 2 : ℝ) • ((P.rails π 0 P.t₃ - S.X) + (P.rails π 2 P.t₃ - S.X)) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have := norm_add_le (P.rails π 0 P.t₃ - S.X) (P.rails π 2 P.t₃ - S.X)
      linarith [hX₃.1, hX₃.2]
    have hd1 := lift_near (c := S.c) (c₁ := π.1) (m₀ := P.mX) hl (hX.1.trans hε) hX.2 hm hπ1.le
    rw [← hr1] at hd1
    refine railW_near_cone ⟨S.X, S.hXΛ, 1 - liftW P.t₂ P.t₃ t, ⟨by linarith [hl.2],
      by linarith [hl.1]⟩, ?_, ?_⟩ ⟨S.X, S.hXΛ, 1 - liftW P.t₂ P.t₃ t, ⟨by linarith [hl.2],
      by linarith [hl.1]⟩, ?_, ?_⟩ h3 hσ
    · rw [dist_eq_norm]; linarith [hX.1]
    · linarith
    · rw [dist_eq_norm]; linarith [hX.2]
    · linarith
  rcases le_or_gt t (1 - P.t₃) with htY | htY
  · -- the middle
    have hr1 : P.rails π 1 t = π.1 + (t - P.t₃) • π.2 := by
      simp only [rails, coreRail]; exact cRail_mid h23 _ _ ⟨htX.le, htY⟩
    have hd1 : dist (P.rails π 1 t) (AffineMap.lineMap S.c S.c (0 : ℝ)) ≤ S.δh / 8 := by
      rw [AffineMap.lineMap_apply_zero, hr1, dist_eq_norm,
        show π.1 + (t - P.t₃) • π.2 - S.c = (π.1 - S.c) + (t - P.t₃) • π.2 by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have : |t - P.t₃| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [norm_nonneg π.2]
    obtain ⟨l₀, hl₀, hd₀⟩ := S.hαΛ t (P.Icc_core_T ht)
    obtain ⟨l₂, hl₂, hd₂⟩ := S.hβΛ (P.s t) ⟨(P.s_pos ht.1).le, (P.s_lt ht.2).le⟩
    have hd2 : dist (P.rails π 2 t) l₂ ≤ S.δh / 2 := by
      refine (dist_triangle _ (S.β (P.s t)) _).trans ?_
      have e : P.rails π 2 t - S.β (P.s t) = depth P.κ P.μ t • P.nf t := by
        simp only [rails, coreRail, βs]; abel
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs]
      have := mul_le_mul (P.depth_mem ht) (norm_N_le (S := S) (P.s t)) (norm_nonneg _)
        (by linarith [P.hM])
      simp only [nf] at this ⊢
      nlinarith [P.hM]
    refine railW_near_cone ⟨l₀, hl₀, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      ⟨l₂, hl₂, 0, ⟨le_rfl, zero_le_one⟩, hd2, ?_⟩ h3 hσ
    · simp only [rails, coreRail]; exact hd₀.le.trans (by linarith)
    · rw [AffineMap.lineMap_apply_zero] at hd1 ⊢; linarith
    · rw [AffineMap.lineMap_apply_zero] at hd1 ⊢; linarith
  · -- near `Y`
    have hY := P.near_Y π ⟨by linarith, ht.2⟩
    have hY₃ := P.near_Y π (t := 1 - P.t₃) ⟨by linarith, by linarith [P.b₀_gt]⟩
    have hl := liftW_mem (t₂ := P.t₂) (t₃ := P.t₃) (1 - t)
    have hr1 : P.rails π 1 t = (1 / 2 : ℝ) • (P.rails π 0 t + P.rails π 2 t) +
        liftW P.t₂ P.t₃ (1 - t) • (π.1 + (1 - 2 * P.t₃) • π.2 - P.mY) := by
      simp only [rails, coreRail, cRail, show ¬ t ≤ P.t₃ by linarith,
        show ¬ t ≤ 1 - P.t₃ by linarith, ↓reduceIte]; rfl
    have hm : ‖(1 / 2 : ℝ) • (P.rails π 0 (1 - P.t₃) + P.rails π 2 (1 - P.t₃)) - S.Y‖ ≤
        S.δh / 16 + P.M * S.L := by
      rw [show (1 / 2 : ℝ) • (P.rails π 0 (1 - P.t₃) + P.rails π 2 (1 - P.t₃)) - S.Y =
        (1 / 2 : ℝ) • ((P.rails π 0 (1 - P.t₃) - S.Y) + (P.rails π 2 (1 - P.t₃) - S.Y)) by
          module, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have := norm_add_le (P.rails π 0 (1 - P.t₃) - S.Y) (P.rails π 2 (1 - P.t₃) - S.Y)
      linarith [hY₃.1, hY₃.2]
    have hc1 : ‖π.1 + (1 - 2 * P.t₃) • π.2 - S.c‖ ≤ S.δh / 8 := by
      rw [show π.1 + (1 - 2 * P.t₃) • π.2 - S.c = (π.1 - S.c) + (1 - 2 * P.t₃) • π.2 by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 - 2 * P.t₃ by linarith)]
      nlinarith [norm_nonneg π.2]
    have hd1 := lift_near (c := S.c) (m₀ := P.mY) hl (hY.1.trans hε) hY.2 hm hc1
    rw [← hr1] at hd1
    refine railW_near_cone ⟨S.Y, S.hYΛ, 1 - liftW P.t₂ P.t₃ (1 - t), ⟨by linarith [hl.2],
      by linarith [hl.1]⟩, ?_, ?_⟩ ⟨S.Y, S.hYΛ, 1 - liftW P.t₂ P.t₃ (1 - t),
      ⟨by linarith [hl.2], by linarith [hl.1]⟩, ?_, ?_⟩ h3 hσ
    · rw [dist_eq_norm]; linarith [hY.1]
    · linarith
    · rw [dist_eq_norm]; linarith [hY.2]
    · linarith

/-- Where the sweep leaves the arc with `w = 0`, the rigid core has positive depth. -/
theorem Θ_snd_pos {t σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 3)
    (h : σ = 3 ∨ t < 0 ∨ 1 < t) : 0 < (P.Θ (t, σ)).2 := by
  have hκ := P.κ_pos
  have hμ := P.μ_pos
  have hκμ : P.κ + P.μ ≤ 1 - (P.κ + P.μ) := by linarith [P.κμ_le, P.t₂_lt, P.t₃_lt]
  have hdge : -P.μ ≤ depth P.κ P.μ t := by
    unfold depth; split_ifs with h1 h2 <;> linarith
  rcases le_total σ 2 with h2 | h2
  · rcases h with h | h | h
    · linarith
    · have hd : depth P.κ P.μ t = P.κ - t := depth_of_le (by linarith)
      rw [Θ, globCore_snd _ _ _ _ ⟨hσ.1.le, h2⟩, hd]
      simp only [endR, show t ≤ 1 / 2 by linarith, ↓reduceIte]
      nlinarith [hσ.1]
    · have hd : depth P.κ P.μ t = t - (1 - P.κ) := depth_of_ge hκμ (by linarith)
      rw [Θ, globCore_snd _ _ _ _ ⟨hσ.1.le, h2⟩, hd]
      simp only [endR, show ¬ t ≤ 1 / 2 by linarith, ↓reduceIte]
      nlinarith [hσ.1]
  · rw [Θ, globCore_high _ _ _ _ ⟨h2, hσ.2⟩]
    simp only
    rcases h with h | h | h
    · subst h; linarith
    · have hd : depth P.κ P.μ t = P.κ - t := depth_of_le (by linarith)
      rw [hd]; nlinarith
    · have hd : depth P.κ P.μ t = t - (1 - P.κ) := depth_of_ge hκμ (by linarith)
      rw [hd]; nlinarith

/-- A rigid core point off the arc with nonzero depth is not a point of `G`. -/
theorem rigid_notMem_G (π : (Fin d → ℝ) × (Fin d → ℝ)) {t σ : ℝ} (ht : t ∈ Icc P.a₀ P.b₀)
    (hσ : σ ∈ Icc (0 : ℝ) 3) (hr : tent (σ - 1) = 0 ∨ t ≤ P.t₂ ∨ 1 - P.t₂ ≤ t) (h0 : σ ≠ 0)
    (hy : (P.Θ (t, σ)).2 ≠ 0) : railW 3 (P.rails π) (t, σ) ∉ S.G '' S.K := by
  obtain ⟨e, hx, hy', -⟩ := P.rigid π ht hσ hr h0
  rw [e, ← mulVec_smul]
  refine S.hslab _ ⟨hx.1.le, hx.2.le⟩ _ (fun h => hy ?_) ?_
  · have := congrFun h 0; simpa using this
  · rw [norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]; exact hy'.trans P.hMr

set_option maxHeartbeats 4000000 in
include P in
/-- **The injective move from the data.** See the module docstring. -/
theorem exists_move : ∃ F' : (Fin (p' + 1) → ℝ) → Fin d → ℝ,
    ContinuousOn F' S.A ∧ InjOn F' S.A ∧ (∀ u ∈ S.A, S.h (S.F u) = 0 → F' u = S.F u) ∧
    (∀ u ∈ S.A, S.h (F' u) ≤ 0) ∧ (∀ u ∈ S.A, ∀ v ∈ S.K, F' u ≠ S.G v) := by
  classical
  have hδ := S.hδh
  have hM := P.hM
  have h23 := P.t₂_lt
  have h3p := P.t₃_pos
  have h3' : P.t₃ ≤ 1 / 16 := by unfold t₃; linarith [P.M_le_quarter]
  obtain ⟨π, v, hπb, htube, hFav, hGav, hWc⟩ := P.exists_tube (ρπ := S.δh / 16) (by positivity)
  set W := railW 3 (P.rails π) with hW
  set Fr := P.frame v with hFr
  set R := Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  set A := P.M / 16 with hA
  have hA0 : 0 < A := by positivity
  have ha₀ : P.a₀ = -A := rfl
  have hb₀ : P.b₀ = 1 + A := rfl
  have hAt : A < P.t₂ := by unfold t₂; linarith
  -- the frame
  have hFrc : ContinuousOn Fr R :=
    (LipschitzOnWith.of_dist_le_mul (K := (3 * S.L + 2 * ‖colMap v‖).toNNReal)
      fun b hb b' hb' => by
        rw [dist_eq_norm, Real.coe_toNNReal _ (by have := S.hL; positivity)]
        exact (P.frame_lip v b hb b' hb').1).continuousOn
  have hFrb : ∀ c ∈ R, ‖Fr c‖ ≤ S.L + ‖colMap v‖ := fun c hc => (P.frame_bound v c hc).1
  have hW0 : ∀ t, W (t, 0) = S.α t := fun t => by
    have := railW_nat (n := 3) (j := 0) (by norm_num) (P.rails π) t
    rw [Nat.cast_zero] at this
    rw [hW]; exact this
  have hFr0 : ∀ t, Fr (t, 0) = S.D t := fun t => by
    simp only [hFr, frame, P.Mb_zero, P.kap_zero, zero_smul, add_zero]
  -- the profiles
  set m : ℝ → ℝ := fun t => 3 * min (max 0 (min 1 ((t + A / 2) * (4 / A))))
    (max 0 (min 1 ((1 + A / 2 - t) * (4 / A)))) with hm
  set ν : ℝ → ℝ := fun r => max 0 (min 1 (3 - 4 * r)) with hν
  have hmc : Continuous m := by simp only [hm]; fun_prop
  have hνc : Continuous ν := by simp only [hν]; fun_prop
  have hcl : ∀ x : ℝ, max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmI : ∀ t, m t ∈ Icc (0 : ℝ) 3 := fun t => by
    have h1 := hcl ((t + A / 2) * (4 / A))
    have h2 := hcl ((1 + A / 2 - t) * (4 / A))
    simp only [hm]
    constructor
    · have := le_min h1.1 h2.1; linarith
    · have := (min_le_left (max 0 (min 1 ((t + A / 2) * (4 / A))))
        (max 0 (min 1 ((1 + A / 2 - t) * (4 / A))))).trans h1.2
      linarith
  have hm0 : ∀ t, t ≤ -(A / 2) ∨ 1 + A / 2 ≤ t → m t = 0 := by
    intro t ht
    simp only [hm]
    rcases ht with ht | ht
    · rw [max_eq_left (min_le_of_right_le (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity))), min_eq_left (le_max_left _ _), mul_zero]
    · have hz : max 0 (min 1 ((1 + A / 2 - t) * (4 / A))) = 0 :=
        max_eq_left (min_le_of_right_le (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by positivity)))
      rw [hz, min_eq_right (le_max_left _ _), mul_zero]
  have hm3 : ∀ t ∈ Icc (-(A / 4)) (1 + A / 4), m t = 3 := by
    intro t ht
    have e1 : 1 ≤ (t + A / 2) * (4 / A) := by
      rw [show (t + A / 2) * (4 / A) = 4 * (t + A / 2) / A by ring, le_div_iff₀ hA0]
      linarith [ht.1]
    have e2 : 1 ≤ (1 + A / 2 - t) * (4 / A) := by
      rw [show (1 + A / 2 - t) * (4 / A) = 4 * (1 + A / 2 - t) / A by ring, le_div_iff₀ hA0]
      linarith [ht.2]
    simp only [hm, min_eq_left e1, min_eq_left e2, max_eq_right zero_le_one, min_self, mul_one]
  have hmr : ∀ t, 0 < m t → m t < 3 → t < 0 ∨ 1 < t := by
    intro t h0 h3
    by_contra hc
    push Not at hc
    have := hm3 t ⟨by linarith [hc.1], by linarith [hc.2]⟩
    linarith
  have hν0 : ∀ r, 3 / 4 ≤ r → ν r = 0 := fun r hr => by
    simp only [hν]; exact max_eq_left (min_le_of_right_le (by linarith))
  have hν1 : ν 0 = 1 := by simp [hν]
  have hνI : ∀ r, ν r ∈ Icc (0 : ℝ) 1 := fun r => hcl _
  -- the box
  have hab : -(3 * A / 4) ∈ Icc P.a₀ P.b₀ ∧ 1 + 3 * A / 4 ∈ Icc P.a₀ P.b₀ :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hIcc : Icc (-(3 * A / 4)) (1 + 3 * A / 4) ⊆ Icc P.a₀ P.b₀ :=
    Icc_subset_Icc hab.1.1 hab.2.2
  have hcore : ∀ c ∈ R, c.1 ∈ Icc (-(3 * A / 4)) (1 + 3 * A / 4) → ∀ u ∈ S.A, W c = S.F u →
      c.2 = 0 ∧ u = S.χ (c.1, 0) := by
    rintro ⟨t, σ⟩ ⟨ht, hσ⟩ - u hu he
    have hr := rigid_of_lam h23 (hFav (t, σ) ⟨ht, hσ⟩ u hu he)
    by_cases h0 : σ = 0
    · subst h0
      refine ⟨rfl, S.hFi hu (S.hχA t (P.Icc_core_T ht) 0 (mem_closedBall_self S.hε₁.le)).1 ?_⟩
      rw [← he, hW0]; rfl
    · obtain ⟨e, hx, hy, -⟩ := P.rigid π ht hσ hr h0
      rw [hW, e] at he
      rcases P.slab_fset ⟨hx.1.le, hx.2.le⟩ hy ⟨u, hu, he.symm⟩ with h | h <;>
        linarith [hx.1, hx.2]
  obtain ⟨ε₂, hε₂, hsw⟩ := exists_sweep (χ := S.χ) (a₀ := P.a₀) (a := -(3 * A / 4))
    (a' := -(A / 2)) (b' := 1 + A / 2) (b := 1 + 3 * A / 4) (b₀ := P.b₀) (ρ := S.ε₁)
    (CF := S.L + ‖colMap v‖) (by linarith) (by linarith) (by linarith) (by linarith) S.hε₁
    hRc hWc hFrc hFrb hmc hm0 hνc hν0 (fun t ht => ⟨ht, ⟨le_rfl, by norm_num⟩⟩)
    (fun t ht r => ⟨hIcc ht, ⟨mul_nonneg (hνI r).1 (hmI t).1,
      (mul_le_of_le_one_left (hmI t).1 (hνI r).2).trans (hmI t).2⟩⟩) htube S.hA S.hFc S.hFi
    (S.hχc.mono (prod_mono P.Icc_core_T le_rfl)) (S.hχi.mono (prod_mono P.Icc_core_T le_rfl))
    (fun t ht w hw => by
      rw [S.hFD t (P.Icc_core_T ht) w hw, hW0, hFr0]; rfl) hcore
  -- the thin tube misses the points of `G` off the core points of `G`
  have hGc : IsClosed (S.G '' S.K) := (S.hK.image_of_continuousOn S.hGc).isClosed
  have hXα : S.X = S.α 0 := by rw [S.α_X ⟨by linarith [S.hT₀], S.hT₀.le⟩]; simp
  have hYα : S.Y = S.α 1 := by rw [S.α_Y ⟨by linarith [S.hT₀], by linarith [S.hT₀]⟩]; simp
  have h01 : ∀ t ∈ Icc P.a₀ P.b₀, S.α t ∈ S.G '' S.K → t = 0 ∨ t = 1 := by
    rintro t ht ⟨v', hv', he⟩
    have hmem := (S.hχA t (P.Icc_core_T ht) 0 (mem_closedBall_self S.hε₁.le)).1
    rcases S.hFG _ hmem v' hv' he.symm with h | h
    · left
      exact S.α_inj (P.Icc_core_T ht) ⟨by linarith [S.hT₀, S.hT₀T], by linarith [S.hT₀, S.hT₀T]⟩
        (by rw [← hXα]; exact h)
    · right
      exact S.α_inj (P.Icc_core_T ht) ⟨by linarith [S.hT₀, S.hT₀T], by linarith [S.hT₀, S.hT₀T]⟩
        (by rw [← hYα]; exact h)
  set Bm := R ∩ (Icc P.t₂ (1 - P.t₂) ×ˢ Icc (0 : ℝ) 2) with hBm
  obtain ⟨ε₃, hε₃, hGt⟩ := exists_tube_avoid_slab (B := R) (Bm := Bm)
    (hRc.inter_right (isClosed_Icc.prod isClosed_Icc)) (hWc.mono inter_subset_left)
    (fun c hc => hFrb c hc.1) hGc
    (by
      rintro ⟨t, σ⟩ ⟨⟨ht, hσ⟩, ⟨ht2, hσ2⟩⟩ ⟨v', hv', he⟩
      have hr := rigid_of_lam h23 (hGav (t, σ) ⟨ht, hσ⟩ v' hv' he.symm)
      by_cases h0 : σ = 0
      · subst h0
        rw [hW0] at he
        rcases h01 t ht ⟨v', hv', he⟩ with h | h <;> linarith [ht2.1, ht2.2, P.t₂_pos]
      · refine P.rigid_notMem_G π ht hσ hr h0 ?_ ⟨v', hv', he⟩
        have hd : depth P.κ P.μ t = -P.μ := depth_mid (by linarith [ht2.1, P.κμ_le])
          (by linarith [ht2.2, P.κμ_le])
        rw [Θ, globCore_snd _ _ _ _ hσ2, hd]
        have hμ := P.μ_pos
        have hσ0 : 0 < σ := lt_of_le_of_ne hσ2.1 (Ne.symm h0)
        unfold endR
        split_ifs with h
        · simp only; nlinarith [ht2.1, P.t₂_pos, hσ2.2]
        · simp only; nlinarith [ht2.2, P.t₂_pos, hσ2.2])
    (β := S.β) (Nf := S.Nf) (M := P.M) S.hr₀ P.hMr S.hslab
    (by
      rintro ⟨t, σ⟩ ⟨ht, hσ⟩ hnot h0
      have hr : tent (σ - 1) = 0 ∨ t ≤ P.t₂ ∨ 1 - P.t₂ ≤ t := by
        by_contra hc
        push Not at hc
        refine hnot ⟨⟨ht, hσ⟩, ⟨hc.2.1.le, hc.2.2.le⟩, hσ.1, ?_⟩
        by_contra h2
        apply hc.1
        unfold tent
        rw [abs_of_pos (show (0 : ℝ) < σ - 1 by linarith)]
        exact max_eq_left (by linarith)
      obtain ⟨e, hx, hy, hreg⟩ := P.rigid π ht hσ hr h0
      refine ⟨_, ⟨hx.1.le, hx.2.le⟩, _, hy, e, ?_⟩
      rcases hreg with ⟨hσ2, hxs⟩ | ⟨htt, hxx⟩ | ⟨htt, hxx⟩
      · rw [hFr, frame, P.Mb_two t hσ2.1, P.kap_two t hσ2.1, zero_smul, add_zero, hxs]
      · rw [hFr, P.frame_X ⟨ht.1, by linarith⟩, (S.hβX _ ⟨hx.1.le, hxx.trans P.hx₁X⟩).2]
      · rw [hFr, P.frame_Y ⟨by linarith, ht.2⟩,
          (S.hβY _ ⟨by linarith [P.hx₁X], hx.2.le⟩).2])
    S.hε₁
    (by
      rintro ⟨t, σ⟩ ⟨ht, hσ⟩ h0 z hz ε hε hmem
      simp only at h0
      subst h0
      have hez : ε • z ∈ closedBall (0 : Fin p' → ℝ) S.ε₁ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        exact (mul_le_mul hε.2 (mem_closedBall_zero_iff.1 hz) (norm_nonneg _)
          S.hε₁.le).trans (by rw [mul_one])
      have e1 : W (t, 0) + ε • Fr (t, 0) z = S.F (S.χ (t, ε • z)) := by
        rw [S.hFD t (P.Icc_core_T ht) _ hez, hW0, hFr0, map_smul]; rfl
      rw [e1] at hmem
      obtain ⟨v', hv', he⟩ := hmem
      have hmA := (S.hχA t (P.Icc_core_T ht) _ hez).1
      have h0A := S.hχA 0 ⟨by linarith [S.hT₀T, S.hT₀], by linarith [S.hT₀T, S.hT₀]⟩ 0
        (mem_closedBall_self S.hε₁.le)
      have h1A := S.hχA 1 ⟨by linarith [S.hT₀T, S.hT₀], by linarith [S.hT₀T, S.hT₀]⟩ 0
        (mem_closedBall_self S.hε₁.le)
      have hdom : ∀ s ∈ Icc (-S.T) (1 + S.T), (s, (0 : Fin p' → ℝ)) ∈
          Icc (-S.T) (1 + S.T) ×ˢ closedBall 0 S.ε₁ := fun s hs =>
        ⟨hs, mem_closedBall_self S.hε₁.le⟩
      have hkey : (t, ε • z) = (0, 0) ∨ (t, ε • z) = (1, 0) := by
        rcases S.hFG _ hmA v' hv' he.symm with h | h
        · left
          refine S.hχi ⟨P.Icc_core_T ht, hez⟩ (hdom 0 ⟨by linarith [S.hT₀T, S.hT₀],
            by linarith [S.hT₀T, S.hT₀]⟩) (S.hFi hmA h0A.1 ?_)
          rw [h, hXα]; rfl
        · right
          refine S.hχi ⟨P.Icc_core_T ht, hez⟩ (hdom 1 ⟨by linarith [S.hT₀T, S.hT₀],
            by linarith [S.hT₀T, S.hT₀]⟩) (S.hFi hmA h1A.1 ?_)
          rw [h, hYα]; rfl
      have hz0 : z = 0 := by
        rcases hkey with h | h <;>
          exact (smul_eq_zero.1 (Prod.mk.inj h).2).resolve_left hε.1.ne'
      subst hz0
      refine ⟨rfl, ⟨v', hv', ?_⟩⟩
      rw [he, hW0, smul_zero]; rfl)
  -- the thin tube stays in `{h < 0}`
  obtain ⟨ε₄, hε₄, hneg⟩ := exists_tube_neg hRc hWc S.hh
    (fun b hb => by
      obtain ⟨w, hw, hd⟩ := P.near_cone hπb hb
      exact S.hZ _ w hw (by linarith))
    (Fr := fun c z => Fr c z) (CF := S.L + ‖colMap v‖)
    (fun c hc z hz => ((Fr c).le_opNorm z).trans (by
      have := mem_closedBall_zero_iff.1 hz
      nlinarith [hFrb c hc, norm_nonneg (Fr c)]))
  -- the move
  set ε := min ε₂ (min ε₃ (min ε₄ S.ε₁)) with hεdef
  have hε : 0 < ε := lt_min hε₂ (lt_min hε₃ (lt_min hε₄ S.hε₁))
  have hε2 : ε ≤ ε₂ := min_le_left _ _
  have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ S.ε₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hcont, hinj, hoff, -⟩ := hsw ε ⟨hε, hε2⟩
  set K := Icc (-(3 * A / 4)) (1 + 3 * A / 4) ×ˢ closedBall (0 : Fin p' → ℝ) ε with hK
  have hKdom : K ⊆ Icc (-S.T) (1 + S.T) ×ˢ closedBall 0 S.ε₁ :=
    prod_mono (hIcc.trans P.Icc_core_T) (closedBall_subset_closedBall hε1)
  have hχK : InjOn S.χ K := S.hχi.mono hKdom
  -- on the chart the move is a point of the thin tube
  have hpt : ∀ x ∈ K, moved S.χ K (sweepPt W Fr m ν ε) S.F (S.χ x) =
      W (x.1, ν (‖x.2‖ / ε) * m x.1) + ε • Fr (x.1, ν (‖x.2‖ / ε) * m x.1) (ε⁻¹ • x.2) ∧
      (x.1, ν (‖x.2‖ / ε) * m x.1) ∈ R ∧ ε⁻¹ • x.2 ∈ closedBall (0 : Fin p' → ℝ) 1 := by
    intro x hx
    refine ⟨by rw [moved_chart hχK _ _ hx, sweepPt_eq_tube _ _ _ _ hε], ⟨hIcc hx.1,
      ⟨mul_nonneg (hνI _).1 (hmI _).1, (mul_le_of_le_one_left (hmI _).1 (hνI _).2).trans
        (hmI _).2⟩⟩, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
      inv_mul_le_iff₀ hε, mul_one]
    exact mem_closedBall_zero_iff.1 hx.2
  refine ⟨_, hcont, hinj, fun u hu h0 => hoff u ?_, fun u hu => ?_, fun u hu v' hv' he => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have := (S.hχA x.1 (hKdom hx).1 x.2 (hKdom hx).2).2
    rw [h0] at this
    exact lt_irrefl _ this
  · by_cases huK : u ∈ S.χ '' K
    · obtain ⟨x, hx, rfl⟩ := huK
      obtain ⟨e, hc, hz⟩ := hpt x hx
      rw [e]
      exact (hneg ε ⟨hε, hε4⟩ _ hc _ hz).le
    · rw [hoff u huK]; exact S.hAh u hu
  · by_cases huK : u ∈ S.χ '' K
    · obtain ⟨⟨t, w⟩, hx, rfl⟩ := huK
      obtain ⟨e, hc, hz⟩ := hpt (t, w) hx
      rw [e] at he
      obtain ⟨hz0, hWG⟩ := hGt ε ⟨hε, hε3⟩ _ hc _ hz ⟨v', hv', he.symm⟩
      simp only at hz0 hWG
      have hw0 : w = 0 := by
        rcases smul_eq_zero.1 hz0 with h | h
        · exact absurd h (inv_ne_zero hε.ne')
        · exact h
      subst hw0
      rw [norm_zero, zero_div, hν1, one_mul] at hWG
      have htI : t ∈ Icc P.a₀ P.b₀ := hIcc hx.1
      rcases (hmI t).1.eq_or_lt with hm0' | hm0'
      · rw [← hm0'] at hWG
        rw [hW0] at hWG
        rcases h01 t htI hWG with h | h
        · have := hm3 t ⟨by linarith, by linarith⟩; rw [h] at this hm0'; linarith
        · have := hm3 t ⟨by linarith, by linarith⟩; rw [h] at this hm0'; linarith
      · have hσ : m t ∈ Icc (0 : ℝ) 3 := hmI t
        have hcase : m t = 3 ∨ t < 0 ∨ 1 < t := by
          rcases (hmI t).2.eq_or_lt with h | h
          · exact .inl h
          · exact .inr (hmr t hm0' h)
        have hr : tent (m t - 1) = 0 ∨ t ≤ P.t₂ ∨ 1 - P.t₂ ≤ t := by
          rcases hcase with h | h | h
          · left; rw [h, tent]; norm_num
          · right; left; linarith
          · right; right; linarith [P.t₂_pos]
        exact P.rigid_notMem_G π htI hσ hr hm0'.ne'
          (P.Θ_snd_pos ⟨hm0', hσ.2⟩ hcase).ne' hWG
    · rw [hoff u huK] at he
      rcases S.hFG u hu v' hv' he with h | h
      · refine huK ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hε.le⟩, ?_⟩
        refine S.hFi (S.hχA 0 ⟨by linarith [S.hT₀T, S.hT₀], by linarith [S.hT₀T, S.hT₀]⟩ 0
          (mem_closedBall_self S.hε₁.le)).1 hu ?_
        rw [h, hXα]; rfl
      · refine huK ⟨(1, 0), ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hε.le⟩, ?_⟩
        refine S.hFi (S.hχA 1 ⟨by linarith [S.hT₀T, S.hT₀], by linarith [S.hT₀T, S.hT₀]⟩ 0
          (mem_closedBall_self S.hε₁.le)).1 hu ?_
        rw [h, hYα]; rfl

end InjParams

end InjMove

end TopComb
