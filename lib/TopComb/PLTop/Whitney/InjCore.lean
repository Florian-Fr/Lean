module

public import TopComb.PLTop.Whitney.InjSetup

@[expose] public section

/-!
# The core and the frame of the injective Whitney move

For the data `InjSetup` and the scale `InjParams` (`PLTop/Whitney/InjSetup.lean`):

* `exists_lip_rails`: rails that are affine on the pieces of a partition are Lipschitz and
  bounded, and so is their rail surface;
* `coreRail_eq_plane`: near `X` the rails `0`, `2`, `3` of the core lie in the plane of the slab
  (also beyond the lift region);
* the frame `InjParams.frame v (t, σ) = Mb (t, σ) + κ (t, σ) colMap v`, where
  `Mb = (1 - ζ) D t + ζ E (s t)` (`ζ = min (σ / 2) 1`, `E` the tail of the slab frame) and
  `κ = φ(t) ζ (1 - ζ)`, `φ` vanishing outside `(t₃, 1 - t₃)`: it is the box frame `D t` on the
  arc, the slab frame on the slab band, constant (`P₀`, `P₁`) at the ends, Lipschitz and bounded.
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Rails affine on pieces are Lipschitz and bounded**, and so is their rail surface. -/
theorem exists_lip_rails {n N : ℕ} {A : ℕ → ℝ → V} {τ : ℕ → ℝ} {a : ℕ → ℕ → V} {g : ℝ}
    (hN : 0 < N) (hg : 0 < g) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hA : ∀ k < N, ∀ i ≤ n, ∀ t ∈ Icc (τ k) (τ (k + 1)), A i t = A i (τ k) + (t - τ k) • a k i) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
      (∀ i ≤ n, ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ‖A i t - A i t'‖ ≤ L * |t - t'|) ∧
      (∀ i ≤ n, ∀ t ∈ Icc (τ 0) (τ N), ‖A i t‖ ≤ C) ∧
      (∀ b ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n, ∀ b' ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n,
        ‖railW n A b - railW n A b'‖ ≤ L * dist b b') ∧
      (∀ b ∈ Icc (τ 0) (τ N) ×ˢ Icc (0 : ℝ) n, ‖railW n A b‖ ≤ C) := by
  have hb : ∀ i, ∃ Ci : ℝ, 0 ≤ Ci ∧ (i ≤ n → ∀ t ∈ Icc (τ 0) (τ N), ‖A i t‖ ≤ Ci) := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨Ci, hCi⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuousOn_rail hN hg hgap hA hi)
      exact ⟨max Ci 0, le_max_right _ _, fun _ t ht => (hCi t ht).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose Ci hCi0 hCi using hb
  set C₀ := ∑ i ∈ Finset.range (n + 1), Ci i with hC₀
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => hCi0 i
  have hCiC : ∀ i ≤ n, ∀ t ∈ Icc (τ 0) (τ N), ‖A i t‖ ≤ C₀ := fun i hi t ht =>
    (hCi i hi t ht).trans (Finset.single_le_sum (f := Ci) (fun i _ => hCi0 i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  set L₀ := slopeBound n N a + 2 * C₀ / g with hL₀
  have hL₀0 : 0 ≤ L₀ := add_nonneg slopeBound_nonneg (by positivity)
  have hlip : ∀ i ≤ n, ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N),
      ‖A i t - A i t'‖ ≤ L₀ * |t - t'| := by
    intro i hi t ht t' ht'
    rcases lt_or_ge |t - t'| g with hd | hd
    · have := norm_rail_sub_le hN hgap hA hi ht' ht hd
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have : 0 ≤ 2 * C₀ / g := by positivity
      linarith
    · have h1 : ‖A i t - A i t'‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by
        linarith [hCiC i hi t ht, hCiC i hi t' ht'])
      have h2 : 2 * C₀ ≤ 2 * C₀ / g * |t - t'| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg]; nlinarith
      nlinarith [slopeBound_nonneg (n := n) (N := N) (a := a), abs_nonneg (t - t')]
  set L := (n + 1) * (L₀ + C₀) + L₀ with hL
  set C := (n + 1) * C₀ + C₀ with hC
  refine ⟨L, C, by positivity, by positivity, fun i hi t ht t' ht' => (hlip i hi t ht t' ht').trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)),
    fun i hi t ht => (hCiC i hi t ht).trans (by nlinarith), fun b hb b' hb' => ?_,
    fun b hb => ?_⟩
  · have hd1 : |b.1 - b'.1| ≤ dist b b' := by
      rw [← Real.dist_eq]; exact dist_fst_le' b b'
    have hd2 : |b.2 - b'.2| ≤ dist b b' := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    rw [railW, railW, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ‖tent (b.2 - i) • A i b.1 - tent (b'.2 - i) • A i b'.1‖ ≤ (L₀ + C₀) * dist b b' := by
      intro i hi
      have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have e : tent (b.2 - i) • A i b.1 - tent (b'.2 - i) • A i b'.1 =
          tent (b.2 - i) • (A i b.1 - A i b'.1) +
            (tent (b.2 - i) - tent (b'.2 - i)) • A i b'.1 := by
        module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (tent_nonneg _)]
      have t1 := tent_le_one (b.2 - i)
      have t2 : |tent (b.2 - i) - tent (b'.2 - i)| ≤ |b.2 - b'.2| := by
        have := abs_tent_sub_le (b.2 - i) (b'.2 - i); rwa [sub_sub_sub_cancel_right] at this
      have l1 := hlip i hi' b.1 hb.1 b'.1 hb'.1
      have l2 := hCiC i hi' b'.1 hb'.1
      have g1 : tent (b.2 - i) * ‖A i b.1 - A i b'.1‖ ≤ 1 * (L₀ * dist b b') :=
        mul_le_mul t1 (l1.trans (mul_le_mul_of_nonneg_left hd1 hL₀0)) (norm_nonneg _)
          zero_le_one
      have g2 : |tent (b.2 - i) - tent (b'.2 - i)| * ‖A i b'.1‖ ≤ dist b b' * C₀ :=
        mul_le_mul (t2.trans hd2) l2 (norm_nonneg _) dist_nonneg
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have := dist_nonneg (x := b) (y := b')
    nlinarith
  · rw [railW]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => C₀) fun i hi => ?_).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tent_le_one _)).trans
        (hCiC i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) b.1 hb.1)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      nlinarith

/-- **Near `X` the rails `0`, `2`, `3` lie in the plane of the slab.** -/
theorem coreRail_eq_plane {α βs nf β N : ℝ → V} {s : ℝ → ℝ} {κ μ t₂ t₃ a hi x₁ : ℝ}
    {X g n₀ : V} (hhi : hi ≤ 1 / 2) (hs0 : ∀ t ∈ Icc a hi, 0 ≤ s t)
    (hsX : ∀ t ∈ Icc a hi, s t ≤ x₁)
    (hβs : ∀ t, βs t = β (s t)) (hnf : ∀ t, nf t = N (s t))
    (hβX : ∀ x ∈ Icc 0 x₁, β x = X + x • g ∧ N x = n₀)
    (hαX : ∀ t ∈ Icc a hi, α t = X + (-t) • n₀) (c' e' ν : V) (lam : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc a hi) {i : ℕ} (hi3 : i ≤ 3) (hi1 : i ≠ 1) :
    coreRail α βs nf κ μ t₂ t₃ c' e' i t =
      liftRails X g n₀ ν (globRail s (depth κ μ) μ) lam i t := by
  have ht' : t ≤ 1 / 2 := ht.2.trans hhi
  have hx : s t ∈ Icc 0 x₁ := ⟨hs0 t ht, hsX t ht⟩
  interval_cases i
  · simp only [coreRail, liftRails, globRail, hαX t ht, endR, ht', ↓reduceIte, planeL_apply]
    simp
  · exact absurd rfl hi1
  · simp only [coreRail, liftRails, globRail, hβs, hnf, (hβX _ hx).1, (hβX _ hx).2,
      planeL_apply]
    simp [add_assoc]
  · simp only [coreRail, liftRails, globRail, hβs, hnf, (hβX _ hx).1, (hβX _ hx).2,
      planeL_apply]
    simp [add_assoc]

/-- **Near `Y` the rails `0`, `2`, `3` lie in the mirrored plane of the slab.** -/
theorem coreRail_eq_planeY {α βs nf β N : ℝ → V} {s : ℝ → ℝ} {κ μ t₂ t₃ lo b x₁ : ℝ}
    {Y gY n₁ : V} (hlo : 1 / 2 < lo) (hs1 : ∀ t ∈ Icc lo b, s t ≤ 1)
    (hsY : ∀ t ∈ Icc lo b, 1 - x₁ ≤ s t)
    (hβs : ∀ t, βs t = β (s t)) (hnf : ∀ t, nf t = N (s t))
    (hβY : ∀ x ∈ Icc (1 - x₁) 1, β x = Y + (1 - x) • gY ∧ N x = n₁)
    (hαY : ∀ t ∈ Icc lo b, α t = Y + (t - 1) • n₁) (c' e' ν : V) (lam : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc lo b) {i : ℕ} (hi3 : i ≤ 3) (hi1 : i ≠ 1) :
    coreRail α βs nf κ μ t₂ t₃ c' e' i t =
      liftRails Y gY n₁ ν (fun i t => mir (globRail s (depth κ μ) μ i t)) lam i t := by
  have ht' : ¬ t ≤ 1 / 2 := by linarith [ht.1]
  have hx : s t ∈ Icc (1 - x₁) 1 := ⟨hsY t ht, hs1 t ht⟩
  interval_cases i
  · simp only [coreRail, liftRails, globRail, hαY t ht, endR, ht', ↓reduceIte, mir_apply,
      planeL_apply]
    simp
  · exact absurd rfl hi1
  · simp only [coreRail, liftRails, globRail, hβs, hnf, (hβY _ hx).1, (hβY _ hx).2, mir_apply,
      planeL_apply]
    simp [add_assoc]
  · simp only [coreRail, liftRails, globRail, hβs, hnf, (hβY _ hx).1, (hβY _ hx).2, mir_apply,
      planeL_apply]
    simp [add_assoc]

/-- The second coordinate of the global core on the bands `σ ∈ [0, 2]`. -/
theorem globCore_snd (s z : ℝ → ℝ) (μ t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 2) :
    (railW 3 (globRail s z μ) (t, σ)).2 = (endR t).2 + σ / 2 * (z t - (endR t).2) := by
  rcases le_total σ 1 with h | h
  · rw [railW_band (j := 0) (by norm_num) _ t (by norm_num; exact ⟨hσ.1, h⟩), railU]
    simp only [globRail, Nat.cast_zero, sub_zero, zero_add, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, smul_eq_mul]
    ring
  · rw [railW_band (j := 1) (by norm_num) _ t (by norm_num; exact ⟨h, hσ.2⟩), railU]
    simp only [globRail, Nat.cast_one, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    norm_num
    ring

/-- The slope of an affine piece of a Lipschitz function is bounded by the constant. -/
theorem norm_slope_le_of_lip {f : ℝ → V} {p q L : ℝ} (hpq : p < q) {s : V}
    (hf : ∀ x ∈ Icc p q, f x = f p + (x - p) • s) (hL : ‖f q - f p‖ ≤ L * |q - p|) : ‖s‖ ≤ L := by
  rw [hf q ⟨hpq.le, le_rfl⟩, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hL
  exact le_of_mul_le_mul_left (by rw [mul_comm _ L]; exact hL) (abs_pos.2 (sub_ne_zero.2 hpq.ne'))

/-! ### The frame -/

/-- The weight of the slab frame. -/
def zeta (σ : ℝ) : ℝ := min (σ / 2) 1

theorem zeta_mem {σ : ℝ} (hσ : 0 ≤ σ) : zeta σ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩

theorem abs_zeta_sub_le (σ σ' : ℝ) : |zeta σ - zeta σ'| ≤ |σ - σ'| := by
  unfold zeta
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  rw [show σ / 2 - σ' / 2 = (σ - σ') / 2 by ring, abs_div, abs_two]
  linarith [abs_nonneg (σ - σ')]

theorem zeta_zero : zeta 0 = 0 := by simp [zeta]

theorem zeta_of_two_le {σ : ℝ} (h : 2 ≤ σ) : zeta σ = 1 := by
  unfold zeta; exact min_eq_right (by linarith)

/-- The window of the generic correction: positive exactly on `(t₃, 1 - t₃)`. -/
def phiW (t₃ t : ℝ) : ℝ := min (max (t - t₃) 0) (max (1 - t₃ - t) 0)

theorem phiW_mem {t₃ : ℝ} (h0 : 0 ≤ t₃) (t : ℝ) : phiW t₃ t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_min (le_max_right _ _) (le_max_right _ _), ?_⟩
  unfold phiW
  rcases le_total (t - t₃) 0 with h | h
  · rw [max_eq_right h]; exact (min_le_left _ _).trans zero_le_one
  · rw [max_eq_left h]
    rcases le_total (1 - t₃ - t) 0 with h' | h'
    · rw [max_eq_right h']; exact (min_le_right _ _).trans zero_le_one
    · rw [max_eq_left h']
      rcases le_total (t - t₃) (1 - t₃ - t) with h'' | h''
      · rw [min_eq_left h'']; linarith
      · rw [min_eq_right h'']; linarith

theorem abs_phiW_sub_le (t₃ t t' : ℝ) : |phiW t₃ t - phiW t₃ t'| ≤ |t - t'| := by
  unfold phiW
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · exact (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq (by ring_nf))
  · refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [show 1 - t₃ - t - (1 - t₃ - t') = -(t - t') by ring, abs_neg]

theorem phiW_of_le {t₃ t : ℝ} (h : t ≤ t₃) : phiW t₃ t = 0 := by
  unfold phiW; rw [max_eq_right (by linarith)]; exact min_eq_left (le_max_right _ _)

theorem phiW_of_ge {t₃ t : ℝ} (h : 1 - t₃ ≤ t) : phiW t₃ t = 0 := by
  unfold phiW; rw [max_eq_right (show 1 - t₃ - t ≤ 0 by linarith)]
  exact min_eq_right (le_max_right _ _)

theorem phiW_pos {t₃ t : ℝ} (h1 : t₃ < t) (h2 : t < 1 - t₃) : 0 < phiW t₃ t := by
  unfold phiW; rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  exact lt_min (by linarith) (by linarith)

theorem norm_tailFrame_le {d p' : ℕ} (N : Matrix (Fin d) (Fin (p' + 1)) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ z, ‖N *ᵥ z‖ ≤ C * ‖z‖) : ‖tailFrame N‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_
  rw [tailFrame_apply]
  refine (hN _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (norm_cons_le 0 w).trans (by simp)

theorem norm_tailFrame_sub_le {d p' : ℕ} (N N' : Matrix (Fin d) (Fin (p' + 1)) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hN : ∀ z, ‖N *ᵥ z - N' *ᵥ z‖ ≤ C * ‖z‖) :
    ‖tailFrame N - tailFrame N'‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_
  show ‖tailFrame N w - tailFrame N' w‖ ≤ _
  rw [tailFrame_apply, tailFrame_apply]
  refine (hN _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (norm_cons_le 0 w).trans (by simp)

namespace InjParams

variable {d p' q : ℕ} {S : InjSetup d p' q} (P : InjParams S)

/-- The frame without the generic correction. -/
def Mb (b : ℝ × ℝ) : (Fin p' → ℝ) →L[ℝ] Fin d → ℝ :=
  (1 - zeta b.2) • S.D b.1 + zeta b.2 • tailFrame (S.Nf (P.s b.1))

/-- The weight of the generic correction. -/
def kap (b : ℝ × ℝ) : ℝ := phiW P.t₃ b.1 * (zeta b.2 * (1 - zeta b.2))

/-- The frame of the thin tube over the core, with the generic columns `v`. -/
def frame (v : Fin p' → Fin d → ℝ) (b : ℝ × ℝ) : (Fin p' → ℝ) →L[ℝ] Fin d → ℝ :=
  P.Mb b + P.kap b • colMap v

theorem Mb_zero (t : ℝ) : P.Mb (t, 0) = S.D t := by simp [Mb, zeta_zero]

theorem Mb_two (t : ℝ) {σ : ℝ} (hσ : 2 ≤ σ) : P.Mb (t, σ) = tailFrame (S.Nf (P.s t)) := by
  simp [Mb, zeta_of_two_le hσ]

theorem kap_zero (t : ℝ) : P.kap (t, 0) = 0 := by simp [kap, zeta_zero]

theorem kap_two (t : ℝ) {σ : ℝ} (hσ : 2 ≤ σ) : P.kap (t, σ) = 0 := by
  simp [kap, zeta_of_two_le hσ]

theorem kap_ne (t σ : ℝ) (ht : t ∈ Ioo P.t₃ (1 - P.t₃)) (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    P.kap (t, σ) ≠ 0 := by
  unfold kap zeta
  rw [min_eq_left (by linarith [hσ.2])]
  have := phiW_pos ht.1 ht.2
  have : 0 < σ / 2 * (1 - σ / 2) := mul_pos (by linarith [hσ.1]) (by linarith [hσ.2])
  positivity

theorem frame_X {v : Fin p' → Fin d → ℝ} {t σ : ℝ} (ht : t ∈ Icc P.a₀ P.t₃) :
    P.frame v (t, σ) = tailFrame S.P₀ := by
  have htT : t ∈ Icc (-S.T₀) S.T₀ :=
    ⟨P.a₀_ge.trans ht.1, ht.2.trans (by linarith [P.two_t₃_le, P.t₃_pos])⟩
  have hN : S.Nf (P.s t) = S.P₀ :=
    (S.hβX _ ⟨(P.s_pos ht.1).le, (P.s_le_x₁ (by linarith [ht.2, P.t₃_pos])).trans P.hx₁X⟩).2
  simp only [frame, Mb, kap, S.D_X htT, hN, phiW_of_le ht.2, zero_mul, zero_smul, add_zero]
  rw [← add_smul, sub_add_cancel, one_smul]

theorem frame_Y {v : Fin p' → Fin d → ℝ} {t σ : ℝ} (ht : t ∈ Icc (1 - P.t₃) P.b₀) :
    P.frame v (t, σ) = tailFrame S.P₁ := by
  have htT : t ∈ Icc (1 - S.T₀) (1 + S.T₀) :=
    ⟨by linarith [ht.1, P.two_t₃_le, P.t₃_pos], ht.2.trans P.b₀_le⟩
  have hN : S.Nf (P.s t) = S.P₁ :=
    (S.hβY _ ⟨by linarith [P.s_ge (t := t) (by linarith [ht.1, P.t₃_pos]), P.hx₁X],
      (P.s_lt ht.2).le⟩).2
  simp only [frame, Mb, kap, S.D_Y htT, hN, phiW_of_ge ht.1, zero_mul, zero_smul, add_zero]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- **The frame is Lipschitz and bounded** on the core rectangle. -/
theorem frame_lip (v : Fin p' → Fin d → ℝ) :
    ∀ b ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3, ∀ b' ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3,
      ‖P.frame v b - P.frame v b'‖ ≤ (3 * S.L + 2 * ‖colMap v‖) * dist b b' ∧
      ‖P.Mb b - P.Mb b'‖ ≤ 3 * S.L * dist b b' ∧ |P.kap b - P.kap b'| ≤ 2 * dist b b' := by
  intro b hb b' hb'
  have hd1 : |b.1 - b'.1| ≤ dist b b' := by rw [← Real.dist_eq]; exact dist_fst_le' b b'
  have hd2 : |b.2 - b'.2| ≤ dist b b' := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hT := P.Icc_core_T hb.1
  have hT' := P.Icc_core_T hb'.1
  have hL := S.hL
  -- the two frames
  have hD : ‖S.D b.1 - S.D b'.1‖ ≤ S.L * |b.1 - b'.1| :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => (S.hαL _ hT _ hT').2 w
  have hDb : ‖S.D b'.1‖ ≤ S.L := ContinuousLinearMap.opNorm_le_bound _ hL fun w => S.hDb _ hT' w
  have hE : ‖tailFrame (S.Nf (P.s b.1)) - tailFrame (S.Nf (P.s b'.1))‖ ≤ S.L * |b.1 - b'.1| :=
    norm_tailFrame_sub_le _ _ (by positivity) fun z => (S.hNL _ _ z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.abs_s_sub_le _ _) hL)
        (norm_nonneg _))
  have hEb : ‖tailFrame (S.Nf (P.s b'.1))‖ ≤ S.L := norm_tailFrame_le _ hL (S.hNb _)
  have hz := zeta_mem hb.2.1
  have hz' := zeta_mem hb'.2.1
  have hzd := abs_zeta_sub_le b.2 b'.2
  have hMb : ‖P.Mb b - P.Mb b'‖ ≤ 3 * S.L * dist b b' := by
    have e : P.Mb b - P.Mb b' = (1 - zeta b.2) • (S.D b.1 - S.D b'.1) +
        zeta b.2 • (tailFrame (S.Nf (P.s b.1)) - tailFrame (S.Nf (P.s b'.1))) +
        (zeta b'.2 - zeta b.2) • (S.D b'.1 - tailFrame (S.Nf (P.s b'.1))) := by
      simp only [Mb]; module
    have n1 : ‖(1 - zeta b.2) • (S.D b.1 - S.D b'.1)‖ ≤ (1 - zeta b.2) * (S.L * |b.1 - b'.1|) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hz.2])]
      exact mul_le_mul_of_nonneg_left hD (by linarith [hz.2])
    have n2 : ‖zeta b.2 • (tailFrame (S.Nf (P.s b.1)) - tailFrame (S.Nf (P.s b'.1)))‖ ≤
        zeta b.2 * (S.L * |b.1 - b'.1|) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact mul_le_mul_of_nonneg_left hE hz.1
    have n3 : ‖(zeta b'.2 - zeta b.2) • (S.D b'.1 - tailFrame (S.Nf (P.s b'.1)))‖ ≤
        |b.2 - b'.2| * (2 * S.L) := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul hzd ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
        (abs_nonneg _)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2))
      n3).trans ?_)
    have h1 : S.L * |b.1 - b'.1| ≤ S.L * dist b b' := mul_le_mul_of_nonneg_left hd1 hL
    have h2 : |b.2 - b'.2| * (2 * S.L) ≤ dist b b' * (2 * S.L) :=
      mul_le_mul_of_nonneg_right hd2 (by positivity)
    nlinarith
  have hκ : |P.kap b - P.kap b'| ≤ 2 * dist b b' := by
    have hp := phiW_mem P.t₃_pos.le b.1
    have hp' := phiW_mem P.t₃_pos.le b'.1
    have hpd := abs_phiW_sub_le P.t₃ b.1 b'.1
    unfold kap
    set ψ := zeta b.2 * (1 - zeta b.2)
    set ψ' := zeta b'.2 * (1 - zeta b'.2)
    have hψ : 0 ≤ ψ ∧ ψ ≤ 1 := ⟨mul_nonneg hz.1 (by linarith [hz.2]), by nlinarith [hz.1, hz.2]⟩
    have hψd : |ψ - ψ'| ≤ |b.2 - b'.2| := by
      have e : ψ - ψ' = (zeta b.2 - zeta b'.2) * (1 - zeta b.2 - zeta b'.2) := by ring
      rw [e, abs_mul]
      have : |1 - zeta b.2 - zeta b'.2| ≤ 1 :=
        abs_le.2 ⟨by linarith [hz.2, hz'.2], by linarith [hz.1, hz'.1]⟩
      exact (mul_le_of_le_one_right (abs_nonneg _) this).trans hzd
    have e : phiW P.t₃ b.1 * ψ - phiW P.t₃ b'.1 * ψ' =
        (phiW P.t₃ b.1 - phiW P.t₃ b'.1) * ψ + phiW P.t₃ b'.1 * (ψ - ψ') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (phiW P.t₃ b.1 - phiW P.t₃ b'.1) ψ, abs_mul (phiW P.t₃ b'.1) (ψ - ψ'),
      abs_of_nonneg hψ.1, abs_of_nonneg hp'.1]
    have := mul_le_mul hpd hψ.2 hψ.1 (abs_nonneg _)
    have := mul_le_mul hp'.2 hψd (abs_nonneg _) zero_le_one
    nlinarith
  refine ⟨?_, hMb, hκ⟩
  have e : P.frame v b - P.frame v b' = (P.Mb b - P.Mb b') + (P.kap b - P.kap b') • colMap v := by
    simp only [frame]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right hκ (norm_nonneg (colMap v))
  nlinarith

theorem frame_bound (v : Fin p' → Fin d → ℝ) :
    ∀ b ∈ Icc P.a₀ P.b₀ ×ˢ Icc (0 : ℝ) 3, ‖P.frame v b‖ ≤ S.L + ‖colMap v‖ ∧
      ‖P.Mb b‖ ≤ S.L ∧ |P.kap b| ≤ 1 := by
  intro b hb
  have hT := P.Icc_core_T hb.1
  have hz := zeta_mem hb.2.1
  have hp := phiW_mem P.t₃_pos.le b.1
  have hDb : ‖S.D b.1‖ ≤ S.L := ContinuousLinearMap.opNorm_le_bound _ S.hL fun w => S.hDb _ hT w
  have hEb : ‖tailFrame (S.Nf (P.s b.1))‖ ≤ S.L := norm_tailFrame_le _ S.hL (S.hNb _)
  have hM : ‖P.Mb b‖ ≤ S.L := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1,
      abs_of_nonneg (by linarith [hz.2])]
    nlinarith [hz.1, hz.2]
  have hk : |P.kap b| ≤ 1 := by
    unfold kap
    rw [abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (mul_nonneg hz.1 (by linarith [hz.2]))]
    have : zeta b.2 * (1 - zeta b.2) ≤ 1 := by nlinarith [hz.1, hz.2]
    nlinarith [hp.1, hp.2, mul_nonneg hz.1 (by linarith [hz.2] : (0 : ℝ) ≤ 1 - zeta b.2)]
  refine ⟨(norm_add_le _ _).trans ?_, hM, hk⟩
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg (colMap v), abs_nonneg (P.kap b)]

end InjParams

end InjMove

end TopComb
