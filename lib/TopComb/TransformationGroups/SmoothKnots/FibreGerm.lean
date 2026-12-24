module

public import TopComb.TransformationGroups.SmoothKnots.FibreDiffeo

/-!
# Germs of families of diffeomorphisms of the half-space

Let `N` be a compact manifold and let `E_y`, `y ∈ N`, be a smooth family of maps defined near the
origin of `ℝ × ℂ` with `E_y(0) = 0` and `E_y(0 × ℂ) ⊆ 0 × ℂ`, whose differentials `R_y` at the
origin can be joined to the identity by invertible maps `1 + t(R_y - 1)`. Then there are families of
diffeomorphisms of `ℝ₊ × ℂ` with arbitrarily small support that are equal to `E_y` near the origin.
This is the uniqueness of tubular neighbourhoods that is used in G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, pp. 335-336.

* `TopComb.IsFibreGerm`: the families `E_y` with this property;
* `TopComb.isFibreGerm_linear`: linear families;
* `TopComb.isFibreGerm_of_fderiv`: the general case.
-/

@[expose] public section

noncomputable section

open Set Function Metric Manifold Topology Module Filter TauCeti

open scoped ContDiff Manifold NNReal

namespace TopComb

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [J.Boundaryless] [IsManifold J ∞ N]

/-- **The differentials of a smooth family** of maps form a smooth family. -/
theorem contMDiffAt_fderiv_fst {f : E × N → F} {p₀ : E} {y₀ : N}
    (hf : ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, F) ∞ f (p₀, y₀)) :
    ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, E →L[ℝ] F) ∞
      (fun q : E × N ↦ fderiv ℝ (fun p ↦ f (p, q.2)) q.1) (p₀, y₀) := by
  let c := extChartAt J y₀
  have hc : ContMDiffAt 𝓘(ℝ, EN) J ∞ c.symm (c y₀) :=
    (contMDiffOn_extChartAt_symm y₀).contMDiffAt
      (extChartAt_target_mem_nhds y₀)
  let g : EN × E → E → F := fun z p ↦ f (p, c.symm z.1)
  have hg : ContDiffAt ℝ ∞ (uncurry g) ((c y₀, p₀), p₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, (EN × E) × E) (𝓘(ℝ, E).prod J) ∞
        (fun z : (EN × E) × E ↦ (z.2, c.symm z.1.1)) ((c y₀, p₀), p₀) :=
      contDiff_snd.contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp ((c y₀, p₀), p₀) (g := c.symm) (f := fun z : (EN × E) × E ↦ z.1.1) hc
          (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt)
    refine (ContMDiffAt.comp ((c y₀, p₀), p₀) ?_ h1).contDiffAt
    change ContMDiffAt _ _ _ f (p₀, c.symm (c y₀))
    rwa [extChartAt_to_inv y₀]
  have h2 : ContDiffAt ℝ ∞ (fun z : EN × E ↦ fderiv ℝ (g z) z.2) (c y₀, p₀) :=
    ContDiffAt.fderiv (m := ∞) hg contDiffAt_snd (by simp)
  have h3 : ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, EN × E) ∞ (fun q : E × N ↦ (c q.2, q.1)) (p₀, y₀) :=
    ((contMDiffAt_extChartAt (x := y₀)).comp (p₀, y₀) contMDiffAt_snd).prodMk_space contMDiffAt_fst
  refine (ContMDiffAt.comp (p₀, y₀) (g := fun z : EN × E ↦ fderiv ℝ (g z) z.2) h2.contMDiffAt
    h3).congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ q : E × N in 𝓝 (p₀, y₀), q.2 ∈ (extChartAt J y₀).source :=
    continuous_snd.continuousAt.eventually (extChartAt_source_mem_nhds y₀)
  filter_upwards [h4] with q hq
  change _ = fderiv ℝ (fun p ↦ f (p, c.symm (c q.2))) q.1
  rw [c.left_inv hq]

/-- **Uniform Lipschitz constants.** If `e_y(p)` is a smooth family, `y` in a compact manifold, and
the differential of `e_y` at `p₀` is zero for all `y`, then the maps `e_y` have an arbitrarily small
Lipschitz constant on a common ball around `p₀`. -/
theorem exists_lipschitzOnWith_of_fderiv_eq_zero [CompactSpace N] {e : E × N → F} {p₀ : E}
    (he : ∀ y, ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, F) ∞ e (p₀, y))
    (h0 : ∀ y, fderiv ℝ (fun p ↦ e (p, y)) p₀ = 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ δ > 0, ∀ y, LipschitzOnWith η (fun p ↦ e (p, y)) (ball p₀ δ) := by
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ (univ : Set N), DifferentiableAt ℝ (fun p ↦ e (p, y)) p ∧
      ‖fderiv ℝ (fun p ↦ e (p, y)) p‖₊ ≤ η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h2 := (contMDiffAt_fderiv_fst (he y)).continuousAt.nnNorm
    have h3 : ∀ᶠ q : E × N in 𝓝 (p₀, y), ‖fderiv ℝ (fun p ↦ e (p, q.2)) q.1‖₊ < η :=
      h2.eventually_lt continuousAt_const (by rw [h0, nnNorm_zero]; exact hη)
    have h4 : ∀ᶠ q : E × N in 𝓝 (p₀, y), ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, F) 1 e q :=
      contMDiffAt_iff_contMDiffAt_nhds (by simp) |>.1 ((he y).of_le (by simp))
    filter_upwards [h3, h4] with q hq hq'
    refine ⟨?_, hq.le⟩
    have h5 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod J) 1 (fun p : E ↦ (p, q.2)) q.1 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (ContMDiffAt.comp q.1 (g := e) hq' h5).contDiffAt.differentiableAt one_ne_zero
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨δ, hδ, fun y ↦ (convex_ball p₀ δ).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun p hp ↦ (hδ' p hp y (mem_univ y)).1) fun p hp ↦ (hδ' p hp y (mem_univ y)).2⟩

end Derivative

/-! ### Germs -/

variable (J) in
/-- **Germs of families of diffeomorphisms.** For every `ε > 0` there is a family of diffeomorphisms
of `ℝ₊ × ℂ` with support in the ball of radius `ε` that is equal to `E` near the origin. -/
def IsFibreGerm (E : (ℝ × ℂ) × N → ℝ × ℂ) : Prop :=
  ∀ ε > 0, ∃ F F', IsFibreDiffeo J ε F F' ∧ ∃ δ > 0, ∀ p y, ‖p‖ < δ → F (p, y) = E (p, y)

theorem isFibreGerm_fst : IsFibreGerm J (N := N) Prod.fst := fun ε _ ↦
  ⟨_, _, .id ε, 1, one_pos, fun _ _ _ ↦ rfl⟩

/-- A family that fixes the origin is uniformly small near the origin. -/
theorem exists_forall_norm_lt [CompactSpace N] {F : (ℝ × ℂ) × N → ℝ × ℂ}
    (hF : ∀ y, ContinuousAt F (0, y)) (h0 : ∀ y, F (0, y) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p y, ‖p‖ < δ → ‖F (p, y)‖ < ε := by
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), ∀ y ∈ (univ : Set N), ‖F (p, y)‖ < ε :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦
      (hF y).norm.eventually_lt continuousAt_const (by rw [h0, norm_zero]; exact hε)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨δ, hδ, fun p y hp ↦ hδ' p (mem_ball_zero_iff.2 hp) y (mem_univ y)⟩

theorem IsFibreGerm.comp [CompactSpace N] {E E₂ : (ℝ × ℂ) × N → ℝ × ℂ} (h : IsFibreGerm J E)
    (h₂ : IsFibreGerm J E₂) : IsFibreGerm J fun q ↦ E (E₂ q, q.2) := by
  intro ε hε
  obtain ⟨F, F', hF, δ, hδ, hFE⟩ := h ε hε
  obtain ⟨F₂, F₂', hF₂, δ₂, hδ₂, hFE₂⟩ := h₂ ε hε
  obtain ⟨δ₃, hδ₃, h3⟩ := exists_forall_norm_lt
    (fun y ↦ hF₂.contMDiff.continuous.continuousAt) hF₂.map_zero hδ
  refine ⟨_, _, hF.comp hF₂, min δ₂ δ₃, lt_min hδ₂ hδ₃, fun p y hp ↦ ?_⟩
  change F (F₂ (p, y), y) = E (E₂ (p, y), y)
  rw [hFE _ _ (h3 p y (hp.trans_le (min_le_right _ _))),
    hFE₂ p y (hp.trans_le (min_le_left _ _))]

theorem IsFibreGerm.congr {E E₂ : (ℝ × ℂ) × N → ℝ × ℂ} (h : IsFibreGerm J E) {δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ p y, ‖p‖ < δ → E₂ (p, y) = E (p, y)) : IsFibreGerm J E₂ := by
  intro ε hε
  obtain ⟨F, F', hF, δ', hδ', hFE⟩ := h ε hε
  exact ⟨F, F', hF, min δ' δ, lt_min hδ' hδ, fun p y hp ↦
    (hFE p y (hp.trans_le (min_le_left _ _))).trans (hE p y (hp.trans_le (min_le_right _ _))).symm⟩

section Main

variable [FiniteDimensional ℝ EN] [J.Boundaryless] [IsManifold J ∞ N]

variable (J N) in
/-- **Germs near the identity.** -/
theorem exists_isFibreGerm_of_lipschitz :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ {r : ℝ}, 0 < r → ∀ e : (ℝ × ℂ) × N → ℝ × ℂ,
      ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ e (ball 0 r ×ˢ univ) →
      (∀ y, e (0, y) = 0) → (∀ w y, ‖w‖ < r → (e ((0, w), y)).1 = 0) →
      (∀ y, LipschitzOnWith η (fun p ↦ e (p, y)) (ball 0 r)) →
      IsFibreGerm J fun q ↦ q.1 + e q := by
  obtain ⟨η, hη, h⟩ := exists_isFibreDiffeo_of_lipschitz J N
  refine ⟨η, hη, fun {r} hr e he h0 h1 hL ε hε ↦ ?_⟩
  have hb : ball (0 : ℝ × ℂ) (min ε r) ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  obtain ⟨F, F', hF, hFe⟩ := h (lt_min hε hr) e (he.mono (prod_mono hb subset_rfl)) h0
    (fun w y hw ↦ h1 w y (hw.trans_le (min_le_right _ _))) fun y ↦ (hL y).mono hb
  exact ⟨F, F', { hF with eq_self := fun p y hp ↦ hF.eq_self p y ((min_le_left _ _).trans hp) },
    _, half_pos (lt_min hε hr), hFe⟩

/-- An invertible linear map that preserves the plane `0 × ℂ` has an inverse that preserves this
plane. -/
theorem fst_inverse_eq_zero {A B : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)} (hBA : B * A = 1)
    (hA : ∀ w : ℂ, (A (0, w)).1 = 0) (w : ℂ) : (B (0, w)).1 = 0 := by
  have hBA' : ∀ v, B (A v) = v := fun v ↦ DFunLike.congr_fun hBA v
  let A' : ℂ →ₗ[ℝ] ℂ := (LinearMap.snd ℝ ℝ ℂ).comp (A.toLinearMap.comp (LinearMap.inr ℝ ℝ ℂ))
  have hAA' : ∀ w, A (0, w) = (0, A' w) := fun w ↦ Prod.ext (hA w) rfl
  have hinj : Injective A' := fun w w' h ↦ by
    have h1 : A (0, w) = A (0, w') := by rw [hAA', hAA', h]
    have h2 := congrArg B h1
    rw [hBA', hBA'] at h2
    exact congrArg Prod.snd h2
  obtain ⟨w', rfl⟩ := LinearMap.surjective_of_injective hinj w
  rw [← hAA', hBA']

/-- **Linear germs.** Let `R_y` be a smooth family of linear maps of `ℝ × ℂ` that preserve `0 × ℂ`,
such that `1 + t(R_y - 1)` is invertible for `0 ≤ t ≤ 1`. Then `R` is a germ of a family of
diffeomorphisms of `ℝ₊ × ℂ`. -/
theorem isFibreGerm_linear [CompactSpace N] {R : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)}
    (hR : ContMDiff J 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ R) (h0 : ∀ y w, (R y (0, w)).1 = 0)
    (hu : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (R y - 1))) :
    IsFibreGerm J fun q ↦ R q.2 q.1 := by
  obtain ⟨η, hη, hsmall⟩ := exists_isFibreGerm_of_lipschitz J N
  let A : ℝ → N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun t y ↦ 1 + t • (R y - 1)
  let S : ℝ → N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun t y ↦ Ring.inverse (A t y) * (R y - 1)
  have hinv : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Ring.inverse (A t y) := by
    intro y t ht
    obtain ⟨U, hU⟩ := hu y t ht
    change ContDiffAt ℝ ∞ Ring.inverse (1 + t • (R y - 1))
    rw [← hU]
    exact contDiffAt_ringInverse ℝ U
  have hS : ContinuousOn (uncurry S) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hA : Continuous (uncurry A) := by
      have := hR.continuous
      fun_prop
    have h1 : ContinuousAt (Ring.inverse ∘ uncurry A) (t, y) :=
      ContinuousAt.comp (g := Ring.inverse) (hinv y t ht).continuousAt hA.continuousAt
    exact h1.mul ((hR.continuous.comp continuous_snd).sub continuous_const).continuousAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hS
  obtain ⟨m, hm⟩ := exists_nat_gt (K / η)
  have hη' : (0 : ℝ) < η := hη
  have key : ∀ j : ℕ, j ≤ m → IsFibreGerm J fun q : (ℝ × ℂ) × N ↦ A (j / m) q.2 q.1 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine isFibreGerm_fst.congr one_pos fun p y _ ↦ ?_
      change p + (((0 : ℕ) : ℝ) / m) • (R y - 1) p = p
      rw [Nat.cast_zero, zero_div, zero_smul, add_zero]
    | succ j ih =>
      intro hj
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos j).trans_le hj
      have ht : ((j : ℝ) / m) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm0).2 (by exact_mod_cast (Nat.le_succ j).trans hj)⟩
      have hAinv : ∀ y, Ring.inverse (A (j / m) y) * A (j / m) y = 1 := fun y ↦
        Ring.inverse_mul_cancel _ (hu y _ ht)
      have hAinv' : ∀ y, A (j / m) y * Ring.inverse (A (j / m) y) = 1 := fun y ↦
        Ring.mul_inverse_cancel _ (hu y _ ht)
      have hstep : IsFibreGerm J fun q : (ℝ × ℂ) × N ↦
          q.1 + (1 / m : ℝ) • S (j / m) q.2 q.1 := by
        refine hsmall one_pos _ ?_ (fun y ↦ by rw [map_zero, smul_zero]) (fun w y _ ↦ ?_)
          fun y ↦ ?_
        · refine ContMDiff.contMDiffOn ?_
          have h1 : ContMDiff J 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ (S (j / m)) := by
            intro y
            have h2 : ContDiffAt ℝ ∞ (fun T : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) ↦
                Ring.inverse (1 + ((j : ℝ) / m) • (T - 1)) * (T - 1)) (R y) := by
              refine ContDiffAt.mul ?_ (contDiffAt_id.sub contDiffAt_const)
              have h3 : ContDiffAt ℝ ∞ (fun T : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) ↦
                  1 + ((j : ℝ) / m) • (T - 1)) (R y) := by fun_prop
              exact ContDiffAt.comp (g := Ring.inverse) (R y) (hinv y _ ht) h3
            exact ContMDiffAt.comp y h2.contMDiffAt (hR y)
          exact (contDiff_const_smul (1 / m : ℝ)).contMDiff.comp
            ((h1.comp contMDiff_snd).clm_apply contMDiff_fst)
        · change (1 / m : ℝ) * (Ring.inverse (A (j / m) y) ((R y - 1) (0, w))).1 = 0
          have h1 : (R y - 1) (0, w) = (0, ((R y - 1) (0, w)).2) :=
            Prod.ext (by change (R y (0, w)).1 - 0 = 0; rw [h0, sub_zero]) rfl
          have h2 : ∀ w : ℂ, (A (j / m) y (0, w)).1 = 0 := fun w ↦ by
            change 0 + ((j : ℝ) / m) * ((R y (0, w)).1 - 0) = 0
            rw [h0, sub_zero, mul_zero, add_zero]
          rw [h1, fst_inverse_eq_zero (hAinv y) h2, mul_zero]
        · refine (LipschitzWith.of_dist_le_mul fun p p' ↦ ?_).lipschitzOnWith
          rw [dist_smul₀, dist_eq_norm, dist_eq_norm, ← map_sub,
            Real.norm_of_nonneg (by positivity)]
          have h1 := (S (j / m) y).le_of_opNorm_le (hK (j / m, y) ⟨ht, mem_univ y⟩) (p - p')
          calc 1 / (m : ℝ) * ‖S (j / m) y (p - p')‖ ≤ 1 / m * (K * ‖p - p'‖) := by gcongr
            _ = K / m * ‖p - p'‖ := by ring
            _ ≤ η * ‖p - p'‖ := by
              gcongr
              rw [div_lt_iff₀ hη'] at hm
              rw [div_le_iff₀ hm0]
              linarith
      refine ((ih ((Nat.le_succ j).trans hj)).comp hstep).congr one_pos fun p y _ ↦ ?_
      change A ((j + 1 : ℕ) / m) y p =
        A (j / m) y (p + (1 / m : ℝ) • (Ring.inverse (A (j / m) y) * (R y - 1)) p)
      have h1 : A (j / m) y ((Ring.inverse (A (j / m) y) * (R y - 1)) p) = (R y - 1) p := by
        change (A (j / m) y * Ring.inverse (A (j / m) y)) ((R y - 1) p) = _
        rw [hAinv']
        rfl
      rw [map_add, map_smul, h1]
      change p + (((j + 1 : ℕ) : ℝ) / m) • (R y - 1) p =
        p + ((j : ℝ) / m) • (R y - 1) p + (1 / m : ℝ) • (R y - 1) p
      push_cast
      rw [add_assoc, ← add_smul]
      congr 2
      ring
  by_cases hm0 : m = 0
  · subst hm0
    -- Then the bound is negative, and `N` is empty.
    rcases isEmpty_or_nonempty N with hN | ⟨⟨y⟩⟩
    · exact isFibreGerm_fst.congr one_pos fun p y _ ↦ hN.elim y
    · have h1 := (norm_nonneg _).trans (hK (0, y) ⟨left_mem_Icc.2 zero_le_one, mem_univ y⟩)
      rw [Nat.cast_zero, div_lt_iff₀ hη', zero_mul] at hm
      exact absurd h1 hm.not_ge
  · refine (key m le_rfl).congr one_pos fun p y _ ↦ ?_
    change _ = (1 + ((m : ℝ) / m) • (R y - 1)) p
    rw [div_self (Nat.cast_ne_zero.2 hm0), one_smul, add_sub_cancel]

/-- The derivatives of a map at the origin in the directions of `ℝ × ℂ`. -/
theorem hasDerivAt_fst_smul {f : ℝ × ℂ → ℝ × ℂ} {D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)}
    (hf : HasFDerivAt f D 0) (v : ℝ × ℂ) : HasDerivAt (fun t : ℝ ↦ (f (t • v)).1) (D v).1 0 := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h3 : HasFDerivAt f D ((0 : ℝ) • v) := by rwa [zero_smul]
  exact hasFDerivAt_fst.comp_hasDerivAt 0 (h3.comp_hasDerivAt 0 h2)

theorem eventually_norm_smul_lt {r : ℝ} (hr : 0 < r) (v : ℝ × ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < r := by
  have h1 : Continuous fun t : ℝ ↦ ‖t • v‖ := by fun_prop
  exact (h1.tendsto' 0 0 (by simp)).eventually_lt_const hr

/-- The differential at the origin of a map that preserves `0 × ℂ` preserves `0 × ℂ`. -/
theorem fst_fderiv_eq_zero {f : ℝ × ℂ → ℝ × ℂ} {D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)}
    (hf : HasFDerivAt f D 0) {r : ℝ} (hr : 0 < r) (h0 : ∀ w : ℂ, ‖w‖ < r → (f (0, w)).1 = 0)
    (w : ℂ) : (D (0, w)).1 = 0 := by
  refine (hasDerivAt_fst_smul hf (0, w)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_norm_smul_lt hr (0, w)] with t ht
  rw [Prod.smul_mk, smul_zero] at ht ⊢
  refine h0 _ ?_
  rwa [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at ht

/-- **Germs with a given differential.** Let `E_y` be a smooth family of maps near the origin of
`ℝ × ℂ` with `E_y(0) = 0` and `E_y(0 × ℂ) ⊆ 0 × ℂ`, and let `R_y` be the differential of `E_y` at
the origin. If `1 + t(R_y - 1)` is invertible for `0 ≤ t ≤ 1`, then `E` is a germ of a family of
diffeomorphisms of `ℝ₊ × ℂ`. -/
theorem isFibreGerm_of_fderiv [CompactSpace N] {E : (ℝ × ℂ) × N → ℝ × ℂ} {r : ℝ} (hr : 0 < r)
    (hE : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ E (ball 0 r ×ˢ univ))
    (hE0 : ∀ y, E (0, y) = 0) (hE1 : ∀ w y, ‖w‖ < r → (E ((0, w), y)).1 = 0)
    (hu : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (fderiv ℝ (fun p ↦ E (p, y)) 0 - 1))) :
    IsFibreGerm J E := by
  let R : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun y ↦ fderiv ℝ (fun p ↦ E (p, y)) 0
  have hEat : ∀ y, ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ E (0, y) := fun y ↦
    hE.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hr, mem_univ y⟩)
  have hslice : ∀ y, ContDiffAt ℝ ∞ (fun p ↦ E (p, y)) 0 := fun y ↦
    (ContMDiffAt.comp (0 : ℝ × ℂ) (g := E) (hEat y)
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
  have hd : ∀ y, HasFDerivAt (fun p ↦ E (p, y)) (R y) 0 := fun y ↦
    ((hslice y).differentiableAt (by simp)).hasFDerivAt
  have hR : ContMDiff J 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ R := fun y ↦
    ContMDiffAt.comp y (contMDiffAt_fderiv_fst (hEat y)) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hR0 : ∀ y w, (R y (0, w)).1 = 0 := fun y ↦
    fst_fderiv_eq_zero (hd y) hr fun w hw ↦ hE1 w y hw
  have hR1 : ∀ y, IsUnit (R y) := fun y ↦ by
    have h1 := hu y 1 (right_mem_Icc.2 zero_le_one)
    rwa [one_smul, add_sub_cancel] at h1
  let B : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun y ↦ Ring.inverse (R y)
  have hB : ContMDiff J 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ B := fun y ↦ by
    obtain ⟨U, hU⟩ := hR1 y
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (R y) := by
      rw [← hU]
      exact contDiffAt_ringInverse ℝ U
    exact ContMDiffAt.comp y h1.contMDiffAt (hR y)
  have hBR : ∀ y, B y * R y = 1 := fun y ↦ Ring.inverse_mul_cancel _ (hR1 y)
  have hRB : ∀ y, R y * B y = 1 := fun y ↦ Ring.mul_inverse_cancel _ (hR1 y)
  let e : (ℝ × ℂ) × N → ℝ × ℂ := fun q ↦ B q.2 (E q) - q.1
  have he : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ e (ball 0 r ×ˢ univ) :=
    ((hB.comp contMDiff_snd).contMDiffOn.clm_apply hE).sub contMDiffOn_fst
  have he0 : ∀ y, e (0, y) = 0 := fun y ↦ by
    change B y (E (0, y)) - 0 = 0
    rw [hE0, map_zero, sub_zero]
  have hde : ∀ y, fderiv ℝ (fun p ↦ e (p, y)) 0 = 0 := fun y ↦ by
    have h1 := (((B y).hasFDerivAt.comp 0 (hd y)).sub (hasFDerivAt_id (0 : ℝ × ℂ))).fderiv
    refine h1.trans ?_
    change B y * R y - 1 = 0
    rw [hBR, sub_self]
  obtain ⟨η, hη, hsmall⟩ := exists_isFibreGerm_of_lipschitz J N
  obtain ⟨δ, hδ, hL⟩ := exists_lipschitzOnWith_of_fderiv_eq_zero
    (fun y ↦ he.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hr, mem_univ y⟩)) hde hη
  have hb : ball (0 : ℝ × ℂ) (min δ r) ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  have h1 : IsFibreGerm J fun q ↦ q.1 + e q := by
    refine hsmall (lt_min hδ hr) e (he.mono (prod_mono hb subset_rfl)) he0 (fun w y hw ↦ ?_)
      fun y ↦ (hL y).mono (ball_subset_ball (min_le_left _ _))
    change (B y (E ((0, w), y))).1 - 0 = 0
    have h2 : E ((0, w), y) = (0, (E ((0, w), y)).2) :=
      Prod.ext (hE1 w y (hw.trans_le (min_le_right _ _))) rfl
    rw [h2, fst_inverse_eq_zero (hBR y) (hR0 y), sub_zero]
  refine ((isFibreGerm_linear hR hR0 hu).comp h1).congr one_pos fun p y _ ↦ ?_
  change _ = R y (p + (B y (E (p, y)) - p))
  rw [add_sub_cancel]
  exact (DFunLike.congr_fun (hRB y) (E (p, y))).symm

end Main

end TopComb
