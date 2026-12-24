module

public import TopComb.TransformationGroups.SmoothKnots.EmbeddedExtension
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Families of diffeomorphisms of the half-space `ℝ₊ × ℂ`

Let `N` be a manifold. This file constructs smooth families `F_y`, `y ∈ N`, of diffeomorphisms of
`ℝ × ℂ` that preserve the half-space `ℝ₊ × ℂ` and the origin and are the identity off a ball, with a
given germ at the origin. They change a tubular neighbourhood `(ℝ₊ × ℂ) × Σ` of a submanifold
`Σ ⊆ ∂X` of codimension two (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, pp. 335-336).

* `TopComb.IsFibreDiffeo`: the families;
* `TopComb.exists_isFibreDiffeo_of_lipschitz`: small perturbations of the identity.
-/

@[expose] public section

noncomputable section

open Set Function Metric Manifold Topology Module Filter TauCeti

open scoped ContDiff Manifold NNReal

namespace TopComb

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ EN] [J.Boundaryless] [IsManifold J ∞ N]

/-- **Families of local diffeomorphisms.** A smooth map `(p, y) ↦ (F(p, y), y)` is a local
diffeomorphism if the differentials of `p ↦ F(p, y)` are injective. -/
theorem isLocalDiffeomorph_prodMk_snd {F : E × N → E}
    (hF : ContMDiff (𝓘(ℝ, E).prod J) 𝓘(ℝ, E) ∞ F)
    (hinj : ∀ p y, Injective (fderiv ℝ (fun p ↦ F (p, y)) p)) :
    IsLocalDiffeomorph (𝓘(ℝ, E).prod J) (𝓘(ℝ, E).prod J) ∞ fun q : E × N ↦ (F q, q.2) := by
  rintro ⟨p, y⟩
  have hG : ContMDiff (𝓘(ℝ, E).prod J) (𝓘(ℝ, E).prod J) ∞ fun q : E × N ↦ (F q, q.2) :=
    hF.prodMk contMDiff_snd
  refine isLocalDiffeomorphAt_of_injective_mfderiv hG.contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  have hFd := (hF (p, y)).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓘(ℝ, E).prod J) (𝓘(ℝ, E).prod J) (fun q : E × N ↦ (F q, q.2)) (p, y) =
      (mfderiv (𝓘(ℝ, E).prod J) 𝓘(ℝ, E) F (p, y)).prod
        (mfderiv (𝓘(ℝ, E).prod J) J Prod.snd (p, y)) :=
    mfderiv_prodMk hFd mdifferentiableAt_snd
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨v, w⟩ hvw
  rw [h1] at hvw
  have hw : w = 0 := by
    have h2 := congrArg Prod.snd hvw
    rw [mfderiv_snd] at h2
    exact h2
  subst hw
  have h3 : HasMFDerivAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod J) (fun p : E ↦ (p, y)) p
      ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)).prod
        (0 : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace J y)) :=
    (hasMFDerivAt_id p).prodMk (hasMFDerivAt_const y p)
  have h4 := (HasMFDerivAt.comp p hFd.hasMFDerivAt h3).mfderiv
  have h5 : v = 0 := by
    have h6 : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F ∘ fun p ↦ (p, y)) p) := by
      rw [mfderiv_eq_fderiv]
      exact hinj p y
    refine (injective_iff_map_eq_zero _).1 h6 v ?_
    rw [h4]
    exact congrArg Prod.fst hvw
  rw [h5]
  rfl

end Local

/-! ### Families of diffeomorphisms -/

variable (J) in
/-- **Families of diffeomorphisms of `ℝ₊ × ℂ`.** Smooth maps `F, F' : (ℝ × ℂ) × N → ℝ × ℂ` such that
`F'(·, y)` is the inverse of `F(·, y)` for all `y`, the half-space `ℝ₊ × ℂ` and the origin are
preserved, and `F(p, y) = p` for `‖p‖ ≥ ε`. -/
structure IsFibreDiffeo (ε : ℝ) (F F' : (ℝ × ℂ) × N → ℝ × ℂ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ F
  contMDiff_inv : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ F'
  left_inv : ∀ p y, F' (F (p, y), y) = p
  right_inv : ∀ p y, F (F' (p, y), y) = p
  eq_self : ∀ p y, ε ≤ ‖p‖ → F (p, y) = p
  map_zero : ∀ y, F (0, y) = 0
  nonneg_iff : ∀ p y, 0 ≤ (F (p, y)).1 ↔ 0 ≤ p.1

namespace IsFibreDiffeo

variable {ε : ℝ} {F F' F₂ F₂' : (ℝ × ℂ) × N → ℝ × ℂ}

theorem symm (h : IsFibreDiffeo J ε F F') : IsFibreDiffeo J ε F' F where
  contMDiff := h.contMDiff_inv
  contMDiff_inv := h.contMDiff
  left_inv := h.right_inv
  right_inv := h.left_inv
  eq_self p y hp := by
    have h1 := h.left_inv p y
    rwa [h.eq_self p y hp] at h1
  map_zero y := by
    have h1 := h.left_inv 0 y
    rwa [h.map_zero] at h1
  nonneg_iff p y := by rw [← h.nonneg_iff (F' (p, y)) y, h.right_inv]

theorem comp (h : IsFibreDiffeo J ε F F') (h₂ : IsFibreDiffeo J ε F₂ F₂') :
    IsFibreDiffeo J ε (fun q ↦ F (F₂ q, q.2)) (fun q ↦ F₂' (F' q, q.2)) where
  contMDiff := h.contMDiff.comp (h₂.contMDiff.prodMk contMDiff_snd)
  contMDiff_inv := h₂.contMDiff_inv.comp (h.contMDiff_inv.prodMk contMDiff_snd)
  left_inv p y := by
    change F₂' (F' (F (F₂ (p, y), y), y), y) = p
    rw [h.left_inv, h₂.left_inv]
  right_inv p y := by
    change F (F₂ (F₂' (F' (p, y), y), y), y) = p
    rw [h₂.right_inv, h.right_inv]
  eq_self p y hp := by
    change F (F₂ (p, y), y) = p
    rw [h₂.eq_self p y hp, h.eq_self p y hp]
  map_zero y := by
    change F (F₂ (0, y), y) = 0
    rw [h₂.map_zero, h.map_zero]
  nonneg_iff p y := (h.nonneg_iff _ y).trans (h₂.nonneg_iff p y)

theorem id (ε : ℝ) : IsFibreDiffeo J ε (N := N) Prod.fst Prod.fst where
  contMDiff := contMDiff_fst
  contMDiff_inv := contMDiff_fst
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  eq_self _ _ _ := rfl
  map_zero _ := rfl
  nonneg_iff _ _ := Iff.rfl

end IsFibreDiffeo

variable [FiniteDimensional ℝ EN] [J.Boundaryless] [IsManifold J ∞ N]

/-- **Perturbations of the identity by contractions.** -/
theorem isFibreDiffeo_of_contracting {ε : ℝ} {u : (ℝ × ℂ) × N → ℝ × ℂ}
    (hu : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ u)
    (hL : ∀ y, LipschitzWith (1 / 2) fun p ↦ u (p, y)) (hε : ∀ p y, ε ≤ ‖p‖ → u (p, y) = 0)
    (h0 : ∀ y, u (0, y) = 0) (h1 : ∀ w y, (u ((0, w), y)).1 = 0) :
    ∃ F', IsFibreDiffeo J ε (fun q ↦ q.1 + u q) F' := by
  have hF : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ fun q : (ℝ × ℂ) × N ↦ q.1 + u q :=
    contMDiff_fst.add hu
  have hc : ∀ (q : ℝ × ℂ) y, ContractingWith (1 / 2) fun p ↦ q - u (p, y) := fun q y ↦
    ⟨by rw [← NNReal.coe_lt_coe]; norm_num, by
      simpa using (LipschitzWith.const q).sub (hL y)⟩
  have hfix : ∀ (p q : ℝ × ℂ) y, p + u (p, y) = q ↔ IsFixedPt (fun p ↦ q - u (p, y)) p := by
    intro p q y
    rw [IsFixedPt, sub_eq_iff_eq_add, eq_comm]
  have hbij : Bijective fun q : (ℝ × ℂ) × N ↦ (q.1 + u q, q.2) := by
    constructor
    · rintro ⟨p, y⟩ ⟨p', y'⟩ h
      obtain rfl : y = y' := congrArg Prod.snd h
      have h2 := (hfix p _ y).1 (congrArg Prod.fst h)
      have h3 := (hfix p' _ y).1 rfl
      exact Prod.ext
        (((hc _ y).fixedPoint_unique h2).trans ((hc _ y).fixedPoint_unique h3).symm) rfl
    · rintro ⟨q, y⟩
      exact ⟨((hc q y).fixedPoint, y), Prod.ext ((hfix _ _ _).2 (hc q y).fixedPoint_isFixedPt) rfl⟩
  have hd : ∀ y, Differentiable ℝ fun p ↦ u (p, y) := fun y ↦ by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun p ↦ u (p, y) :=
      hu.comp (contMDiff_id.prodMk contMDiff_const)
    exact h2.contDiff.differentiable (by simp)
  have hloc := isLocalDiffeomorph_prodMk_snd hF fun p y ↦ by
    have h2 : fderiv ℝ (fun p ↦ p + u (p, y)) p =
        ContinuousLinearMap.id ℝ (ℝ × ℂ) + fderiv ℝ (fun p ↦ u (p, y)) p := by
      exact ((hasFDerivAt_id p).add (hd y p).hasFDerivAt).fderiv
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h3 : v + fderiv ℝ (fun p ↦ u (p, y)) p v = 0 := by
      have := DFunLike.congr_fun h2 v
      exact this.symm.trans hv
    have h4 := (fderiv ℝ (fun p ↦ u (p, y)) p).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ (hL y)) v
    rw [← neg_eq_of_add_eq_zero_right h3, norm_neg] at h4
    have h5 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by simpa using h4
    exact norm_le_zero_iff.1 (by linarith)
  let G := hloc.diffeomorphOfBijective hbij
  have hG : ∀ q, G q = (q.1 + u q, q.2) := fun q ↦
    congrFun (hloc.coe_diffeomorphOfBijective hbij) q
  have hG2 : ∀ q, (G.symm q).2 = q.2 := fun q ↦ by
    have h2 := congrArg Prod.snd (G.apply_symm_apply q)
    rwa [hG] at h2
  refine ⟨fun q ↦ (G.symm q).1, hF, contMDiff_fst.comp G.symm.contMDiff, fun p y ↦ ?_, fun p y ↦ ?_,
    fun p y hp ↦ ?_, fun y ↦ ?_, fun p y ↦ ?_⟩
  · change (G.symm (p + u (p, y), y)).1 = p
    rw [← hG (p, y), G.symm_apply_apply]
  · have h2 := G.apply_symm_apply (p, y)
    rw [hG] at h2
    have h3 : G.symm (p, y) = ((G.symm (p, y)).1, y) := Prod.ext rfl (hG2 _)
    have h4 := congrArg Prod.fst h2
    rw [h3] at h4
    exact h4
  · change p + u (p, y) = p
    rw [hε p y hp, add_zero]
  · change 0 + u (0, y) = 0
    rw [h0, add_zero]
  · change 0 ≤ p.1 + (u (p, y)).1 ↔ 0 ≤ p.1
    have h2 : |(u (p, y)).1| ≤ 1 / 2 * |p.1| := by
      have h3 := (hL y).dist_le_mul p (0, p.2)
      have h4 : dist p (0, p.2) = |p.1| := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
      have h5 : |(u (p, y)).1| ≤ dist (u (p, y)) (u ((0, p.2), y)) := by
        rw [Prod.dist_eq, h1, Real.dist_eq, sub_zero]
        exact le_max_left _ _
      rw [h4] at h3
      simpa using h5.trans h3
    rcases abs_cases p.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h2 <;>
      constructor <;> intro h5 <;> linarith [abs_le.1 h2]

variable (J N) in
/-- **Small perturbations of the identity.** There is a constant `η > 0` such that for every family
`e_y` of maps with Lipschitz constant `η` on the ball of radius `δ` that vanish at the origin and
are tangent to `0 × ℂ` along `0 × ℂ`, there is a family of diffeomorphisms with support in the ball
of radius `δ` that is `p + e_y(p)` near the origin. -/
theorem exists_isFibreDiffeo_of_lipschitz :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ {δ : ℝ}, 0 < δ → ∀ e : (ℝ × ℂ) × N → ℝ × ℂ,
      ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ e (ball 0 δ ×ˢ univ) →
      (∀ y, e (0, y) = 0) → (∀ w y, ‖w‖ < δ → (e ((0, w), y)).1 = 0) →
      (∀ y, LipschitzOnWith η (fun p ↦ e (p, y)) (ball 0 δ)) →
      ∃ F F', IsFibreDiffeo J δ F F' ∧ ∀ p y, ‖p‖ < δ / 2 → F (p, y) = p + e (p, y) := by
  let b : ContDiffBump (0 : ℝ × ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    one_ne_zero
  refine ⟨1 / (2 * (1 + C)), by positivity, fun {δ} hδ e he h0 h1 hL ↦ ?_⟩
  let u : (ℝ × ℂ) × N → ℝ × ℂ := fun q ↦ b (δ⁻¹ • q.1) • e q
  have hbL : ∀ p p' : ℝ × ℂ, |b (δ⁻¹ • p) - b (δ⁻¹ • p')| ≤ C * (δ⁻¹ * ‖p - p'‖) := by
    intro p p'
    have h2 := hC.dist_le_mul (δ⁻¹ • p) (δ⁻¹ • p')
    rwa [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hδ).le, Real.dist_eq, dist_eq_norm] at h2
  have hbout : ∀ p : ℝ × ℂ, 3 / 4 * δ ≤ ‖p‖ → b (δ⁻¹ • p) = 0 := fun p hp ↦ by
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, inv_mul_eq_div,
      le_div_iff₀ hδ]
    exact hp
  have hu : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞ u := by
    rintro ⟨p, y⟩
    by_cases hp : ‖p‖ < δ
    · have h2 : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod J) 𝓘(ℝ, ℝ) ∞
          (fun q : (ℝ × ℂ) × N ↦ b (δ⁻¹ • q.1)) (p, y) :=
        ((b.contDiff.comp (contDiff_const_smul δ⁻¹)).contMDiff.comp contMDiff_fst) _
      exact h2.smul (he.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨by rwa [mem_ball_zero_iff], mem_univ y⟩))
    · have h2 : ∀ᶠ q : (ℝ × ℂ) × N in 𝓝 (p, y), u q = 0 := by
        have h3 : ∀ᶠ q : (ℝ × ℂ) × N in 𝓝 (p, y), 3 / 4 * δ < ‖q.1‖ :=
          (continuous_norm.comp continuous_fst).continuousAt.eventually_const_lt
            (by change _ < ‖p‖; linarith)
        filter_upwards [h3] with q hq
        change b (δ⁻¹ • q.1) • e q = 0
        rw [hbout _ hq.le, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq h2
  have heq : ∀ y, ∀ p ∈ ball (0 : ℝ × ℂ) δ, ‖e (p, y)‖ ≤ 1 / (2 * (1 + C)) * δ := by
    intro y p hp
    have h2 := (hL y).dist_le_mul p hp 0 (mem_ball_self hδ)
    beta_reduce at h2
    rw [h0, dist_zero_right, dist_zero_right] at h2
    refine h2.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hp).le (by positivity)
  have hC1 : (0 : ℝ) < 1 + C := by positivity
  -- The estimate for `p` in the ball.
  have key : ∀ y, ∀ p ∈ ball (0 : ℝ × ℂ) δ, ∀ p', ‖u (p, y) - u (p', y)‖ ≤ 1 / 2 * ‖p - p'‖ := by
    intro y p hp p'
    have h2 : ‖(b (δ⁻¹ • p) - b (δ⁻¹ • p')) • e (p, y)‖ ≤ C / (2 * (1 + C)) * ‖p - p'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hbL p p') (heq y p hp) (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    by_cases hp' : p' ∈ ball (0 : ℝ × ℂ) δ
    · have h3 : u (p, y) - u (p', y) = (b (δ⁻¹ • p) - b (δ⁻¹ • p')) • e (p, y) +
          b (δ⁻¹ • p') • (e (p, y) - e (p', y)) := by
        change b (δ⁻¹ • p) • e (p, y) - b (δ⁻¹ • p') • e (p', y) = _
        module
      have h4 : ‖b (δ⁻¹ • p') • (e (p, y) - e (p', y))‖ ≤ 1 / (2 * (1 + C)) * ‖p - p'‖ := by
        rw [norm_smul, Real.norm_of_nonneg b.nonneg]
        have h5 := (hL y).norm_sub_le hp hp'
        push_cast at h5
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h5
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add h2 h4).trans_eq ?_)
      field_simp
      ring
    · have h3 : b (δ⁻¹ • p') = 0 := hbout _ (by
        rw [mem_ball_zero_iff, not_lt] at hp'
        linarith)
      have h4 : u (p, y) - u (p', y) = (b (δ⁻¹ • p) - b (δ⁻¹ • p')) • e (p, y) := by
        change b (δ⁻¹ • p) • e (p, y) - b (δ⁻¹ • p') • e (p', y) = _
        rw [h3]
        module
      rw [h4]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hout : ∀ y, ∀ p ∉ ball (0 : ℝ × ℂ) δ, u (p, y) = 0 := fun y p hp ↦ by
    change b (δ⁻¹ • p) • e (p, y) = 0
    rw [hbout _ (by rw [mem_ball_zero_iff, not_lt] at hp; linarith), zero_smul]
  have huL : ∀ y, LipschitzWith (1 / 2) fun p ↦ u (p, y) := by
    refine fun y ↦ LipschitzWith.of_dist_le_mul fun p p' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    by_cases hp : p ∈ ball (0 : ℝ × ℂ) δ
    · exact key y p hp p'
    by_cases hp' : p' ∈ ball (0 : ℝ × ℂ) δ
    · rw [norm_sub_rev, norm_sub_rev p]
      exact key y p' hp' p
    · rw [hout y p hp, hout y p' hp', sub_zero, norm_zero]
      positivity
  have hu0 : ∀ y, u (0, y) = 0 := fun y ↦ by
    change b _ • e (0, y) = 0
    rw [h0, smul_zero]
  have hu1 : ∀ w y, (u ((0, w), y)).1 = 0 := fun w y ↦ by
    change b (δ⁻¹ • ((0 : ℝ), w)) * (e ((0, w), y)).1 = 0
    by_cases hw : ‖w‖ < δ
    · rw [h1 w y hw, mul_zero]
    · rw [hbout _ (by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
        linarith), zero_mul]
  obtain ⟨F', hF'⟩ := isFibreDiffeo_of_contracting (ε := δ) hu huL
    (fun p y hp ↦ hout y p (by rwa [mem_ball_zero_iff, not_lt])) hu0 hu1
  refine ⟨_, F', hF', fun p y hp ↦ ?_⟩
  change p + b (δ⁻¹ • p) • e (p, y) = _
  rw [b.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, inv_mul_eq_div,
    div_le_iff₀ hδ]
  change _ ≤ 1 / 2 * δ
  linarith

end TopComb
