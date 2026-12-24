module

public import TopComb.TransformationGroups.SmoothKnots.BaseTubeChange
public import TopComb.TransformationGroups.SmoothKnots.FibreGerm

/-!
# Uniqueness of base tubes

Let `κ : (ℝ₊ × ℂ) × N → X` and `κ' : (ℝ₊ × ℂ) × N' → X` be tubular neighbourhoods of the closed,
connected submanifold `Σ ⊆ ∂X` of codimension two in `∂X`. There is a diffeomorphism `g` of `X` that
fixes the points of `Σ` such that, near `Σ`, `g(κ(p, y)) = κ'(L_y(p), y')`, where `L_y` is the
identity on `ℝ₊` and a rotation of `ℂ`, or a rotation composed with the conjugation (see
G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 336).

* `TopComb.IsBaseTube.exists_rotation`: this statement.
-/

@[expose] public section

noncomputable section

open Set Function Metric Manifold Topology Module Filter TauCeti

open scoped ContDiff Manifold NNReal ComplexConjugate

namespace TopComb

/-! ### Linear algebra -/

/-- Real linear maps of `ℂ` are of the form `w ↦ α w + β w̄`. -/
theorem exists_eq_mul_add_mul_conj (T : ℂ →ₗ[ℝ] ℂ) (w : ℂ) :
    T w = (T 1 - Complex.I * T Complex.I) / 2 * w +
      (T 1 + Complex.I * T Complex.I) / 2 * conj w := by
  have h1 : T w = (w.re : ℂ) * T 1 + (w.im : ℂ) * T Complex.I := by
    have h2 : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp [Complex.re_add_im]
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h3 : conj w = (w.re : ℂ) - w.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h1, h3]
  have h4 : w = (w.re : ℂ) + w.im * Complex.I := (Complex.re_add_im w).symm
  linear_combination (T Complex.I * w.im) * Complex.I_sq - (T 1 - Complex.I * T Complex.I) / 2 * h4

/-- The coefficients of an injective map `w ↦ α w + β w̄` have different absolute values. -/
theorem norm_ne_norm_of_injective {α β : ℂ} (h : ∀ w : ℂ, α * w + β * conj w = 0 → w = 0) :
    ‖α‖ ≠ ‖β‖ := by
  intro hαβ
  by_cases hα : α = 0
  · have hβ : β = 0 := by rw [← norm_eq_zero, ← hαβ, hα, norm_zero]
    exact one_ne_zero (h 1 (by rw [hα, hβ]; simp))
  · obtain ⟨w, hw⟩ := IsSquare.exists_sq (-β / α) (IsAlgClosed.isSquare _)
    have h1 : ‖w‖ = 1 := by
      have h2 : ‖w‖ ^ 2 = 1 := by
        rw [← norm_pow, ← hw, norm_div, norm_neg, hαβ, div_self]
        rw [← hαβ]
        exact norm_ne_zero_iff.2 hα
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    have h3 : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
      simp
    have h4 := h w (by
      have h5 : α * w ^ 2 = -β := by
        rw [← hw, mul_div_cancel₀ _ hα]
      linear_combination (conj w) * h5 - α * w * h3)
    rw [h4, norm_zero] at h1
    exact zero_ne_one h1

/-- Injective endomorphisms are invertible. -/
theorem isUnit_of_forall_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (h : ∀ v, T v = 0 → v = 0) : IsUnit T := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h1 : Injective T := (injective_iff_map_eq_zero T).2 h
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨h1, LinearMap.surjective_of_injective (f := T.toLinearMap) h1⟩

/-- The coefficient of `w` in the second component of `D(0, w)`. -/
def linCoeff (D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) : ℂ :=
  ((D (0, 1)).2 - Complex.I * (D (0, Complex.I)).2) / 2

/-- The coefficient of `w̄` in the second component of `D(0, w)`. -/
def conjCoeff (D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) : ℂ :=
  ((D (0, 1)).2 + Complex.I * (D (0, Complex.I)).2) / 2

theorem snd_eq_linCoeff_add_conjCoeff (D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (w : ℂ) :
    (D (0, w)).2 = linCoeff D * w + conjCoeff D * conj w :=
  exists_eq_mul_add_mul_conj
    ((LinearMap.snd ℝ ℝ ℂ).comp (D.toLinearMap.comp (LinearMap.inr ℝ ℝ ℂ))) w

/-- **The path to the identity.** Let `R(p₀, w) = (d p₀, γ p₀ + a w + b w̄)` with `d > 0` and
`|b| < a`. Then `1 + t(R - 1)` is invertible for `0 ≤ t ≤ 1`. -/
theorem isUnit_one_add_smul_sub_one {R : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)} {d a : ℝ} {b : ℂ} (hd : 0 < d)
    (hba : ‖b‖ < a) (h1 : ∀ p, (R p).1 = d * p.1)
    (h2 : ∀ w : ℂ, (R (0, w)).2 = a * w + b * conj w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + t • (R - 1)) := by
  refine isUnit_of_forall_eq_zero ?_
  rintro ⟨p, w⟩ h
  have h3 : p + t * ((R (p, w)).1 - p) = 0 := congrArg Prod.fst h
  rw [h1] at h3
  have hp : p = 0 := by
    have h4 : (1 - t + t * d) * p = 0 := by linear_combination h3
    refine (mul_eq_zero.1 h4).resolve_left (ne_of_gt ?_)
    rcases ht.1.eq_or_lt with h5 | h5
    · rw [← h5]; norm_num
    · have := ht.2
      have := mul_pos h5 hd
      linarith
  subst hp
  have h4 : w + t • ((R (0, w)).2 - w) = 0 := congrArg Prod.snd h
  rw [h2, Complex.real_smul] at h4
  have ha : 0 < a := (norm_nonneg b).trans_lt hba
  have h5 : ((1 - t + t * a : ℝ) : ℂ) * w = -(t * b * conj w) := by
    push_cast
    linear_combination h4
  have h6 := congrArg norm h5
  have h7 : 0 ≤ 1 - t + t * a := by
    have := ht.2
    have := mul_nonneg ht.1 ha.le
    linarith
  rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    RCLike.norm_conj, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg h7] at h6
  have hw : w = 0 := by
    by_contra hw
    have h8 := mul_right_cancel₀ (norm_ne_zero_iff.2 hw) h6
    rcases ht.1.eq_or_lt with h9 | h9
    · rw [← h9] at h8
      norm_num at h8
    · have := mul_lt_mul_of_pos_left hba h9
      linarith [ht.2]
  rw [hw]
  rfl

/-! ### Comparison of two base tubes -/

section Compare

variable {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {κ : (ℝ × ℂ) × N → X}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
  {κ' : (ℝ × ℂ) × N' → X}

omit [IsManifold (𝓡 k) ∞ N] [T2Space X] in
/-- **The conjugate base tube** `(p₀, w, y) ↦ κ(p₀, w̄, y)`. -/
theorem IsBaseTube.comp_conj (h : IsBaseTube Z κ) :
    IsBaseTube Z fun q : (ℝ × ℂ) × N ↦ κ ((q.1.1, conj q.1.2), q.2) := by
  let c : (ℝ × ℂ) × N → (ℝ × ℂ) × N := fun q ↦ ((q.1.1, conj q.1.2), q.2)
  have hcc : ∀ q, c (c q) = q := fun q ↦ by
    change ((q.1.1, conj (conj q.1.2)), q.2) = q
    rw [Complex.conj_conj]
  have hc : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ c := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ (p.1, conj p.2) :=
      contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)
    exact (h1.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have himg : (fun q ↦ κ (c q)) '' {p | 0 ≤ p.1.1} = κ '' {p | 0 ≤ p.1.1} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨c q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨c q, hq, congrArg κ (hcc q)⟩
  obtain ⟨κi, hκi, hκκ⟩ := h.exists_inverse
  refine ⟨h.contMDiffOn.comp hc.contMDiffOn fun q hq ↦ hq, himg ▸ h.isOpen_image,
    ⟨c ∘ κi, himg ▸ hc.comp_contMDiffOn hκi, fun q hq ↦ ?_⟩, ?_, fun p y hp ↦
    h.mem_boundary_iff _ y hp⟩
  · change c (κi (κ (c q))) = q
    rw [hκκ (c q) hq, hcc]
  · rw [← h.range_zero]
    refine congrArg range (funext fun y ↦ ?_)
    change κ ((0, conj 0), y) = _
    rw [map_zero]
    rfl

variable [CompactSpace N]

omit [T2Space X] [IsManifold (𝓡 k) ∞ N] in
/-- Near `Σ` the base tube `κ` lies in the image of `κ'`. -/
theorem IsBaseTube.exists_mem_image (h : IsBaseTube Z κ) (h' : IsBaseTube Z κ') :
    ∃ r > 0, ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 → κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1} := by
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), ∀ y ∈ (univ : Set N), 0 ≤ p.1 →
      κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1} := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h2 := h.contMDiffOn.continuousOn (0, y) (le_refl (0 : ℝ))
    have h3 : κ (0, y) ∈ κ' '' {q | 0 ≤ q.1.1} := by
      have h4 := h.mem_zero y
      rw [← h'.range_zero] at h4
      obtain ⟨y', hy'⟩ := h4
      exact ⟨(0, y'), le_refl (0 : ℝ), hy'⟩
    exact eventually_nhdsWithin_iff.1 (h2.eventually (h'.isOpen_image.mem_nhds h3))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨r, hr, fun p y hp hp0 ↦ hr' p (mem_ball_zero_iff.2 hp) y (mem_univ y) hp0⟩

omit [CompactSpace N] [T2Space X] [IsManifold (𝓡 k) ∞ N] in
/-- **The differential of the change of tubes** is surjective in the direction of `ℝ × ℂ`. -/
theorem IsBaseTube.surjective_fderiv (h : IsBaseTube Z κ) (h' : IsBaseTube Z κ')
    {κi : X → (ℝ × ℂ) × N'} (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q)
    {Ψ : (ℝ × ℂ) × N → ℝ × ℂ} (hΨ : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) 𝓘(ℝ, ℝ × ℂ) ∞ Ψ) {r : ℝ}
    (hr : 0 < r) (hΨκ : ∀ p y, ‖p‖ < r → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1) (y : N) :
    Surjective (fderiv ℝ (fun p ↦ Ψ (p, y)) 0) := by
  obtain ⟨κj, hκj, hκκ⟩ := h.exists_inverse
  obtain ⟨y', hy'⟩ : κ (0, y) ∈ range fun y' ↦ κ' (0, y') := by
    rw [h'.range_zero]
    exact h.mem_zero y
  let S : Set (ℝ × ℂ) := {q | 0 ≤ q.1}
  have h0S : (0 : ℝ × ℂ) ∈ S := le_refl (0 : ℝ)
  have hSu : UniqueDiffWithinAt ℝ S 0 := by
    refine uniqueDiffWithinAt_convex ?_ ?_ (subset_closure h0S)
    · exact convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℂ).isLinear 0
    · refine ⟨(1, 0), interior_maximal (t := {q : ℝ × ℂ | 0 < q.1})
        (fun q hq ↦ (le_of_lt (Set.mem_ofPred.1 hq) : (0 : ℝ) ≤ q.1))
        (isOpen_lt continuous_const continuous_fst) ?_⟩
      exact zero_lt_one (α := ℝ)
  let V : Set X := κ '' {q | 0 ≤ q.1.1}
  have hyV : κ' (0, y') ∈ V := ⟨(0, y), le_refl (0 : ℝ), hy'.symm⟩
  have hκ's : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (k + 2 + 1)) ∞ (fun q : ℝ × ℂ ↦ κ' (q, y')) S 0 :=
    ContMDiffWithinAt.comp (0 : ℝ × ℂ) (h'.contMDiffOn (0, y') (le_refl (0 : ℝ)))
      (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const) fun q hq ↦ hq
  let A : ℝ × ℂ → (ℝ × ℂ) × N := fun q ↦ κj (κ' (q, y'))
  have hA0 : A 0 = (0, y) := by
    change κj (κ' (0, y')) = _
    rw [show κ' (0, y') = κ (0, y) from hy', hκκ _ (le_refl (0 : ℝ))]
  have hA : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ A S 0 :=
    ContMDiffAt.comp_contMDiffWithinAt (0 : ℝ × ℂ)
      (hκj.contMDiffAt (h.isOpen_image.mem_nhds hyV)) hκ's
  have hd := hA.mdifferentiableWithinAt (by simp)
  have hΨd := (hΨ (A 0)).mdifferentiableAt (by simp)
  have h1 := hΨd.hasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ × ℂ) hd.hasMFDerivWithinAt
  -- On the half-space `Ψ ∘ A` is the identity near `0`.
  have h2 : Ψ ∘ A =ᶠ[𝓝[S] 0] id := by
    have h3 : ∀ᶠ q in 𝓝[S] (0 : ℝ × ℂ), κ' (q, y') ∈ V :=
      hκ's.continuousWithinAt.eventually (h.isOpen_image.mem_nhds hyV)
    have h4 : ∀ᶠ q in 𝓝[S] (0 : ℝ × ℂ), ‖(A q).1‖ < r := by
      have h5 : ContinuousWithinAt (fun q ↦ ‖(A q).1‖) S 0 :=
        (continuous_fst.continuousAt.comp_continuousWithinAt hA.continuousWithinAt).norm
      refine h5.eventually_lt continuousWithinAt_const ?_
      beta_reduce
      rw [hA0, norm_zero]
      exact hr
    filter_upwards [h3, h4, self_mem_nhdsWithin] with q hq hq' hqS
    obtain ⟨⟨p, z⟩, hp, hpz⟩ := hq
    have hAq : A q = (p, z) := by
      change κj (κ' (q, y')) = _
      rw [← hpz, hκκ _ hp]
    rw [Function.comp_apply, hAq, hΨκ p z (by rwa [hAq] at hq') hp, hpz, hκi _ hqS]
    rfl
  have h3 := h1.congr_of_eventuallyEq h2.symm (h2.self_of_nhdsWithin h0S).symm
  have h4 := hSu.uniqueMDiffWithinAt.eq h3 (hasMFDerivWithinAt_id (I := 𝓘(ℝ, ℝ × ℂ)) S 0)
  -- The differential of `Ψ` at `(0, y)`.
  have hΨ0 : ∀ z, Ψ (0, z) = 0 := fun z ↦ by
    obtain ⟨z', hz'⟩ : κ (0, z) ∈ range fun y' ↦ κ' (0, y') := by
      rw [h'.range_zero]
      exact h.mem_zero z
    rw [hΨκ 0 z (by rwa [norm_zero]) (le_refl (0 : ℝ)), ← hz']
    exact congrArg Prod.fst (hκi (0, z') (le_refl (0 : ℝ)))
  have h5 : ∀ u : TangentSpace (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (A 0),
      mfderiv (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) 𝓘(ℝ, ℝ × ℂ) Ψ (A 0) u =
        fderiv ℝ (fun p ↦ Ψ (p, y)) 0 u.1 := by
    rw [hA0] at hΨd ⊢
    intro u
    refine (mfderiv_prod_eq_add_apply hΨd).trans ?_
    have h6 : (fun z : N ↦ Ψ (0, z)) = fun _ ↦ 0 := funext hΨ0
    have h7 : mfderiv (𝓡 k) 𝓘(ℝ, ℝ × ℂ) (fun z : N ↦ Ψ (0, z)) y = 0 := by
      rw [h6]
      exact mfderiv_const
    change _ + mfderiv (𝓡 k) 𝓘(ℝ, ℝ × ℂ) (fun z : N ↦ Ψ (0, z)) y u.2 = _
    rw [h7]
    exact (add_zero _).trans (DFunLike.congr_fun
      (mfderiv_eq_fderiv (f := fun p ↦ Ψ (p, y)) (x := 0)) u.1)
  intro v
  exact ⟨_, (h5 _).symm.trans (DFunLike.congr_fun h4 v)⟩

end Compare

/-! ### The diffeomorphism -/

section Rotation

variable {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {κ : (ℝ × ℂ) × N → X}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
  {κ' : (ℝ × ℂ) × N' → X}

/-- **Base tubes that agree up to a rotation.** There are a diffeomorphism `g` of `X` that fixes the
points of `Σ` and a smooth function `c : N → S¹` such that, near `Σ`,
`g(κ(p₀, w, y)) = κ'(p₀, c(y) w, y')` for some `y'`. -/
def AgreesUpToRotation (Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)) (κ : (ℝ × ℂ) × N → X)
    (κ' : (ℝ × ℂ) × N' → X) : Prop :=
  ∃ (g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X) (c : N → ℂ) (r : ℝ),
    (∀ x ∈ (Subtype.val '' Z : Set X), g x = x) ∧ ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ c ∧
      (∀ y, ‖c y‖ = 1) ∧ 0 < r ∧ ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 →
        ∃ y', g (κ (p, y)) = κ' ((p.1, c y * p.2), y')

variable [CompactSpace N]

omit [T2Space X] [IsManifold (𝓡 k) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) N'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [TopologicalSpace X] [CompactSpace N] in
/-- The values of the change of tubes on the half-space. -/
theorem exists_eq_change {κi : X → (ℝ × ℂ) × N'}
    (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q) {Ψ : (ℝ × ℂ) × N → ℝ × ℂ} {r : ℝ}
    (hΨκ : ∀ p y, ‖p‖ < r → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1)
    (hmem : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 → κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1})
    (p : ℝ × ℂ) (y : N) (hp : ‖p‖ < r) (hp0 : 0 ≤ p.1) :
    0 ≤ (Ψ (p, y)).1 ∧ ∃ y', κ (p, y) = κ' (Ψ (p, y), y') := by
  obtain ⟨⟨q, y'⟩, hq, hqy⟩ := hmem p y hp hp0
  have h1 : Ψ (p, y) = q := by rw [hΨκ p y hp hp0, ← hqy, hκi _ hq]
  exact ⟨h1 ▸ hq, y', by rw [h1, hqy]⟩

omit [T2Space X] [IsManifold (𝓡 k) ∞ N] [CompactSpace N] in
theorem IsBaseTube.fst_change_eq_zero (h : IsBaseTube Z κ) (h' : IsBaseTube Z κ')
    {κi : X → (ℝ × ℂ) × N'} (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q)
    {Ψ : (ℝ × ℂ) × N → ℝ × ℂ} {r : ℝ}
    (hΨκ : ∀ p y, ‖p‖ < r → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1)
    (hmem : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 → κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1})
    (w : ℂ) (y : N) (hw : ‖w‖ < r) : (Ψ ((0, w), y)).1 = 0 := by
  have hw' : ‖((0 : ℝ), w)‖ < r := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact hw
  obtain ⟨h1, y', h2⟩ := exists_eq_change hκi hΨκ hmem (0, w) y hw' le_rfl
  rw [← h'.mem_boundary_iff _ y' h1, ← h2, h.mem_boundary_iff _ y le_rfl]

/-- The case in which the change of tubes preserves the orientation of the fibres `ℂ`. -/
theorem IsBaseTube.agreesUpToRotation (h : IsBaseTube Z κ) (h' : IsBaseTube Z κ')
    {κi : X → (ℝ × ℂ) × N'} (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q)
    {Ψ : (ℝ × ℂ) × N → ℝ × ℂ} (hΨ : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) 𝓘(ℝ, ℝ × ℂ) ∞ Ψ) {r : ℝ}
    (hr : 0 < r) (hΨκ : ∀ p y, ‖p‖ < r → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1)
    (hmem : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 → κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1})
    (hlt : ∀ y, ‖conjCoeff (fderiv ℝ (fun p ↦ Ψ (p, y)) 0)‖ <
      ‖linCoeff (fderiv ℝ (fun p ↦ Ψ (p, y)) 0)‖) :
    AgreesUpToRotation Z κ κ' := by
  let D : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun y ↦ fderiv ℝ (fun p ↦ Ψ (p, y)) 0
  have hval : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 →
      0 ≤ (Ψ (p, y)).1 ∧ ∃ y', κ (p, y) = κ' (Ψ (p, y), y') := exists_eq_change hκi hΨκ hmem
  have hΨ1 : ∀ (w : ℂ) (y : N), ‖w‖ < r → (Ψ ((0, w), y)).1 = 0 :=
    h.fst_change_eq_zero h' hκi hΨκ hmem
  have hΨ0 : ∀ y, Ψ (0, y) = 0 := fun y ↦ by
    obtain ⟨z', hz'⟩ : κ (0, y) ∈ range fun y' ↦ κ' (0, y') := by
      rw [h'.range_zero]
      exact h.mem_zero y
    rw [hΨκ 0 y (by rwa [norm_zero]) (le_refl (0 : ℝ)), ← hz']
    exact congrArg Prod.fst (hκi (0, z') (le_refl (0 : ℝ)))
  have hslice : ∀ y, ContDiff ℝ ∞ fun p ↦ Ψ (p, y) := fun y ↦
    (hΨ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hd : ∀ y, HasFDerivAt (fun p ↦ Ψ (p, y)) (D y) 0 := fun y ↦
    ((hslice y).differentiable (by simp) 0).hasFDerivAt
  have hDs : ContMDiff (𝓡 k) 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ D := fun y ↦
    ContMDiffAt.comp y (contMDiffAt_fderiv_fst (hΨ (0, y)))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  -- The first component of the differential.
  have hdir : ∀ (y : N) (v : ℝ × ℂ), HasDerivAt (fun t : ℝ ↦ (Ψ (t • v, y)).1) (D y v).1 0 :=
    fun y v ↦ hasDerivAt_fst_smul (hd y) v
  have hD0 : ∀ y w, (D y (0, w)).1 = 0 := fun y ↦
    fst_fderiv_eq_zero (hd y) hr fun w hw ↦ hΨ1 w y hw
  have hDf : ∀ y p, (D y p).1 = (D y (1, 0)).1 * p.1 := by
    rintro y ⟨a, w⟩
    have h1 : ((a, w) : ℝ × ℂ) = a • ((1 : ℝ), (0 : ℂ)) + (0, w) := by simp
    rw [h1, map_add, map_smul, Prod.fst_add, hD0, add_zero, Prod.smul_fst, smul_eq_mul, mul_comm]
    simp
  have hsurj : ∀ y, Surjective (D y) := h.surjective_fderiv h' hκi hΨ hr hΨκ
  have hd0 : ∀ y, 0 < (D y (1, 0)).1 := by
    intro y
    refine lt_of_le_of_ne ?_ fun h1 ↦ ?_
    · have h2 := (hdir y (1, 0)).tendsto_slope_zero_right
      refine ge_of_tendsto h2 ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_norm_smul_lt hr (1, 0)),
        self_mem_nhdsWithin] with t ht ht0
      have ht0' : (0 : ℝ) < t := ht0
      have h3 : 0 ≤ (Ψ (t • ((1 : ℝ), (0 : ℂ)), y)).1 := (hval _ y ht (by simpa using ht0'.le)).1
      rw [zero_add, zero_smul, hΨ0, Prod.fst_zero, sub_zero]
      exact mul_nonneg (inv_nonneg.2 ht0'.le) h3
    · obtain ⟨v, hv⟩ := hsurj y (1, 0)
      have h2 := congrArg Prod.fst hv
      rw [hDf, ← h1, zero_mul] at h2
      exact zero_ne_one h2
  -- The rotation.
  let α : N → ℂ := fun y ↦ linCoeff (D y)
  have hα0 : ∀ y, α y ≠ 0 := fun y ↦ norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt y))
  have hαs : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ α := by
    have h1 : ContDiff ℝ ∞ linCoeff := by
      unfold linCoeff
      fun_prop
    exact h1.contMDiff.comp hDs
  let c : N → ℂ := fun y ↦ (‖α y‖⁻¹ : ℝ) • α y
  have hc : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ c := by
    intro y
    have h1 : ContDiffAt ℝ ∞ (fun a : ℂ ↦ (‖a‖⁻¹ : ℝ) • a) (α y) :=
      ((contDiffAt_norm ℝ (hα0 y)).inv (norm_ne_zero_iff.2 (hα0 y))).smul contDiffAt_id
    exact ContMDiffAt.comp y h1.contMDiffAt (hαs y)
  have hc1 : ∀ y, ‖c y‖ = 1 := fun y ↦ by
    change ‖(‖α y‖⁻¹ : ℝ) • α y‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hα0 y))]
  have hcc : ∀ y, c y * conj (c y) = 1 := fun y ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    simp
  have hcα : ∀ y, conj (c y) * α y = ‖α y‖ := fun y ↦ by
    change conj ((‖α y‖⁻¹ : ℝ) • α y) * α y = _
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    have := norm_ne_zero_iff.2 (hα0 y)
    field_simp
  let Λ : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun y ↦
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ContinuousLinearMap.mul ℝ ℂ (conj (c y))).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hΛ : ∀ y p, Λ y p = (p.1, conj (c y) * p.2) := fun y p ↦ rfl
  let E : (ℝ × ℂ) × N → ℝ × ℂ := fun q ↦ ((Ψ q).1, conj (c q.2) * (Ψ q).2)
  have hE : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) 𝓘(ℝ, ℝ × ℂ) ∞ E := by
    have h1 : ContDiff ℝ ∞ fun a : ℂ × (ℝ × ℂ) ↦ (a.2.1, conj a.1 * a.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk ((Complex.conjCLE.contDiff.comp contDiff_fst).mul
        (contDiff_snd.comp contDiff_snd))
    exact h1.contMDiff.comp ((hc.comp contMDiff_snd).prodMk_space hΨ)
  have hEd : ∀ y, fderiv ℝ (fun p ↦ E (p, y)) 0 = (Λ y).comp (D y) := fun y ↦
    ((Λ y).hasFDerivAt.comp (0 : ℝ × ℂ) (hd y)).fderiv
  have hgerm : IsFibreGerm (𝓡 k) E := by
    refine isFibreGerm_of_fderiv hr hE.contMDiffOn (fun y ↦ ?_) (fun w y hw ↦ hΨ1 w y hw)
      fun y t ht ↦ ?_
    · change ((Ψ (0, y)).1, conj (c y) * (Ψ (0, y)).2) = 0
      rw [hΨ0, Prod.snd_zero, mul_zero]
      rfl
    · rw [hEd]
      refine isUnit_one_add_smul_sub_one (R := (Λ y).comp (D y)) (d := (D y (1, 0)).1) (a := ‖α y‖)
        (b := conj (c y) * conjCoeff (D y)) (hd0 y) ?_ (fun p ↦ hDf y p) (fun w ↦ ?_) ht
      · rw [norm_mul, RCLike.norm_conj, hc1, one_mul]
        exact hlt y
      · change conj (c y) * (D y (0, w)).2 = _
        rw [snd_eq_linCoeff_add_conjCoeff, ← hcα]
        ring
  obtain ⟨F, F', hF, δ, hδ, hFE⟩ := hgerm 1 one_pos
  obtain ⟨g, hg, hgZ⟩ := h.exists_diffeomorph hF.symm
  obtain ⟨ρ, hρ, hρ'⟩ := exists_forall_norm_lt
    (fun y ↦ hF.symm.contMDiff.continuous.continuousAt) hF.symm.map_zero (lt_min hδ hr)
  refine ⟨g, c, ρ, hgZ, hc, hc1, hρ, fun p y hp hp0 ↦ ?_⟩
  have h1 := hρ' p y hp
  have h2 : 0 ≤ (F' (p, y)).1 := (hF.symm.nonneg_iff p y).2 hp0
  have h3 : E (F' (p, y), y) = p := by
    rw [← hFE _ y (h1.trans_le (min_le_left _ _)), hF.right_inv]
  obtain ⟨-, y', h4⟩ := hval _ y (h1.trans_le (min_le_right _ _)) h2
  refine ⟨y', ?_⟩
  have h5 : conj (c y) * (Ψ (F' (p, y), y)).2 = p.2 := congrArg Prod.snd h3
  have h6 : Ψ (F' (p, y), y) = (p.1, c y * p.2) := by
    have h7 : (E (F' (p, y), y)).1 = p.1 := by rw [h3]
    refine Prod.ext h7 ?_
    change _ = c y * p.2
    rw [← h5, ← mul_assoc, hcc, one_mul]
  rw [hg p y hp0, h4, h6]

variable [ConnectedSpace N] [T2Space N]

/-- **Uniqueness of base tubes.** Two tubular neighbourhoods of the compact connected submanifold
`Σ` agree up to a rotation, or `κ` agrees up to a rotation with the conjugate of `κ'`. -/
theorem IsBaseTube.exists_rotation (h : IsBaseTube Z κ) (h' : IsBaseTube Z κ') :
    AgreesUpToRotation Z κ κ' ∨
      AgreesUpToRotation Z κ fun q : (ℝ × ℂ) × N' ↦ κ' ((q.1.1, conj q.1.2), q.2) := by
  obtain ⟨κi, hκi, hκκ⟩ := h'.exists_inverse
  obtain ⟨r, hr, hmem⟩ := h.exists_mem_image h'
  obtain ⟨Ψ, hΨ, hΨκ⟩ := exists_contMDiff_extension_halfSpace (J := 𝓡 k)
    (f := fun q : (ℝ × ℂ) × N ↦ (κi (κ q)).1) (half_lt_self hr) (by
      refine contMDiff_fst.comp_contMDiffOn (hκi.comp (h.contMDiffOn.mono fun q hq ↦ hq.2) ?_)
      exact fun q hq ↦ hmem q.1 q.2 hq.1 hq.2)
  have hr2 := half_pos hr
  have hΨκ' : ∀ p y, ‖p‖ < r / 2 → 0 ≤ p.1 → Ψ (p, y) = (κi (κ (p, y))).1 := fun p y hp ↦
    hΨκ p y hp.le
  have hmem' : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r / 2 → 0 ≤ p.1 →
      κ (p, y) ∈ κ' '' {q | 0 ≤ q.1.1} := fun p y hp ↦ hmem p y (hp.trans (half_lt_self hr))
  let D : N → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun y ↦ fderiv ℝ (fun p ↦ Ψ (p, y)) 0
  have hDs : ContMDiff (𝓡 k) 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ∞ D := fun y ↦
    ContMDiffAt.comp y (contMDiffAt_fderiv_fst (hΨ (0, y)))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hslice : ∀ y, ContDiff ℝ ∞ fun p ↦ Ψ (p, y) := fun y ↦
    (hΨ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hd : ∀ y, HasFDerivAt (fun p ↦ Ψ (p, y)) (D y) 0 := fun y ↦
    ((hslice y).differentiable (by simp) 0).hasFDerivAt
  have hne : ∀ y, ‖linCoeff (D y)‖ ≠ ‖conjCoeff (D y)‖ := fun y ↦ by
    have hinj : Injective (D y) := LinearMap.injective_iff_surjective.2
      (h.surjective_fderiv h' hκκ hΨ hr2 hΨκ' y)
    refine norm_ne_norm_of_injective fun w hw ↦ ?_
    rw [← snd_eq_linCoeff_add_conjCoeff] at hw
    have h1 : D y (0, w) = D y 0 := by
      rw [map_zero]
      exact Prod.ext (fst_fderiv_eq_zero (hd y) hr2
        (fun w hw ↦ h.fst_change_eq_zero h' hκκ hΨκ' hmem' w y hw) w) hw
    exact congrArg Prod.snd (hinj h1)
  have hα : Continuous fun y ↦ ‖linCoeff (D y)‖ := by
    have := hDs.continuous
    unfold linCoeff
    fun_prop
  have hβ : Continuous fun y ↦ ‖conjCoeff (D y)‖ := by
    have := hDs.continuous
    unfold conjCoeff
    fun_prop
  have hclopen : IsClopen {y | ‖conjCoeff (D y)‖ < ‖linCoeff (D y)‖} := by
    refine ⟨?_, isOpen_lt hβ hα⟩
    have h1 : {y | ‖conjCoeff (D y)‖ < ‖linCoeff (D y)‖} =
        {y | ‖conjCoeff (D y)‖ ≤ ‖linCoeff (D y)‖} :=
      Set.ext fun y ↦ (lt_iff_le_and_ne.trans (and_iff_left (hne y).symm) :)
    rw [h1]
    exact isClosed_le hβ hα
  rcases isClopen_iff.1 hclopen with h0 | h0
  · refine Or.inr ?_
    let C : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    have hC : ∀ p, C p = (p.1, conj p.2) := fun _ ↦ rfl
    have hCC : ∀ p, C (C p) = p := fun p ↦ by
      rw [hC, hC, Complex.conj_conj]
    have hdC : ∀ y, fderiv ℝ (fun p ↦ C (Ψ (p, y))) 0 = C.comp (D y) := fun y ↦
      (C.hasFDerivAt.comp (0 : ℝ × ℂ) (hd y)).fderiv
    refine h.agreesUpToRotation h'.comp_conj (κi := fun x ↦ (C (κi x).1, (κi x).2))
      (Ψ := fun q ↦ C (Ψ q)) (fun q hq ↦ ?_) (C.contDiff.contMDiff.comp hΨ) hr2
      (fun p y hp hp0 ↦ congrArg C (hΨκ' p y hp hp0)) (fun p y hp hp0 ↦ ?_) fun y ↦ ?_
    · change (C (κi (κ' (C q.1, q.2))).1, (κi (κ' (C q.1, q.2))).2) = q
      rw [hκκ (C q.1, q.2) hq, hCC]
    · obtain ⟨q, hq, hqy⟩ := hmem' p y hp hp0
      refine ⟨(C q.1, q.2), hq, ?_⟩
      change κ' (C (C q.1), q.2) = _
      rw [hCC, ← hqy]
    · rw [hdC]
      have h1 : ‖linCoeff (D y)‖ < ‖conjCoeff (D y)‖ := by
        refine lt_of_le_of_ne (not_lt.1 fun h1 ↦ ?_) (hne y)
        exact notMem_empty y (h0 ▸ h1)
      have h2 : linCoeff (C.comp (D y)) = conj (conjCoeff (D y)) := by
        change (conj (D y (0, 1)).2 - Complex.I * conj (D y (0, Complex.I)).2) / 2 = conj (_ / 2)
        rw [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
        ring
      have h3 : conjCoeff (C.comp (D y)) = conj (linCoeff (D y)) := by
        change (conj (D y (0, 1)).2 + Complex.I * conj (D y (0, Complex.I)).2) / 2 = conj (_ / 2)
        rw [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
        ring
      rw [h2, h3, RCLike.norm_conj, RCLike.norm_conj]
      exact h1
  · exact Or.inl (h.agreesUpToRotation h' hκκ hΨ hr2 hΨκ' hmem' fun y ↦
      eq_univ_iff_forall.1 h0 y)

end Rotation

end TopComb
