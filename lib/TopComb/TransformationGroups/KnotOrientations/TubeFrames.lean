module

public import TopComb.TransformationGroups.KnotOrientations.Frames
public import TopComb.TransformationGroups.SmoothKnots.NearFixedPoints
public import TopComb.TransformationGroups.SmoothKnots.PairInvariance

/-!
# Frames at the fixed points of an `O(n)`-knot manifold

Let `φ : M → X` be the orbit map of an `O(n)`-knot manifold and `(τ, κ)` a tube, `τ : ℂⁿ × N → M`,
`κ : (ℝ₊ × ℂ) × N → X`, `φ(τ(z, y)) = κ(θ(z), y)`. A frame `c` of the tangent space of `N` at `y`
gives the frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M`, the frame `c` of `M^G` and the frame
`(∂/∂p₀, 1, i, c)` of `X` at the points of index `(0, y)`.

* `TopComb.IsKnotTube.exists_sign`: how these frames change with the tube. The frames of `M` and of
  `M^G` change by the same sign if `n` is even, those of `M` and of `X` if `n` is odd (G. E. Bredon,
  *Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 337).
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module TauCeti

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

section Chain

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {J : ModelWithCorners ℝ F H''} {A A' B : Type*}
  [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace A'] [ChartedSpace H' A']
  [TopologicalSpace B] [ChartedSpace H'' B]

/-- **The chain rule** for `g = f ∘ ψ` near `a`, on sets, with `ψ a = a'`. -/
theorem mfderivWithin_apply_of_eventually {ψ : A → A'} {f : A' → B} {g : A → B} {s : Set A}
    {t : Set A'} {a : A} {a' : A'} (hψ : MDifferentiableWithinAt I I' ψ s a)
    (hf : MDifferentiableWithinAt I' J f t a') (h0 : ψ a = a') (has : a ∈ s)
    (hs : ∀ᶠ x in 𝓝[s] a, ψ x ∈ t ∧ g x = f (ψ x)) (hu : UniqueMDiffWithinAt I s a) (v : E) :
    (mfderivWithin I J g s a v : F) =
      mfderivWithin I' J f t a' (mfderivWithin I I' ψ s a v : E') := by
  subst h0
  have h1 : HasMFDerivWithinAt I I' ψ (s ∩ {x | ψ x ∈ t}) a (mfderivWithin I I' ψ s a) :=
    hψ.hasMFDerivWithinAt.mono inter_subset_left
  have h2 := hf.hasMFDerivWithinAt.comp a h1 (fun x hx ↦ hx.2)
  have h3 : HasMFDerivWithinAt I J (f ∘ ψ) s a
      ((mfderivWithin I' J f t (ψ a)).comp (mfderivWithin I I' ψ s a)) :=
    (hasMFDerivWithinAt_inter' (hs.mono fun x hx ↦ hx.1)).1 h2
  have h4 := (h3.congr_of_eventuallyEq (hs.mono fun x hx ↦ hx.2)
    (hs.self_of_nhdsWithin has).2).mfderivWithin hu
  exact congrArg (fun L : E →L[ℝ] F ↦ L v) h4

theorem mfderiv_apply_of_eventually {ψ : A → A'} {f : A' → B} {g : A → B} {a : A} {a' : A'}
    (hψ : MDifferentiableAt I I' ψ a) (hf : MDifferentiableAt I' J f a') (h0 : ψ a = a')
    (hs : ∀ᶠ x in 𝓝 a, g x = f (ψ x)) (v : E) :
    (mfderiv I J g a v : F) = mfderiv I' J f a' (mfderiv I I' ψ a v : E') := by
  have := mfderivWithin_apply_of_eventually (t := univ) hψ.mdifferentiableWithinAt
    hf.mdifferentiableWithinAt h0 (mem_univ a)
    (by simpa only [nhdsWithin_univ, mem_univ, true_and] using hs) (uniqueMDiffWithinAt_univ I) v
  simpa only [mfderivWithin_univ] using this

/-- **Derivatives along curves** `s ↦ (β(s), y)` in a product with a vector space. -/
theorem hasDerivWithinAt_fst_curve {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {G : V × A → V' × A'} {S : Set (V × A)} {y : A}
    {β : ℝ → V} {β' : V} {T : Set ℝ} {a : V}
    (hG : MDifferentiableWithinAt (𝓘(ℝ, V).prod I) (𝓘(ℝ, V').prod I') G S (a, y))
    (hβ : HasDerivWithinAt β β' T 0) (h0 : β 0 = a) (hS : ∀ s ∈ T, (β s, y) ∈ S) :
    HasDerivWithinAt (fun s ↦ (G (β s, y)).1)
      (mfderivWithin (𝓘(ℝ, V).prod I) (𝓘(ℝ, V').prod I') G S (a, y) ((β', 0) : V × E) : V' × E').1
      T 0 := by
  subst h0
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) β T 0 (ContinuousLinearMap.toSpanSingleton ℝ β') :=
    hβ.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := h1.prodMk (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) y T (0 : ℝ))
  have h3 := (hasMFDerivWithinAt_fst (I := 𝓘(ℝ, V')) (I' := I') (univ : Set (V' × A'))
    (G (β 0, y))).comp (0 : ℝ) (hG.hasMFDerivWithinAt.comp (0 : ℝ) h2 hS) (fun _ _ ↦ mem_univ _)
  let L : V × E →L[ℝ] V' × E' := mfderivWithin (𝓘(ℝ, V).prod I) (𝓘(ℝ, V').prod I') G S (β 0, y)
  let L' : ℝ →L[ℝ] V' := (ContinuousLinearMap.fst ℝ V' E').comp
    (L.comp ((ContinuousLinearMap.toSpanSingleton ℝ β').prod (0 : ℝ →L[ℝ] E)))
  have h4 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V') (fun s ↦ (G (β s, y)).1) T 0 L' := h3
  have h5 : HasFDerivWithinAt (fun s ↦ (G (β s, y)).1) L' T 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h4
  have h6 : L' 1 = (L (β', 0)).1 := by
    change (L ((1 : ℝ) • β', 0)).1 = _
    rw [one_smul]
  exact h6 ▸ h5.hasDerivWithinAt

end Chain

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']

/-- **The frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M`** at the point `τ(0, y)`. -/
def tubeFrame (τ : FramePair n × N → M) (y : N) (c : Fin k → TangentSpace (𝓡 k) y) :
    Fin (2 * n + k) → TangentSpace (𝓡 (2 * n + k)) (τ (0, y)) := fun i ↦
  mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) τ (0, y)
    (joinFrame (F := EuclideanSpace ℝ (Fin k)) (complexFrame n) c i)

/-- **The frame `c` of the fixed point set** at the point `τ(0, y)`. -/
def zeroFrame (τ : FramePair n × N → M) (y : N) (c : Fin k → TangentSpace (𝓡 k) y) :
    Fin k → TangentSpace (𝓡 (2 * n + k)) (τ (0, y)) := fun i ↦
  mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) τ (0, y)
    ((0 : FramePair n), (c i : EuclideanSpace ℝ (Fin k)))

/-- **The frame `(∂/∂p₀, 1, i, c)` of `X`** at the point `κ(0, y)`. The first vector points into the
interior of `X`. -/
def baseFrame (κ : (ℝ × ℂ) × N → X) (y : N) (c : Fin k → TangentSpace (𝓡 k) y) :
    Fin (3 + k) → TangentSpace (𝓡∂ (k + 2 + 1)) (κ (0, y)) := fun i ↦
  mfderivWithin (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) κ {p | 0 ≤ p.1.1} (0, y)
    (joinFrame (F := EuclideanSpace ℝ (Fin k)) baseVec c i)

theorem uniqueMDiffOn_base : UniqueMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k))
    {p : (ℝ × ℂ) × N | 0 ≤ p.1.1} := by
  have h0 : {p : (ℝ × ℂ) × N | 0 ≤ p.1.1} = (Ici (0 : ℝ) ×ˢ (univ : Set ℂ)) ×ˢ (univ : Set N) := by
    ext p
    simp
  rw [h0]
  exact ((uniqueDiffOn_Ici (0 : ℝ)).prod uniqueDiffOn_univ).uniqueMDiffOn.prod uniqueMDiffOn_univ

theorem uniqueMDiffWithinAt_base (y : N) : UniqueMDiffWithinAt (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k))
    {p : (ℝ × ℂ) × N | 0 ≤ p.1.1} (0, y) :=
  uniqueMDiffOn_base _ (le_refl (0 : ℝ))

section Quadratic

/-- The homogeneity of `θ(z) = (|z|⁴ - |w|², w)`. -/
theorem gramTheta_real_smul (t : ℝ) (z : FramePair n) :
    gramTheta (t • z) = (t ^ 4 * (gramTheta z).1, t ^ 2 • (gramTheta z).2) := by
  have h : pairGram (t • z) = t ^ 2 • pairGram z := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp only [pairGram, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_smul_left, real_inner_smul_right, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul] <;> ring
  refine Prod.ext ?_ ((congrArg Prod.snd h : (pairGram (t • z)).2 = _))
  rw [gramTheta_fst, h, gramTheta_fst]
  simp only [Prod.smul_fst, Prod.smul_snd, Complex.normSq_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_eq_abs, smul_eq_mul, abs_pow, sq_abs]
  ring

theorem fderiv_gramTheta_zero : fderiv ℝ (gramTheta : FramePair n → ℝ × ℂ) 0 = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [fderiv_gramTheta]
  simp [pairGramPolar, pairGram]
  rfl

/-- The second component of `θ` after `z ↦ ā z + b z̄`. -/
theorem gramTheta_snd_frameRight (a b : ℂ) (z : FramePair n) : (gramTheta (frameRight a b z)).2 =
    2 * (pairGram z).1 * conj a * b + (gramTheta z).2 * conj a ^ 2 +
      conj (gramTheta z).2 * b ^ 2 := by
  rw [gramTheta_snd, pairGram_frameRight, gramTheta_snd]

/-- **The second order term.** Let `c` be a curve in `ℂⁿ` with `c(0) = 0` and derivative `u` at `0`,
and let `f` have the right derivative `f'` at `0`, with `θ(c(t)) = f(t²)`. Then `f' = (0, w(u))`. -/
theorem eq_of_gramTheta_curve {c : ℝ → FramePair n} {u : FramePair n} (hc : HasDerivAt c u 0)
    (hc0 : c 0 = 0) {f : ℝ → ℝ × ℂ} {f' : ℝ × ℂ} (hf : HasDerivWithinAt f f' (Ici 0) 0)
    (hcf : ∀ᶠ t in 𝓝 (0 : ℝ), gramTheta (c t) = f (t ^ 2)) : f' = (0, (gramTheta u).2) := by
  have hf0 : f 0 = 0 := by
    have := hcf.self_of_nhds
    rw [hc0, gramTheta_eq_zero_iff.2 rfl] at this
    simpa using this.symm
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • c t) (𝓝[>] 0) (𝓝 u) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hc).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht ↦ (mem_Ioi.1 ht).ne'))
    simpa [hc0] using this
  have h2 : Tendsto (fun s : ℝ ↦ s⁻¹ • f s) (𝓝[>] 0) (𝓝 f') := by
    have := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hf.mono Ioi_subset_Ici_self)
    refine this.congr fun s ↦ ?_
    rw [slope_def_module, hf0, sub_zero, sub_zero]
  have h3 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using pow_pos (mem_Ioi.1 ht) 2
  have h4 := (contDiff_gramTheta (n := n)).continuous.tendsto u |>.comp h1
  have h5 : Tendsto (fun t : ℝ ↦ (t ^ 2 * (gramTheta (t⁻¹ • c t)).1, (gramTheta (t⁻¹ • c t)).2))
      (𝓝[>] 0) (𝓝 (0 * (gramTheta u).1, (gramTheta u).2)) :=
    ((h3.mono_right nhdsWithin_le_nhds).mul (continuous_fst.tendsto _ |>.comp h4)).prodMk_nhds
      (continuous_snd.tendsto _ |>.comp h4)
  rw [zero_mul] at h5
  refine tendsto_nhds_unique (h2.comp h3) (h5.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcf] with t ht h
  have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
  have h6 : c t = t • (t⁻¹ • c t) := by rw [smul_inv_smul₀ ht']
  change _ = (t ^ 2)⁻¹ • f (t ^ 2)
  rw [← h, h6, gramTheta_real_smul, ← h6]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
  · simp only [Prod.smul_snd]
    rw [inv_pow]

end Quadratic

section Change

variable [MulAction (orthogonalGroup (Fin n) ℝ) M]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {φ : M → X} {τ : FramePair n × N → M}
  {κ : (ℝ × ℂ) × N → X} {τ' : FramePair n × N' → M} {κ' : (ℝ × ℂ) × N' → X}

local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ, FramePair n) (𝓡 k)

local notation "𝓑" => ModelWithCorners.prod 𝓘(ℝ, ℝ × ℂ) (𝓡 k)

/-- **The change of tubes.** Let `(τ, κ)`, `(τ', κ')` be tubes and `τ(0, y) = τ'(0, y')`. There are
a map `ψ` with `τ = τ' ∘ ψ` near `(0, y)`, and a map `H` with `κ = κ' ∘ H` on the half space near
`(0, y)`, `H(θ(z), u) = (θ(z'), u')` for `(z', u') = ψ(z, u)`; the first maps are equivariant. -/
theorem IsKnotTube.exists_change (h : IsKnotTube Z φ τ κ) (h' : IsKnotTube Z φ τ' κ') {y : N}
    {y' : N'} (hy : τ (0, y) = τ' (0, y')) :
    ∃ (ψ : FramePair n × N → FramePair n × N') (H : (ℝ × ℂ) × N → (ℝ × ℂ) × N'),
      ψ (0, y) = (0, y') ∧ MDifferentiableAt 𝓣 𝓣 ψ (0, y) ∧
      (∀ᶠ q in 𝓝 (0, y), τ q = τ' (ψ q)) ∧
      (∀ g : orthogonalGroup (Fin n) ℝ, ∀ᶠ q in 𝓝 (0, y), ψ (g • q.1, q.2) =
        (g • (ψ q).1, (ψ q).2)) ∧
      H (0, y) = (0, y') ∧ MDifferentiableWithinAt 𝓑 𝓑 H {p | 0 ≤ p.1.1} (0, y) ∧
      (∀ᶠ p in 𝓝[{p | 0 ≤ p.1.1}] (0, y), 0 ≤ (H p).1.1 ∧ κ p = κ' (H p)) ∧
      ∀ᶠ q in 𝓝 (0, y), H (gramTheta q.1, q.2) = (gramTheta (ψ q).1, (ψ q).2) := by
  have : Nonempty (FramePair n × N') := ⟨(0, y')⟩
  obtain ⟨τi, hττ, hτi⟩ := h'.isLocalDiffeomorph.exists_leftInverse h'.injective
  obtain ⟨κi, hκi, hκκ⟩ := h'.exists_base_inverse
  have hcont : Continuous τ := h.isLocalDiffeomorph.contMDiff.continuous
  have hopen := h'.isLocalDiffeomorph.isOpen_range
  have hmem : ∀ᶠ q in 𝓝 ((0 : FramePair n), y), τ q ∈ range τ' :=
    hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨_, hy.symm⟩)
  have hτψ : ∀ᶠ q in 𝓝 ((0 : FramePair n), y), τ q = τ' (τi (τ q)) := by
    filter_upwards [hmem] with q hq
    obtain ⟨p, hp⟩ := hq
    rw [← hp, hττ]
  have h0 : gramTheta (0 : FramePair n) = 0 := gramTheta_eq_zero_iff.2 rfl
  have hκy : κ (0, y) = κ' (0, y') := by
    rw [← h0, ← h.proj_eq, hy, h'.proj_eq]
  have hmemκ : ∀ᶠ p in 𝓝[{p | 0 ≤ p.1.1}] (((0 : ℝ × ℂ), y)), κ p ∈ κ' '' {p | 0 ≤ p.1.1} :=
    (h.contMDiffOn_base.continuousOn (0, y) (le_refl (0 : ℝ))).preimage_mem_nhdsWithin
      (h'.isOpen_base.mem_nhds ⟨(0, y'), le_refl (0 : ℝ), hκy.symm⟩)
  refine ⟨τi ∘ τ, κi ∘ κ, ?_, ?_, hτψ, fun g ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hy, hττ]
  · refine MDifferentiableAt.comp _ ?_ ((h.isLocalDiffeomorph (0, y)).mdifferentiableAt (by simp))
    exact (hτi.contMDiffAt (hopen.mem_nhds ⟨_, hy.symm⟩)).mdifferentiableAt (by simp)
  · filter_upwards [hτψ] with q hq
    change τi (τ (g • q.1, q.2)) = _
    rw [h.map_smul, hq, ← h'.map_smul, hττ]
    rfl
  · rw [Function.comp_apply, hκy, hκκ _ (le_refl (0 : ℝ))]
  · have h1 : ContMDiffAt (𝓡∂ (k + 2 + 1)) 𝓑 ∞ κi (κ (0, y)) :=
      hκi.contMDiffAt (h'.isOpen_base.mem_nhds ⟨(0, y'), le_refl (0 : ℝ), hκy.symm⟩)
    exact (h1.comp_contMDiffWithinAt (0, y)
      (h.contMDiffOn_base (0, y) (le_refl (0 : ℝ)))).mdifferentiableWithinAt (by simp)
  · filter_upwards [hmemκ] with p hp
    obtain ⟨q, hq, hqp⟩ := hp
    rw [Function.comp_apply, ← hqp, hκκ q hq]
    exact ⟨hq, rfl⟩
  · filter_upwards [hτψ] with q hq
    change κi (κ (gramTheta q.1, q.2)) = _
    rw [← h.proj_eq, hq, h'.proj_eq, hκκ _ (gramTheta_nonneg _)]
    rfl

theorem mdifferentiableAt_gramTheta_prod (y : N) :
    MDifferentiableAt 𝓣 𝓑 (fun q : FramePair n × N ↦ (gramTheta q.1, q.2)) (0, y) :=
  (contDiff_gramTheta.differentiable (by simp) 0).mdifferentiableAt.prodMap
    (mdifferentiableAt_id (I := 𝓡 k) (x := y))

theorem mdifferentiableAt_smul_prod (g : orthogonalGroup (Fin n) ℝ) (p : FramePair n × N) :
    MDifferentiableAt 𝓣 𝓣 (fun q : FramePair n × N ↦ (g • q.1, q.2)) p :=
  ((contDiff_const_smul_framePair g).differentiable (by simp) p.1).mdifferentiableAt.prodMap
    (mdifferentiableAt_id (I := 𝓡 k) (x := p.2))

/-- The derivative of `(z, u) ↦ (θ(z), u)` at `(0, u)` is `(z, v) ↦ (0, v)`. -/
theorem mfderiv_gramTheta_prod (y : N) (v : FramePair n × EuclideanSpace ℝ (Fin k)) :
    (mfderiv 𝓣 𝓑 (fun q : FramePair n × N ↦ (gramTheta q.1, q.2)) (0, y) v :
      (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) = (0, v.2) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, FramePair n) 𝓘(ℝ, ℝ × ℂ) (gramTheta : FramePair n → ℝ × ℂ) 0 :=
    (contDiff_gramTheta.differentiable (by simp) 0).mdifferentiableAt
  have h2 := mfderiv_prodMap (I := 𝓘(ℝ, FramePair n)) (I' := 𝓡 k) (J := 𝓘(ℝ, ℝ × ℂ)) (J' := 𝓡 k)
    (p := ((0 : FramePair n), y)) h1 (mdifferentiableAt_id (I := 𝓡 k) (x := y))
  refine (congrArg (fun L : (FramePair n × EuclideanSpace ℝ (Fin k)) →L[ℝ]
    ((ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ↦ L v) h2).trans ?_
  rw [mfderiv_id, mfderiv_eq_fderiv, fderiv_gramTheta_zero]
  rfl

/-- The derivative of `(z, u) ↦ (g z, u)` at `(0, u)` is `(z, v) ↦ (g z, v)`. -/
theorem mfderiv_smul_prod (g : orthogonalGroup (Fin n) ℝ) (y : N)
    (v : FramePair n × EuclideanSpace ℝ (Fin k)) :
    (mfderiv 𝓣 𝓣 (fun q : FramePair n × N ↦ (g • q.1, q.2)) (0, y) v :
      FramePair n × EuclideanSpace ℝ (Fin k)) = (g • v.1, v.2) := by
  let L : FramePair n →L[ℝ] FramePair n :=
    LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ (FramePair n) g)
  have h2 := mfderiv_prodMap (I := 𝓘(ℝ, FramePair n)) (I' := 𝓡 k) (J := 𝓘(ℝ, FramePair n))
    (J' := 𝓡 k) (p := ((0 : FramePair n), y)) L.mdifferentiableAt
    (mdifferentiableAt_id (I := 𝓡 k) (x := y))
  refine (congrArg (fun L : (FramePair n × EuclideanSpace ℝ (Fin k)) →L[ℝ]
    (FramePair n × EuclideanSpace ℝ (Fin k)) ↦ L v) h2).trans ?_
  rw [mfderiv_id, L.mfderiv_eq]
  rfl

/-- **The derivatives of the change of tubes**: `D = C × B` on `ℂⁿ × ℝᵏ`, where `C` is
`z ↦ ā z + b z̄` with `a b = 0`, and `R(0, v) = (0, B v)`, `R(w, 0) = ā² w + b² w̄` for `w ∈ ℂ`. -/
theorem IsKnotTube.exists_derivatives (h : IsKnotTube Z φ τ κ) (h' : IsKnotTube Z φ τ' κ')
    (hn : 2 ≤ n) {y : N} {y' : N'} (hy : τ (0, y) = τ' (0, y')) :
    ∃ (a b : ℂ) (B : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
      (R : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →L[ℝ] (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)),
      a * b = 0 ∧
      (∀ v : FramePair n × EuclideanSpace ℝ (Fin k),
        (mfderiv 𝓣 (𝓡 (2 * n + k)) τ (0, y) v : EuclideanSpace ℝ (Fin (2 * n + k))) =
          mfderiv 𝓣 (𝓡 (2 * n + k)) τ' (0, y') ((frameRightLinear a b).prodMap B v)) ∧
      (∀ v : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k),
        (mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ {p | 0 ≤ p.1.1} (0, y) v :
          EuclideanSpace ℝ (Fin (k + 2 + 1))) =
            mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ' {p | 0 ≤ p.1.1} (0, y') (R v)) ∧
      (∀ w : ℂ, (R ((0, w), 0)).1 = (0, conj a ^ 2 * w + b ^ 2 * conj w)) ∧
      (∀ v, R (0, v) = (0, B v)) ∧ 0 ≤ (R ((1, 0), 0)).1.1 := by
  obtain ⟨ψ, H, hψ0, hψ, hτψ, hψg, hH0, hH, hκH, hHψ⟩ := h.exists_change h' hy
  let D : FramePair n × EuclideanSpace ℝ (Fin k) →L[ℝ] FramePair n × EuclideanSpace ℝ (Fin k) :=
    mfderiv 𝓣 𝓣 ψ (0, y)
  let R : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →L[ℝ] (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) :=
    mfderivWithin 𝓑 𝓑 H {p | 0 ≤ p.1.1} (0, y)
  have hθ0 : gramTheta (0 : FramePair n) = 0 := gramTheta_eq_zero_iff.2 rfl
  -- The derivative of `ψ` is equivariant.
  have hDg : ∀ (g : orthogonalGroup (Fin n) ℝ) v, D (g • v.1, v.2) = (g • (D v).1, (D v).2) := by
    intro g v
    have h1 := mfderiv_apply_of_eventually (g := fun q : FramePair n × N ↦ ψ (g • q.1, q.2))
      (mdifferentiableAt_smul_prod g (0, y)) hψ (by rw [smul_zero]) (.of_forall fun q ↦ rfl) v
    have h2 := mfderiv_apply_of_eventually (g := fun q : FramePair n × N ↦ ψ (g • q.1, q.2))
      (f := fun q : FramePair n × N' ↦ (g • q.1, q.2)) hψ
      (mdifferentiableAt_smul_prod g (0, y')) hψ0 (hψg g) v
    rw [mfderiv_smul_prod] at h1
    exact h1.symm.trans (h2.trans (mfderiv_smul_prod g y' (D v)))
  -- `R` and `D` correspond to each other under `θ`.
  have hRD : ∀ v : FramePair n × EuclideanSpace ℝ (Fin k), R (0, v.2) = (0, (D v).2) := by
    intro v
    have h1 := mfderivWithin_apply_of_eventually (s := univ) (t := {p | 0 ≤ p.1.1})
      (g := fun q : FramePair n × N ↦ H (gramTheta q.1, q.2))
      (mdifferentiableAt_gramTheta_prod y).mdifferentiableWithinAt hH
      (by rw [hθ0]) (mem_univ _) (.of_forall fun q ↦ ⟨gramTheta_nonneg _, rfl⟩)
      (uniqueMDiffWithinAt_univ _) v
    have h2 := mfderiv_apply_of_eventually (g := fun q : FramePair n × N ↦ H (gramTheta q.1, q.2))
      (f := fun q : FramePair n × N' ↦ (gramTheta q.1, q.2)) hψ
      (mdifferentiableAt_gramTheta_prod y') hψ0 hHψ v
    rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_gramTheta_prod] at h1
    exact h1.symm.trans (h2.trans (mfderiv_gramTheta_prod y' (D v)))
  have hD2 : ∀ z, (D (z, 0)).2 = 0 := fun z ↦ by
    have := hRD (z, 0)
    rw [Prod.mk_zero_zero, map_zero] at this
    exact (congrArg Prod.snd this).symm
  have hD1 : ∀ v, (D (0, v)).1 = 0 := fun v ↦ by
    refine framePair_mem_fixedPoints_iff.1 fun g ↦ ?_
    have := congrArg Prod.fst (hDg g (0, v))
    rw [smul_zero] at this
    exact this.symm
  let C : FramePair n →ₗ[ℝ] FramePair n :=
    (LinearMap.fst ℝ _ _).comp (D.toLinearMap.comp (LinearMap.inl ℝ _ _))
  let B : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (LinearMap.snd ℝ _ _).comp (D.toLinearMap.comp (LinearMap.inr ℝ _ _))
  have hC := eq_frameRight_of_equivariant hn (C := C) fun g z ↦
    congrArg Prod.fst (hDg g (z, 0))
  set a := (planeCoeff hn (C (basePair hn))).1
  set b := (planeCoeff hn (C (basePair hn))).2
  have hDCB : ∀ v, D v = (frameRightLinear a b).prodMap B v := fun v ↦ by
    have h1 : D v = D (v.1, 0) + D (0, v.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [h1]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, hD1, add_zero]
      exact hC v.1
    · rw [Prod.snd_add, hD2, zero_add]
      rfl
  -- The second order terms.
  have hRC : ∀ z : FramePair n, (R ((0, (gramTheta z).2), 0)).1 =
      (0, (gramTheta (frameRight a b z)).2) := by
    intro z
    have hc : HasDerivAt (fun t : ℝ ↦ (ψ (t • z, y)).1) (C z) 0 := by
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ t • z) z univ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).hasDerivWithinAt (s := univ)
      have h2 := hasDerivWithinAt_fst_curve (S := univ) hψ.mdifferentiableWithinAt h1
        (zero_smul ℝ z) (fun _ _ ↦ mem_univ _)
      rw [mfderivWithin_univ] at h2
      exact hasDerivWithinAt_univ.1 h2
    let β : ℝ → ℝ × ℂ := fun s ↦ (s ^ 2 * (gramTheta z).1, s • (gramTheta z).2)
    have hβ : HasDerivWithinAt β (0, (gramTheta z).2) (Ici 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (gramTheta z).1) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (gramTheta z).1
      have h2 : HasDerivAt (fun s : ℝ ↦ s • (gramTheta z).2) (gramTheta z).2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (gramTheta z).2
      exact (h1.prodMk h2).hasDerivWithinAt
    have hf := hasDerivWithinAt_fst_curve hH hβ (by simp [β]) fun s _ ↦
      mul_nonneg (sq_nonneg s) (gramTheta_nonneg z)
    rw [← hC z]
    refine eq_of_gramTheta_curve hc (by rw [zero_smul, hψ0]) hf ?_
    have h3 : Tendsto (fun t : ℝ ↦ (t • z, y)) (𝓝 0) (𝓝 ((0 : FramePair n), y)) := by
      have : Continuous fun t : ℝ ↦ (t • z, y) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h3.eventually hHψ] with t ht
    rw [gramTheta_real_smul] at ht
    refine (congrArg Prod.fst ht).symm.trans ?_
    simp only [β]
    ring_nf
  have hRC' : ∀ z : FramePair n, (R ((0, (gramTheta z).2), 0)).1 =
      (0, 2 * (pairGram z).1 * conj a * b + (gramTheta z).2 * conj a ^ 2 +
        conj (gramTheta z).2 * b ^ 2) := fun z ↦ by
    rw [hRC, gramTheta_snd_frameRight]
  have hab : conj a * b = 0 := by
    obtain ⟨z, hz⟩ := exists_gramTheta_eq hn (p := (1, 0)) zero_le_one
    have h1 := hRC' z
    have h2 : (pairGram z).1 = 1 := by simp [pairGram_fst_eq, hz]
    rw [hz, h2] at h1
    have h3 := congrArg Prod.snd h1
    simpa [mul_assoc, show (R (((0 : ℝ), (0 : ℂ)), 0)) = 0 from map_zero R] using h3.symm
  refine ⟨a, b, B, R, ?_, fun v ↦ ?_, fun v ↦ ?_, fun w ↦ ?_, fun v ↦ ?_, ?_⟩
  · rcases mul_eq_zero.1 hab with h1 | h1
    · rw [(map_eq_zero _).1 h1, zero_mul]
    · rw [h1, mul_zero]
  · rw [← hDCB]
    exact mfderiv_apply_of_eventually hψ
      ((h'.isLocalDiffeomorph (0, y')).mdifferentiableAt (by simp)) hψ0 hτψ v
  · exact mfderivWithin_apply_of_eventually hH
      ((h'.contMDiffOn_base (0, y') (le_refl (0 : ℝ))).mdifferentiableWithinAt (by simp)) hH0
      (le_refl (0 : ℝ)) hκH (uniqueMDiffWithinAt_base y) v
  · obtain ⟨z, hz⟩ := exists_gramTheta_eq hn (p := (0, w)) (le_refl (0 : ℝ))
    have h1 := hRC' z
    rw [hz] at h1
    rw [h1, mul_assoc _ (conj a) b, hab, mul_zero, zero_add, mul_comm w, mul_comm (conj w)]
  · exact hRD (0, v)
  · have hβ : HasDerivWithinAt (fun s : ℝ ↦ (s, (0 : ℂ))) (1, 0) (Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))).hasDerivWithinAt
    have hf := hasDerivWithinAt_fst_curve (a := 0) hH hβ rfl fun s hs ↦ hs
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hf.mono Ioi_subset_Ici_self)
    refine ge_of_tendsto ((continuous_fst.tendsto _).comp h1) ?_
    have h2 : Tendsto (fun s : ℝ ↦ (((s, (0 : ℂ)), y) : (ℝ × ℂ) × N)) (𝓝[>] 0)
        (𝓝[{p | 0 ≤ p.1.1}] (0, y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ ↦ (((s, (0 : ℂ)), y) : (ℝ × ℂ) × N) := by fun_prop
        exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using (mem_Ioi.1 hs).le
    filter_upwards [h2.eventually hκH, self_mem_nhdsWithin] with s hs hs0
    have h3 : (H (((0 : ℝ), (0 : ℂ)), y)).1 = 0 := congrArg Prod.fst hH0
    rw [Function.comp_apply, slope_def_module, h3, sub_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.2 (mem_Ioi.1 hs0).le) hs.1

/-- The derivative of a tube is injective. -/
theorem IsKnotTube.injective_mfderiv (h : IsKnotTube Z φ τ κ) (y : N) :
    Injective (fun v : FramePair n × EuclideanSpace ℝ (Fin k) ↦
      (mfderiv 𝓣 (𝓡 (2 * n + k)) τ (0, y) v : EuclideanSpace ℝ (Fin (2 * n + k)))) := by
  intro v v' hv
  have h1 := h.isLocalDiffeomorph (0, y)
  refine (h1.mfderivToContinuousLinearEquiv (by simp)).injective ?_
  rw [← ContinuousLinearEquiv.coe_coe, h1.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact hv

/-- The derivative of the tube `κ` of `X` is injective. -/
theorem IsKnotTube.injective_mfderivWithin (h : IsKnotTube Z φ τ κ) (y : N) :
    Injective (fun v : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) ↦
      (mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ {p | 0 ≤ p.1.1} (0, y) v :
        EuclideanSpace ℝ (Fin (k + 2 + 1)))) := by
  obtain ⟨κi, hκi, hκκ⟩ := h.exists_base_inverse
  have h0 : ((0 : ℝ × ℂ), y) ∈ {p : (ℝ × ℂ) × N | 0 ≤ p.1.1} := le_refl (0 : ℝ)
  have h1 : MDifferentiableWithinAt (𝓡∂ (k + 2 + 1)) 𝓑 κi univ (κ (0, y)) :=
    ((hκi.contMDiffAt (h.isOpen_base.mem_nhds ⟨_, h0, rfl⟩)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  have h2 : ∀ v : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k), v =
      mfderivWithin (𝓡∂ (k + 2 + 1)) 𝓑 κi univ (κ (0, y))
        (mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ {p | 0 ≤ p.1.1} (0, y) v) := fun v ↦ by
    have h3 := mfderivWithin_apply_of_eventually (g := (id : (ℝ × ℂ) × N → (ℝ × ℂ) × N))
      ((h.contMDiffOn_base (0, y) h0).mdifferentiableWithinAt (by simp)) h1 rfl h0
      (by filter_upwards [self_mem_nhdsWithin] with p hp using ⟨mem_univ _, (hκκ p hp).symm⟩)
      (uniqueMDiffWithinAt_base y) v
    refine Eq.trans ?_ h3
    rw [mfderivWithin_id (uniqueMDiffWithinAt_base y)]
    rfl
  intro v v' hv
  rw [h2 v, h2 v']
  exact congrArg (mfderivWithin (𝓡∂ (k + 2 + 1)) 𝓑 κi univ (κ (0, y))) hv

/-- **The change of the frames with the tube** (Bredon, *Introduction to Compact Transformation
Groups*, p. 337). Let `(τ, κ)`, `(τ', κ')` be tubes with `τ(0, y) = τ'(0, y')`, and let `c`, `c'` be
frames at `y`, `y'`. There is a sign `s`, that of the change of the coordinate of `ℂ`, such that:

* the frames of `M` differ from those of `M^G` by `sⁿ`: they change by the same sign if `n` is even;
* the frames of `X` differ from those of `M^G` by `s`. -/
theorem IsKnotTube.exists_sign (h : IsKnotTube Z φ τ κ) (h' : IsKnotTube Z φ τ' κ') (hn : 2 ≤ n)
    {y : N} {y' : N'} (hy : τ (0, y) = τ' (0, y')) {c : Fin k → TangentSpace (𝓡 k) y}
    {c' : Fin k → TangentSpace (𝓡 k) y'} (hc : LinearIndependent ℝ c)
    (hc' : LinearIndependent ℝ c') :
    ∃ s : Prop, (SameSide (E := EuclideanSpace ℝ (Fin (2 * n + k))) (tubeFrame τ y c)
        (tubeFrame τ' y' c') ↔ ((Even n ∨ s) ↔
          SameSide (E := EuclideanSpace ℝ (Fin (2 * n + k))) (zeroFrame τ y c)
            (zeroFrame τ' y' c'))) ∧
      (SameSide (E := EuclideanSpace ℝ (Fin (k + 2 + 1))) (baseFrame κ y c) (baseFrame κ' y' c') ↔
        (s ↔ SameSide (E := EuclideanSpace ℝ (Fin (2 * n + k))) (zeroFrame τ y c)
          (zeroFrame τ' y' c'))) := by
  obtain ⟨a, b, B, R, hab, hD, hR, hRw, hRB, hR0⟩ := h.exists_derivatives h' hn hy
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  -- The derivatives of the changes of the tubes are injective.
  have hDi : Injective ((frameRightLinear (n := n) a b).prodMap B) := fun v v' hv ↦
    h.injective_mfderiv y ((hD v).trans ((congrArg _ hv).trans (hD v').symm))
  have hRi : Injective R := fun v v' hv ↦
    h.injective_mfderivWithin y ((hR v).trans ((congrArg _ hv).trans (hR v').symm))
  have hBi : Injective B := fun v v' hv ↦
    congrArg Prod.snd (@hDi (0, v) (0, v') (Prod.ext rfl hv))
  have hne : Complex.normSq a ≠ Complex.normSq b := fun he ↦ by
    have h0 : a = 0 ∧ b = 0 := by
      rcases mul_eq_zero.1 hab with h1 | h1 <;> rw [h1, map_zero] at he
      · exact ⟨h1, Complex.normSq_eq_zero.1 he.symm⟩
      · exact ⟨Complex.normSq_eq_zero.1 he, h1⟩
    obtain ⟨z, hz⟩ := exists_gramTheta_eq hn (p := (1, 0)) zero_le_one
    have h1 : z = 0 := congrArg Prod.fst (@hDi (z, 0) (0, 0) (by simp [h0, frameRight]))
    rw [gramTheta_eq_zero_iff.2 h1] at hz
    exact zero_ne_one (congrArg Prod.fst hz)
  have hx : Complex.normSq a - Complex.normSq b ≠ 0 := sub_ne_zero.2 hne
  -- The frames in the coordinates of the second tube.
  let L : FramePair n × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + k)) :=
    (mfderiv 𝓣 (𝓡 (2 * n + k)) τ' (0, y') :
      FramePair n × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + k))).toLinearMap
  let L' : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2 + 1)) :=
    (mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ' {p | 0 ≤ p.1.1} (0, y') :
      (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2 + 1))).toLinearMap
  have hL : Injective L := h'.injective_mfderiv y'
  have hL' : Injective L' := h'.injective_mfderivWithin y'
  have hz : SameSide (E := EuclideanSpace ℝ (Fin (2 * n + k))) (zeroFrame τ y c)
      (zeroFrame τ' y' c') ↔ SameSide (fun i ↦ B (c i)) c' := by
    have h1 : (zeroFrame τ y c : Fin k → EuclideanSpace ℝ (Fin (2 * n + k))) =
        fun i ↦ L (LinearMap.inr ℝ (FramePair n) _ (B (c i))) := funext fun i ↦ by
      refine (hD (0, c i)).trans (congrArg L (Prod.ext ?_ rfl))
      exact map_zero (frameRightLinear a b)
    rw [h1]
    exact sameSide_map_iff (L := L.comp (LinearMap.inr ℝ (FramePair n) _))
      (hL.comp LinearMap.inr_injective)
  have ht : SameSide (E := EuclideanSpace ℝ (Fin (2 * n + k))) (tubeFrame τ y c)
      (tubeFrame τ' y' c') ↔ (0 < (Complex.normSq a - Complex.normSq b) ^ n ↔
        SameSide (fun i ↦ B (c i)) c') := by
    refine Iff.trans ?_ (sameSide_joinFrame_complex_iff (n := n) hF hne B hBi hc hc')
    have h1 : (tubeFrame τ y c : Fin (2 * n + k) → EuclideanSpace ℝ (Fin (2 * n + k))) =
        fun i ↦ L ((frameRightLinear a b).prodMap B (joinFrame (complexFrame n) c i)) :=
      funext fun i ↦ hD _
    rw [h1]
    exact sameSide_map_iff hL
  have hd : 0 < (R ((1, 0), 0)).1.1 := by
    refine hR0.lt_of_ne fun h0 ↦ ?_
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := R.toLinearMap) hRi ((1, 0), 0)
    have h1 : v = v.1.1 • ((1, 0), 0) + ((0, v.1.2), 0) + (0, v.2) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
    have h2 : (R v).1.1 = 0 := by
      rw [h1, map_add, map_add, _root_.map_smul, hRB]
      simp [hRw, ← h0]
    exact zero_ne_one (h2.symm.trans (congrArg (fun p ↦ p.1.1) hv))
  have hα : ∀ x : ℂ, Complex.normSq (x ^ 2) = Complex.normSq x ^ 2 := fun x ↦ map_pow _ _ _
  have hsq : Complex.normSq (conj a ^ 2) - Complex.normSq (b ^ 2) =
      (Complex.normSq a - Complex.normSq b) * (Complex.normSq a + Complex.normSq b) := by
    rw [hα, hα, Complex.normSq_conj]
    ring
  have hpos : 0 < Complex.normSq a + Complex.normSq b := by
    refine (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).lt_of_ne fun h0 ↦ ?_
    refine hne ?_
    linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
  have hb : SameSide (E := EuclideanSpace ℝ (Fin (k + 2 + 1))) (baseFrame κ y c)
      (baseFrame κ' y' c') ↔ (0 < Complex.normSq a - Complex.normSq b ↔
        SameSide (fun i ↦ B (c i)) c') := by
    have h2 := sameSide_joinFrame_base_iff (R := R.toLinearMap) hF (α := conj a ^ 2) (β := b ^ 2)
      (sub_ne_zero.1 (hsq ▸ mul_ne_zero hx hpos.ne')) B hBi hRw hd hRB hc hc'
    rw [hsq, mul_pos_iff_of_pos_right hpos] at h2
    refine Iff.trans ?_ h2
    have h1 : (baseFrame κ y c : Fin (3 + k) → EuclideanSpace ℝ (Fin (k + 2 + 1))) =
        fun i ↦ L' (R (joinFrame baseVec c i)) := funext fun i ↦ hR _
    rw [h1]
    exact sameSide_map_iff hL'
  refine ⟨0 < Complex.normSq a - Complex.normSq b, ?_, ?_⟩
  · rw [ht, hz]
    refine iff_congr ?_ Iff.rfl
    rcases Nat.even_or_odd n with he | ho
    · exact iff_of_true (he.pow_pos hx) (.inl he)
    · rw [ho.pow_pos_iff, or_iff_right (Nat.not_even_iff_odd.2 ho)]
  · rw [hb, hz]

end Change

end TopComb
