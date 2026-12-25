module

public import TopComb.TransformationGroups.InvolutionOrder.OddFunction
public import TopComb.TransformationGroups.InvolutionOrder.SumsInvolutions

/-!
# Positive pairings of connected sums of involutions

Let `T` be a map of a closed manifold `S` of dimension `n = 2m + 1`, and `γ : S → ℂ` a smooth
function with `γ ∘ T = -γ`. Then `T` exchanges the sets `{Re γ ≥ 0}` and `{Re γ ≤ 0}`, and a linear
form `ev` on `Ȟⁿ(S; ℚ)` gives the quadratic form `x ↦ ev(δ(x ∪ T^* x))` on `Ȟᵐ({Re γ ≥ 0}; ℚ)`.
`TopComb.HasPositivePairing T ℓ m ν X` states that there are `γ`, with `Re γ` regular at its zeros,
and `ev` for which this form is positive definite on a space that is not zero, together with
conditions on `γ` and `ev` in the charts in `X`.

* `TopComb.IsSumGluing.hasPositivePairing`: the property for two involutions of homotopy spheres
  gives the property for their connected sums.
* `TopComb.HomotopySphereInvolution.exists_iterated_hasPositivePairing`: iterated sums.
* `TopComb.HasPositivePairing.not_end`: an involution with this property, with a fixed set of
  dimension less than `m`, is not the end of a smooth involution of `ℝⁿ⁺¹`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

/-! ### Positive pairings -/

/-- **Positive pairings**: `T` maps `B` to `A`, the space `Ȟᵐ(A; ℚ)` is not zero and
`ev(δ(x ∪ T^* x)) > 0` for all `x ≠ 0` in this space. -/
def IsPositivePairing {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] (m : ℕ)
    (T : C(X, X)) (A B : Set X) (ev : FieldCohomology ℚ (m + m + 1) X →ₗ[ℚ] ℚ) : Prop :=
  ∃ (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hBA : MapsTo T B A),
    Nontrivial (FieldCohomology ℚ m A) ∧
      ∀ x ≠ 0, 0 < ev (closedPairing ℚ m hA hB hAB x (pullClass ℚ m (mapsToMap T hBA) x))

variable {n : ℕ}

/-- **Regular points of the real part**: `γ` is smooth at `x`, and the derivative of `Re γ` at `x`
is not zero if `Re γ(x) = 0`. -/
def IsRealRegularAt {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc n) S] (γ : S → ℂ)
    (x : S) : Prop :=
  ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ x ∧
    ((γ x).re = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (γ y).re) x ≠ 0)

section Regular

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [TopologicalSpace N]
  [ChartedSpace (Euc n) N]

theorem IsRealRegularAt.contMDiffAt_re {γ : M → ℂ} {x : M} (h : IsRealRegularAt (n := n) γ x) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (γ y).re) x :=
  Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x h.1

/-- Positive smooth multiples have the same regular points. -/
theorem IsRealRegularAt.mul {γ : M → ℂ} {x : M} (h : IsRealRegularAt (n := n) γ x) {a : M → ℝ}
    (ha : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a) (h0 : 0 < a x) :
    IsRealRegularAt (n := n) (fun y => (a y : ℂ) * γ y) x := by
  have ha' : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp ha
  refine ⟨(contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp x
    (ha'.contMDiffAt.prodMk_space h.1), fun hx hd => ?_⟩
  have hx' : (γ x).re = 0 := by
    rw [Complex.re_ofReal_mul] at hx
    exact (mul_eq_zero.1 hx).resolve_left h0.ne'
  have h1 := ((ha x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (h.contMDiffAt_re.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (fun y => ((a y : ℂ) * γ y).re) = fun y => a y * (γ y).re :=
    funext fun y => Complex.re_ofReal_mul _ _
  rw [h2] at hd
  have h3 := h1.mfderiv.symm.trans hd
  refine h.2 hx' (ContinuousLinearMap.ext fun v => ?_)
  have h4 : a x * (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (γ y).re) x v) +
      (γ x).re * (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) a x v) = 0 := DFunLike.congr_fun h3 v
  rw [hx', zero_mul, add_zero] at h4
  exact (mul_eq_zero.1 h4).resolve_left h0.ne'

/-- Regular points and local diffeomorphisms. -/
theorem IsRealRegularAt.of_comp {j : M → N} {x : M} (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x)
    {f : N → ℂ} {g : M → ℂ} (hg : IsRealRegularAt (n := n) g x) (hfg : f ∘ j =ᶠ[𝓝 x] g) :
    IsRealRegularAt (n := n) f (j x) := by
  have hf := contMDiffAt_of_comp_isLocalDiffeomorphAt hj (hg.1.congr_of_eventuallyEq hfg)
  refine ⟨hf, fun h0 hd => hg.2 ?_ ?_⟩
  · rw [← hfg.eq_of_nhds]
    exact h0
  · have hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (f y).re) (j x) :=
      Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp _ hf
    have h1 : (fun y => (f y).re) ∘ j =ᶠ[𝓝 x] fun y => (g y).re :=
      hfg.mono fun y hy => congrArg Complex.re hy
    have h2 := mfderiv_comp x (hf'.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    rw [hd, h1.mfderiv_eq] at h2
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h2 v

end Regular

/-! ### The function of a sum -/

section Function

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (Euc n) S] {γ : S → ℂ}
  {ℓ : Euc n →L[ℝ] ℂ} {φ : Euc n → S} {k : ℕ}

/-- **Invariant scales**: if `γ ∘ T = -γ` and `T` is linear in the chart `φ`, the function `a` of
the normal form of `γ` in the chart can be chosen with `a ∘ T = a`. -/
theorem IsAdaptedChart.exists_invariant_scale (h : IsAdaptedChart γ ℓ φ) {T : S → S}
    (hT : ContMDiff (𝓡 n) (𝓡 n) ∞ T) (hi : Function.Involutive T) (hγT : ∀ x, γ (T x) = -γ x)
    (hφ : ∀ v, φ (linInvolution n k v) = T (φ v)) (hℓ : ∀ v, ℓ (linInvolution n k v) = -ℓ v) :
    ∃ a : S → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a ∧ (∀ x, 0 < a x) ∧ (∀ x, a (T x) = a x) ∧
      ∀ v, ‖v‖ ≤ 2 → (a (φ v) : ℂ) * γ (φ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v := by
  obtain ⟨a, ha, ha0, hn⟩ := h.exists_scale
  refine ⟨fun x => (a x + a (T x)) / 2, (contDiff_id.div_const 2).contMDiff.comp
    (ha.add (ha.comp hT)), fun x => half_pos (add_pos (ha0 _) (ha0 _)), fun x => ?_,
    fun v hv => ?_⟩
  · simp only [hi x, add_comm]
  · have h1 := hn v hv
    have h2 := hn (linInvolution n k v) (by rwa [LinearIsometryEquiv.norm_map])
    rw [LinearIsometryEquiv.norm_map, hℓ, hφ, hγT] at h2
    push_cast at h1 h2 ⊢
    linear_combination (h1 - h2) / 2

end Function

section SumFunction

variable {S₁ S₂ S : Type} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]
  {φ₁ : Euc n → S₁} {φ₂ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
  [CompactSpace S₁] [CompactSpace S₂] [T2Space S₁] [T2Space S₂] [T2Space S]

omit [CompactSpace S₁] [CompactSpace S₂] [T2Space S₂] [T2Space S] in
/-- The points of one summand are regular points of the function on a connected sum. -/
theorem IsSumGluing.isRealRegularAt_of_eqOn (h : IsSumGluing φ₁ φ₂ j₁ j₂) {ℓ : Euc n →L[ℝ] ℂ}
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) {g₁ : S₁ → ℂ} {g₂ : S₂ → ℂ} {γ : S → ℂ}
    (hγ₁ : ∀ x ∈ ballCompl φ₁, γ (j₁ x) = g₁ x) (hγ₂ : ∀ y ∈ ballCompl φ₂, γ (j₂ y) = g₂ y)
    (hg₁ : ∀ v, ‖v‖ ≤ 2 → g₁ (φ₁ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v)
    (hg₂ : ∀ v, ‖v‖ ≤ 2 → g₂ (φ₂ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v) {x : S₁}
    (hr : IsRealRegularAt (n := n) g₁ x) (hx : x ∈ ballCompl φ₁) :
    IsRealRegularAt (n := n) γ (j₁ x) := by
  refine .of_comp (h.isLocalDiffeomorphAt₁ x (ne_of_mem_ballCompl hx)) hr ?_
  have hK : IsClosed (φ₁ '' closedBall 0 (1 / 2)) :=
    ((isCompact_closedBall _ _).image h.isOpenEmbedding₁.continuous).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨v, hv, hvx⟩ =>
    hx ⟨v, closedBall_subset_ball (by norm_num) hv, hvx⟩] with y hy
  by_cases hy' : y ∈ ballCompl φ₁
  · exact hγ₁ y hy'
  · obtain ⟨v, hv, rfl⟩ := not_not.1 hy'
    have hv1 : 1 / 2 < ‖v‖ := by
      by_contra h1
      exact hy ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
    have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
    have hv2 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
    have h2 : 1 ≤ ‖inversion n v‖ := by
      rw [norm_inversion]
      exact (one_le_inv₀ (norm_pos_iff.2 hv0)).2 hv2.le
    have h3 : ‖inversion n v‖ ≤ 2 := by
      rw [norm_inversion]
      exact inv_le_of_inv_le₀ two_pos (by linarith)
    change γ (j₁ (φ₁ v)) = _
    rw [h.glue v hv0, hγ₂ _ (mem_ballCompl_of_le h.injective₂ h2), hg₂ _ h3,
      hg₁ v (by linarith), normalForm_inversion hℓ' hv0]

/-- **The function of a connected sum**: if `aᵢ γᵢ` have the normal form in the charts, they are
the restrictions of a function on `S`. -/
theorem IsSumGluing.exists_real_regular (h : IsSumGluing φ₁ φ₂ j₁ j₂) {ℓ : Euc n →L[ℝ] ℂ}
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) {γ₁ : S₁ → ℂ} {γ₂ : S₂ → ℂ}
    (hγ₁ : ∀ x, IsRealRegularAt (n := n) γ₁ x) (hγ₂ : ∀ x, IsRealRegularAt (n := n) γ₂ x)
    {a₁ : S₁ → ℝ} (ha₁ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a₁) (ha₁0 : ∀ x, 0 < a₁ x)
    (hn₁ : ∀ v, ‖v‖ ≤ 2 → (a₁ (φ₁ v) : ℂ) * γ₁ (φ₁ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v)
    {a₂ : S₂ → ℝ} (ha₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a₂) (ha₂0 : ∀ x, 0 < a₂ x)
    (hn₂ : ∀ v, ‖v‖ ≤ 2 → (a₂ (φ₂ v) : ℂ) * γ₂ (φ₂ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v) :
    ∃ γ : C(S, ℂ), (∀ s, IsRealRegularAt (n := n) γ s) ∧
      (∀ x ∈ ballCompl φ₁, γ (j₁ x) = a₁ x * γ₁ x) ∧
      ∀ y ∈ ballCompl φ₂, γ (j₂ y) = a₂ y * γ₂ y := by
  have hr₁ := fun x => (hγ₁ x).mul ha₁ (ha₁0 x)
  have hr₂ := fun x => (hγ₂ x).mul ha₂ (ha₂0 x)
  have hc₁ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun x => (a₁ x : ℂ) * γ₁ x := fun x => (hr₁ x).1
  have hc₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun x => (a₂ x : ℂ) * γ₂ x := fun x => (hr₂ x).1
  obtain ⟨γ, hγ, hγ'⟩ := h.exists_glue hc₁.continuous.continuousOn hc₂.continuous.continuousOn
    fun v hv => by
      have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ one_pos)
      rw [hn₁ v (by linarith), hn₂ _ (by rw [norm_inversion, hv]; norm_num),
        normalForm_inversion hℓ' hv0]
  refine ⟨γ, fun s => ?_, hγ, hγ'⟩
  rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact h.isRealRegularAt_of_eqOn hℓ' hγ hγ' hn₁ hn₂ (hr₁ x) hx
  · exact h.symm.isRealRegularAt_of_eqOn hℓ' hγ' hγ hn₂ hn₁ (hr₂ y) hy

end SumFunction

/-! ### Classes of a sum -/

section Classes

variable {S₁ S₂ S : Type} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]
  {φ₁ : Euc n → S₁} {φ₂ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
  [CompactSpace S₁] [CompactSpace S₂] [CompactSpace S] [T2Space S₁] [T2Space S₂] [T2Space S]
  {γ₁ : S₁ → ℂ} {γ₂ : S₂ → ℂ} {ℓ : Euc n →L[ℝ] ℂ} {P : PhasedSpace S} {P₁ : PhasedSpace S₁}
  {P₂ : PhasedSpace S₂} {w₂ : C(S₂, Euc n)} {p : C(S, S₁)} {w₁ : C(S₁, Euc n)} {q : C(S, S₂)}

/-- **The collapse map and the involutions**: `T^* p^* = p^* T₁^*` on the classes of the right half
of `S₁`. -/
theorem IsSumCollapse.pullClass_involution (h : IsSumGluing φ₁ φ₂ j₁ j₂)
    (h₁ : IsAdaptedChart γ₁ ℓ φ₁) (hP₁ : P₁.IsGivenBy γ₁)
    (H₁ : IsSumCollapse φ₁ φ₂ j₁ j₂ w₂ p) (H₂ : IsSumCollapse φ₂ φ₁ j₂ j₁ w₁ q)
    (hp : IsPhasedMap P P₁ p) (h₂ : IsAdaptedChart γ₂ ℓ φ₂) (hP₂ : P₂.IsGivenBy γ₂)
    (hq : IsPhasedMap P P₂ q) (hℓ : Function.Surjective ℓ) {T : C(S, S)} {T₁ : C(S₁, S₁)}
    {T₂ : C(S₂, S₂)} (hT : MapsTo T (P.sector leftArc) (P.sector rightArc))
    (hT₁ : MapsTo T₁ (P₁.sector leftArc) (P₁.sector rightArc))
    (hj₁ : ∀ x ∈ ballCompl φ₁, T₁ x ∈ ballCompl φ₁ ∧ T (j₁ x) = j₁ (T₁ x))
    (hj₂ : ∀ y ∈ ballCompl φ₂, T₂ y ∈ ballCompl φ₂ ∧ T (j₂ y) = j₂ (T₂ y)) (m : ℕ)
    (u : FieldCohomology ℚ (m + 1 + 1) (P₁.sector rightArc)) :
    pullClass ℚ (m + 1 + 1) (mapsToMap T hT) (pullClass ℚ (m + 1 + 1) (hp.sectorMap rightArc) u) =
      pullClass ℚ (m + 1 + 1) (hp.sectorMap leftArc)
        (pullClass ℚ (m + 1 + 1) (mapsToMap T₁ hT₁) u) := by
  have hπ := Real.pi_pos
  have b₁ : Real.pi / 2 ≤ -(Real.pi / 2) + 2 * Real.pi := by linarith
  have b₂ : -(Real.pi / 2) + 2 * Real.pi < Real.pi / 2 + 2 * Real.pi := by linarith
  have b₃ : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  have b₄ : Real.pi / 2 < -(Real.pi / 2) + 2 * Real.pi := by linarith
  let A : Set (P.sector leftArc) := Subtype.val ⁻¹' (j₁ '' ballCompl φ₁)
  let B : Set (P.sector leftArc) := Subtype.val ⁻¹' (j₂ '' ballCompl φ₂)
  let d := pullClass ℚ (m + 1 + 1) (mapsToMap T hT)
    (pullClass ℚ (m + 1 + 1) (hp.sectorMap rightArc) u) -
      pullClass ℚ (m + 1 + 1) (hp.sectorMap leftArc) (pullClass ℚ (m + 1 + 1) (mapsToMap T₁ hT₁) u)
  -- the difference is zero on the parts of `S₁` and `S₂`
  have hdA : pullClass ℚ (m + 1 + 1) (inclMap A) d = 0 := by
    let f : C(A, P₁.sector rightArc) := (hp.sectorMap rightArc).comp
      ((mapsToMap T hT).comp (inclMap A))
    have h3 : ∀ x : A, mapsToMap T₁ hT₁ (hp.sectorMap leftArc x.1) = f x := by
      rintro ⟨⟨s, hs⟩, x, hx, hxs⟩
      obtain rfl : j₁ x = s := hxs
      refine Subtype.ext ?_
      change T₁ (p (j₁ x)) = p (T (j₁ x))
      obtain ⟨h4, h5⟩ := hj₁ x hx
      rw [h5, H₁.apply₁ x hx, H₁.apply₁ _ h4]
    rw [map_sub, sub_eq_zero]
    refine ((congrArg (pullClass ℚ (m + 1 + 1) (inclMap A)) (pullClass_pullClass
      (h := (hp.sectorMap rightArc).comp (mapsToMap T hT)) (fun _ => rfl) u)).trans
        (pullClass_pullClass (h := f) (fun _ => rfl) u)).trans ?_
    exact ((congrArg (pullClass ℚ (m + 1 + 1) (inclMap A)) (pullClass_pullClass
      (h := (mapsToMap T₁ hT₁).comp (hp.sectorMap leftArc)) (fun _ => rfl) u)).trans
        (pullClass_pullClass (h := f) h3 u)).symm
  have hdB : pullClass ℚ (m + 1 + 1) (inclMap B) d = 0 := by
    let B' : Set (P.sector rightArc) := Subtype.val ⁻¹' (j₂ '' ballCompl φ₂)
    let g : C(B, B') := ⟨fun x => ⟨mapsToMap T hT x.1, by
      obtain ⟨⟨s, hs⟩, y, hy, hys⟩ := x
      obtain rfl : j₂ y = s := hys
      obtain ⟨h4, h5⟩ := hj₂ y hy
      exact ⟨_, h4, h5.symm⟩⟩, by fun_prop⟩
    have h3 := H₁.pullClass_sector_right h₁ hP₁ H₂ hp b₃ b₄ (m + 1) u
    have h4 := H₁.pullClass_sector_right h₁ hP₁ H₂ hp b₁ b₂ (m + 1)
      (pullClass ℚ (m + 1 + 1) (mapsToMap T₁ hT₁) u)
    let f : C(B, P₁.sector rightArc) := (hp.sectorMap rightArc).comp
      ((mapsToMap T hT).comp (inclMap B))
    rw [map_sub, sub_eq_zero]
    refine ((congrArg (pullClass ℚ (m + 1 + 1) (inclMap B)) (pullClass_pullClass
      (h := (hp.sectorMap rightArc).comp (mapsToMap T hT)) (fun _ => rfl) u)).trans
        (pullClass_pullClass (h := f) (fun _ => rfl) u)).trans ?_
    refine (pullClass_pullClass (f := g) (g := (hp.sectorMap rightArc).comp (inclMap B')) (h := f)
      (fun _ => rfl) u).symm.trans ?_
    refine (congrArg (pullClass ℚ (m + 1 + 1) g) h3).trans ((map_zero _).trans ?_)
    exact ((pullClass_pullClass (fun _ => rfl) _).trans h4).symm
  obtain ⟨⟨x, y⟩, hxy⟩ := (H₁.bijective_sector h h₁ hP₁ H₂ hp b₁ b₂ h₂ hP₂ hq hℓ m
    (rfl : leftArc = leftArc)).2 d
  have hxy' : pullClass ℚ (m + 1 + 1) (hp.sectorMap leftArc) x +
    pullClass ℚ (m + 1 + 1) (hq.sectorMap leftArc) y = d := hxy
  have hx : x = 0 := by
    refine (H₁.bijective_sector_left h h₁ hP₁ hp b₁ b₂ hℓ m).1 ?_
    rw [map_zero, ← hdA, ← hxy', map_add]
    refine (add_eq_left.2 ?_).symm.trans (congrArg (· + _)
      (pullClass_pullClass (fun _ => rfl) x).symm)
    exact (pullClass_pullClass (fun _ => rfl) y).trans
      (H₂.pullClass_sector_right h₂ hP₂ H₁ hq b₁ b₂ (m + 1) y)
  have hy : y = 0 := by
    refine (H₂.bijective_sector_left h.symm h₂ hP₂ hq b₁ b₂ hℓ m).1 ?_
    rw [map_zero, ← hdB, ← hxy', map_add]
    refine (add_eq_right.2 ?_).symm.trans (congrArg (_ + ·)
      (pullClass_pullClass (fun _ => rfl) y).symm)
    exact (pullClass_pullClass (fun _ => rfl) x).trans
      (H₁.pullClass_sector_right h₁ hP₁ H₂ hp b₁ b₂ (m + 1) x)
  rw [hx, hy, map_zero, map_zero, add_zero] at hxy'
  exact sub_eq_zero.1 hxy'.symm

/-- **Positive pairings of connected sums.** -/
theorem IsSumCollapse.isPositivePairing (h : IsSumGluing φ₁ φ₂ j₁ j₂)
    (h₁ : IsAdaptedChart γ₁ ℓ φ₁) (hP₁ : P₁.IsGivenBy γ₁)
    (H₁ : IsSumCollapse φ₁ φ₂ j₁ j₂ w₂ p) (H₂ : IsSumCollapse φ₂ φ₁ j₂ j₁ w₁ q)
    (hp : IsPhasedMap P P₁ p) (h₂ : IsAdaptedChart γ₂ ℓ φ₂) (hP₂ : P₂.IsGivenBy γ₂)
    (hq : IsPhasedMap P P₂ q) (hℓ : Function.Surjective ℓ) {T : C(S, S)} {T₁ : C(S₁, S₁)}
    {T₂ : C(S₂, S₂)} (hT : MapsTo T (P.sector leftArc) (P.sector rightArc))
    (hj₁ : ∀ x ∈ ballCompl φ₁, T₁ x ∈ ballCompl φ₁ ∧ T (j₁ x) = j₁ (T₁ x))
    (hj₂ : ∀ y ∈ ballCompl φ₂, T₂ y ∈ ballCompl φ₂ ∧ T (j₂ y) = j₂ (T₂ y)) {m : ℕ}
    {ev₁ : FieldCohomology ℚ (m + 1 + 1 + (m + 1 + 1) + 1) S₁ →ₗ[ℚ] ℚ}
    {ev₂ : FieldCohomology ℚ (m + 1 + 1 + (m + 1 + 1) + 1) S₂ →ₗ[ℚ] ℚ}
    {ev : FieldCohomology ℚ (m + 1 + 1 + (m + 1 + 1) + 1) S →ₗ[ℚ] ℚ}
    (hev₁ : ∀ x, ev (pullClass ℚ _ p x) = ev₁ x) (hev₂ : ∀ y, ev (pullClass ℚ _ q y) = ev₂ y)
    (D₁ : IsPositivePairing (m + 1 + 1) T₁ (P₁.sector rightArc) (P₁.sector leftArc) ev₁)
    (D₂ : IsPositivePairing (m + 1 + 1) T₂ (P₂.sector rightArc) (P₂.sector leftArc) ev₂) :
    IsPositivePairing (m + 1 + 1) T (P.sector rightArc) (P.sector leftArc) ev := by
  have hπ := Real.pi_pos
  have b₁ : Real.pi / 2 ≤ -(Real.pi / 2) + 2 * Real.pi := by linarith
  have b₂ : -(Real.pi / 2) + 2 * Real.pi < Real.pi / 2 + 2 * Real.pi := by linarith
  have b₃ : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  have b₄ : Real.pi / 2 < -(Real.pi / 2) + 2 * Real.pi := by linarith
  obtain ⟨_, _, _, hT₁, hn₁, D₁⟩ := D₁
  obtain ⟨_, _, _, hT₂, _, D₂⟩ := D₂
  have hbij := H₁.bijective_sector h h₁ hP₁ H₂ hp b₃ b₄ h₂ hP₂ hq hℓ m
    (rfl : rightArc = rightArc)
  refine ⟨PhasedSpace.isClosed_sector (isClosed_circleArc _ _),
    PhasedSpace.isClosed_sector (isClosed_circleArc _ _),
    PhasedSpace.sector_union_eq_univ rightArc_union_leftArc, hT, ?_, fun z hz => ?_⟩
  · exact (hbij.1.comp (LinearMap.inl_injective (R := ℚ)
      (M := FieldCohomology ℚ (m + 1 + 1) (P₁.sector rightArc)))).nontrivial
  · obtain ⟨⟨x, y⟩, rfl⟩ := hbij.2 z
    have hA := h.isClosed_image₁
    have hB := h.symm.isClosed_image₁
    have hU := h.image_union_image
    have k₁ : ∀ {b b' : ℝ}, b ≤ b' → b' < b + 2 * Real.pi → ∀ z, pullClass ℚ (m + 1 + 1)
        (inclMap (Subtype.val ⁻¹' (j₂ '' ballCompl φ₂) : Set (P.sector (circleArc b b'))))
          (pullClass ℚ (m + 1 + 1) (hp.sectorMap _) z) = 0 := fun hb hb' z =>
      (pullClass_pullClass (fun _ => rfl) z).trans
        (H₁.pullClass_sector_right h₁ hP₁ H₂ hp hb hb' (m + 1) z)
    have k₂ : ∀ {b b' : ℝ}, b ≤ b' → b' < b + 2 * Real.pi → ∀ z, pullClass ℚ (m + 1 + 1)
        (inclMap (Subtype.val ⁻¹' (j₁ '' ballCompl φ₁) : Set (P.sector (circleArc b b'))))
          (pullClass ℚ (m + 1 + 1) (hq.sectorMap _) z) = 0 := fun hb hb' z =>
      (pullClass_pullClass (fun _ => rfl) z).trans
        (H₂.pullClass_sector_right h₂ hP₂ H₁ hq hb hb' (m + 1) z)
    let x' := pullClass ℚ (m + 1 + 1) (mapsToMap T₁ hT₁) x
    let y' := pullClass ℚ (m + 1 + 1) (mapsToMap T₂ hT₂) y
    have c₁ := P.pairing_eq_zero (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      rightArc_union_leftArc hB hA ((union_comm _ _).trans hU) _ _ (k₁ b₃ b₄ x) (k₂ b₁ b₂ y')
    have c₂ := P.pairing_eq_zero (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      rightArc_union_leftArc hA hB hU _ _ (k₂ b₃ b₄ y) (k₁ b₁ b₂ x')
    have d₁ := hp.pairing_naturality (k := ℚ) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      rightArc_union_leftArc x x'
    have d₂ := hq.pairing_naturality (k := ℚ) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      rightArc_union_leftArc y y'
    have e₁ := H₁.pullClass_involution h h₁ hP₁ H₂ hp h₂ hP₂ hq hℓ hT hT₁ hj₁ hj₂ m x
    have e₂ := H₂.pullClass_involution h.symm h₂ hP₂ H₁ hq h₁ hP₁ hp hℓ hT hT₂ hj₂ hj₁ m y
    have key : ev (closedPairing ℚ (m + 1 + 1)
        (PhasedSpace.isClosed_sector (isClosed_circleArc _ _))
        (PhasedSpace.isClosed_sector (isClosed_circleArc _ _))
        (PhasedSpace.sector_union_eq_univ rightArc_union_leftArc)
        (pullClass ℚ (m + 1 + 1) (hp.sectorMap rightArc) x +
          pullClass ℚ (m + 1 + 1) (hq.sectorMap rightArc) y)
        (pullClass ℚ (m + 1 + 1) (mapsToMap T hT)
          (pullClass ℚ (m + 1 + 1) (hp.sectorMap rightArc) x +
            pullClass ℚ (m + 1 + 1) (hq.sectorMap rightArc) y))) =
        ev₁ (P₁.pairing ℚ (m + 1 + 1) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
          rightArc_union_leftArc x x') +
        ev₂ (P₂.pairing ℚ (m + 1 + 1) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
          rightArc_union_leftArc y y') := by
      rw [map_add (pullClass ℚ (m + 1 + 1) (mapsToMap T hT)), e₁, e₂]
      change ev (P.pairing ℚ (m + 1 + 1) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
        rightArc_union_leftArc (pullClass ℚ (m + 1 + 1) (hp.sectorMap _) x +
        pullClass ℚ (m + 1 + 1) (hq.sectorMap _) y) (pullClass ℚ (m + 1 + 1) (hp.sectorMap _) x' +
        pullClass ℚ (m + 1 + 1) (hq.sectorMap _) y')) = _
      rw [map_add, LinearMap.map_add₂, LinearMap.map_add₂, c₁, c₂, ← d₁, ← d₂, add_zero, zero_add,
        map_add, hev₁, hev₂]
    refine lt_of_lt_of_eq ?_ key.symm
    have hx0 : ∀ x : FieldCohomology ℚ (m + 1 + 1) (P₁.sector rightArc), 0 ≤ ev₁
        (P₁.pairing ℚ (m + 1 + 1) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
          rightArc_union_leftArc x (pullClass ℚ (m + 1 + 1) (mapsToMap T₁ hT₁) x)) := fun x => by
      by_cases h0 : x = 0
      · simp only [h0, map_zero, le_refl]
      · exact (D₁ x h0).le
    have hy0 : ∀ y : FieldCohomology ℚ (m + 1 + 1) (P₂.sector rightArc), 0 ≤ ev₂
        (P₂.pairing ℚ (m + 1 + 1) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
          rightArc_union_leftArc y (pullClass ℚ (m + 1 + 1) (mapsToMap T₂ hT₂) y)) := fun y => by
      by_cases h0 : y = 0
      · simp only [h0, map_zero, le_refl]
      · exact (D₂ y h0).le
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst hx hy
        exact (hz (by simp)).elim
      · exact add_pos_of_nonneg_of_pos (hx0 x) (D₂ y hy)
    · exact add_pos_of_pos_of_nonneg (D₁ x hx) (hy0 y)

end Classes

/-! ### Involutions with a positive pairing -/

theorem PhasedSpace.IsGivenBy.sector_right_eq {X : Type} [TopologicalSpace X] {P : PhasedSpace X}
    {γ : X → ℂ} (h : P.IsGivenBy γ) : P.sector rightArc = {x | 0 ≤ (γ x).re} :=
  Set.ext h.mem_right_iff

theorem PhasedSpace.IsGivenBy.sector_left_eq {X : Type} [TopologicalSpace X] {P : PhasedSpace X}
    {γ : X → ℂ} (h : P.IsGivenBy γ) : P.sector leftArc = {x | (γ x).re ≤ 0} :=
  Set.ext h.mem_left_iff

/-- **Maps with a positive pairing.** There is a smooth function `γ : S → ℂ` with `γ ∘ T = -γ` such
that `Re γ` is regular at its zeros, and a linear form `ev` on `Ȟⁿ(S; ℚ)`, `n = 2m + 1`, such that
`Ȟᵐ({Re γ ≥ 0}; ℚ) ≠ 0` and `ev(δ(x ∪ T^* x)) > 0` for all `x ≠ 0` in this space. All charts in the
set `X` are adapted to `γ`, and for the collapse map `c_φ : S → Sⁿ` along such a chart `φ` the
linear form `ev` satisfies `ev ∘ c_φ^* = ν` with a given linear form `ν` on `Ȟⁿ(Sⁿ; ℚ)`. -/
def HasPositivePairing {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (Euc n) S] (T : C(S, S)) (ℓ : Euc n →L[ℝ] ℂ) (m : ℕ)
    (ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ) (X : Set (Euc n → S)) : Prop :=
  ∃ γ : C(S, ℂ), (∀ x, γ (T x) = -γ x) ∧ (∀ x, IsRealRegularAt (n := n) γ x) ∧
    ∃ ev, IsPositivePairing m T {x | 0 ≤ (γ x).re} {x | (γ x).re ≤ 0} ev ∧
      ∀ φ ∈ X, ∃ hφ : IsAdaptedChart γ ℓ φ,
        ∀ z, ev (pullClass ℚ (m + m + 1) (chartCollapse hφ.isOpenEmbedding) z) = ν z

section Single

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (Euc n) S]
  {T : C(S, S)} {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ}

theorem HasPositivePairing.mono {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}
    {X Y : Set (Euc n → S)} (h : HasPositivePairing T ℓ m ν X) (hY : Y ⊆ X) :
    HasPositivePairing T ℓ m ν Y := by
  obtain ⟨γ, h1, h2, ev, h3, h4⟩ := h
  exact ⟨γ, h1, h2, ev, h3, fun φ hφ => h4 φ (hY hφ)⟩

/-- **Positive pairings with two disjoint charts**: the unit balls of an adapted chart with centres
`c` and `-c`, `ℓ(c) = 0`. -/
theorem HasPositivePairing.of_chart {γ : C(S, ℂ)} (hT : ∀ x, γ (T x) = -γ x)
    (hγ : ∀ x, IsRealRegularAt (n := n) γ x) {ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ}
    (D : IsPositivePairing m T {x | 0 ≤ (γ x).re} {x | (γ x).re ≤ 0} ev) {φ : Euc n → S}
    (hφ : IsAdaptedChart γ ℓ φ) {c : Euc n} (hc : ℓ c = 0) :
    ∃ ν, HasPositivePairing T ℓ m ν {φ ∘ ballParam c 1, φ ∘ ballParam (-c) 1} := by
  have h₁ := hφ.comp_ballParam hc
  have h₂ := hφ.comp_ballParam (c := -c) (by rw [map_neg, hc, neg_zero])
  refine ⟨ev ∘ₗ pullClass ℚ (m + m + 1) (chartCollapse h₁.isOpenEmbedding), γ, hT, hγ, ev, D, ?_⟩
  rintro _ (rfl | rfl)
  · exact ⟨h₁, fun z => rfl⟩
  · exact ⟨h₂, fun z => congrArg ev (pullClass_eq_of_homotopic
      (homotopic_chartCollapse_ballParam hφ.isOpenEmbedding (-c) c) z)⟩

/-- **Positive pairings and involutions of `ℝⁿ⁺¹`.** Let `S` be diffeomorphic to `Sⁿ`, `n = 2m + 1`.
A smooth map `T` of `S` with a positive pairing whose fixed set has dimension `d < m` at one point
is not the end of a smooth involution `J` of `ℝⁿ⁺¹`: one has `J(r h(s)) ≠ r h(T s)` for some `s` and
arbitrarily large `r`. -/
theorem HasPositivePairing.not_end (hn : n = 2 * m + 1)
    {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ} {X : Set (Euc n → S)}
    (H : HasPositivePairing T ℓ m ν X) (hTs : ContMDiff (𝓡 n) (𝓡 n) ∞ T) {x : S} (hx : T x = x)
    {d : ℕ} (hd : d < m) {b : Fin d → TangentSpace (𝓡 n) x} (hb : IsFixedFrame (𝓡 n) T x b)
    (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) :
    ¬ ∃ R : ℝ, ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1)) := by
  intro hJT
  obtain ⟨γ, hγT, hγ, ev, ⟨_, _, _, _, hnt, hev⟩, -⟩ := H
  refine not_subsingleton_iff_nontrivial.2 hnt (subsingleton_half_of_end hn h
    (f := fun s => (γ s).re) (fun s => (hγ s).contMDiffAt_re) (fun s => (hγ s).2) T hTs
    (fun s => by rw [hγT, Complex.neg_re]) hJ hi hJT hx hd hb ev hev)

end Single

namespace SmoothInvolution

/-- An involution as an element of the space of maps. -/
def toMap {k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (A : SmoothInvolution n k M) : C(M, M) := ⟨A, A.contMDiff.continuous⟩

variable {k : ℕ} {M N P : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P] {A : SmoothInvolution n k M}
  {B : SmoothInvolution n k N} {C : SmoothInvolution n k P} {φ₁ : Euc n → M} {φ₂ χ : Euc n → N}
  {j₁ : M → P} {j₂ : N → P} [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [T2Space P]
  [CompactSpace P] {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ}

omit [T2Space M] [CompactSpace M] in
/-- An involution preserves the complement of the unit ball of an invariant chart. -/
theorem IsPositiveChart.apply_mem_ballCompl (h : A.IsPositiveChart φ₁) {x : M}
    (hx : x ∈ ballCompl φ₁) : A x ∈ ballCompl φ₁ := by
  rintro ⟨v, hv, hvx⟩
  refine hx ⟨linInvolution n k v, ?_, ?_⟩
  · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hv
  · rw [h.apply_eq, hvx, A.involutive]

/-- **Positive pairings of connected sums of involutions of homotopy spheres** of dimension
`n = 2m + 1`, `m ≥ 2`, along the invariant charts `φ₁` and `φ₂`: positive pairings of `A` with the
chart `φ₁` and of `B` with the charts `φ₂` and `χ` give a positive pairing of the sum with the chart
`j₂ ∘ χ`, if the images of `φ₂` and `χ` are disjoint. -/
theorem IsSumAlong.hasPositivePairing (hm : 2 ≤ m) (hn : n = 2 * m + 1)
    (hM : Nonempty (ContinuousMap.HomotopyEquiv M (USph n)))
    (hN : Nonempty (ContinuousMap.HomotopyEquiv N (USph n)))
    (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) (hℓ : Function.Surjective ℓ)
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) (hℓk : ∀ v, ℓ (linInvolution n k v) = -ℓ v)
    {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}
    (H₁ : HasPositivePairing A.toMap ℓ m ν {φ₁}) (H₂ : HasPositivePairing B.toMap ℓ m ν {φ₂, χ})
    (hd : Disjoint (range χ) (range φ₂)) : HasPositivePairing C.toMap ℓ m ν {j₂ ∘ χ} := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain rfl : n = m + 1 + 1 + (m + 1 + 1) + 1 := by omega
  have hS := h.nonempty_homotopyEquiv (by omega) hM hN
  have hn0 : m + 1 + 1 + (m + 1 + 1) + 1 ≠ 0 := by omega
  have := (isModCohomologySphere_of_homotopySphere hM).preconnectedSpace hn0
  have := (isModCohomologySphere_of_homotopySphere hN).preconnectedSpace hn0
  have := (isModCohomologySphere_of_homotopySphere hS).preconnectedSpace hn0
  have hG := h.isSumGluing
  obtain ⟨γ₁, hT₁, hr₁, ev₁, D₁, hD₁⟩ := H₁
  obtain ⟨γ₂, hT₂, hr₂, ev₂, D₂, hD₂⟩ := H₂
  obtain ⟨h₁, ho₁⟩ := hD₁ φ₁ rfl
  obtain ⟨h₂, ho₂⟩ := hD₂ φ₂ (Or.inl rfl)
  obtain ⟨hχ, ho₃⟩ := hD₂ χ (Or.inr rfl)
  obtain ⟨a₁, ha₁, ha₁0, ha₁T, hn₁⟩ := h₁.exists_invariant_scale A.contMDiff A.involutive hT₁
    h.chart₁.apply_eq hℓk
  obtain ⟨a₂, ha₂, ha₂0, ha₂T, hn₂⟩ := h₂.exists_invariant_scale B.contMDiff B.involutive hT₂
    h.chart₂.apply_eq hℓk
  obtain ⟨γ, hγ, hγj₁, hγj₂⟩ := hG.exists_real_regular hℓ' hr₁ hr₂ ha₁ ha₁0 hn₁ ha₂ ha₂0 hn₂
  have hj₁ : ∀ x ∈ ballCompl φ₁, A.toMap x ∈ ballCompl φ₁ ∧ C.toMap (j₁ x) = j₁ (A.toMap x) :=
    fun x hx => ⟨h.chart₁.apply_mem_ballCompl hx, (h.emb₁.apply_eq x (ne_of_mem_ballCompl hx)).symm⟩
  have hj₂ : ∀ y ∈ ballCompl φ₂, B.toMap y ∈ ballCompl φ₂ ∧ C.toMap (j₂ y) = j₂ (B.toMap y) :=
    fun y hy => ⟨h.chart₂.apply_mem_ballCompl hy, (h.emb₂.apply_eq y (ne_of_mem_ballCompl hy)).symm⟩
  have hγT : ∀ s, γ (C.toMap s) = -γ s := fun s => by
    rcases hG.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨h3, h4⟩ := hj₁ x hx
      have h5 : a₁ (A.toMap x) = a₁ x := ha₁T x
      rw [h4, hγj₁ _ h3, hγj₁ x hx, hT₁, h5, mul_neg]
    · obtain ⟨h3, h4⟩ := hj₂ y hy
      have h5 : a₂ (B.toMap y) = a₂ y := ha₂T y
      rw [h4, hγj₂ _ h3, hγj₂ y hy, hT₂, h5, mul_neg]
  have hχ' : ∀ v, χ v ∈ ballCompl φ₂ := fun v ⟨u, _, hu⟩ =>
    hd.le_bot ⟨mem_range_self v, hu ▸ mem_range_self u⟩
  have hadapted : IsAdaptedChart γ ℓ (j₂ ∘ χ) := by
    refine ⟨hG.isLocalDiffeomorph_comp hχ.isLocalDiffeomorph hd,
      hG.injective_comp hχ.injective hd, ?_⟩
    obtain ⟨r, hr, hr0, hrχ⟩ := hχ.exists_factor
    refine ⟨fun v => a₂ (χ v) * r v, ?_, fun v => mul_pos (ha₂0 _) (hr0 v), fun v => ?_⟩
    · exact (ha₂.comp hχ.isLocalDiffeomorph.contMDiff).contDiff.mul hr
    · rw [Function.comp_apply, hγj₂ _ (hχ' v), hrχ]
      push_cast
      ring
  obtain ⟨w₂, p, Hp, hw₂⟩ := hG.exists_isSumCollapse γ₂.continuous h₂ hℓ hℓ'
  obtain ⟨w₁, q, Hq, hw₁⟩ := hG.symm.exists_isSumCollapse γ₁.continuous h₁ hℓ hℓ'
  have hc₁ : ∀ x ∈ ballCompl φ₁, ∃ c : ℝ, 0 < c ∧ γ (j₁ x) = c * γ₁ x := fun x hx =>
    ⟨_, ha₁0 x, hγj₁ x hx⟩
  have hc₂ : ∀ y ∈ ballCompl φ₂, ∃ c : ℝ, 0 < c ∧ γ (j₂ y) = c * γ₂ y := fun y hy =>
    ⟨_, ha₂0 y, hγj₂ y hy⟩
  have hP := isGivenBy_phasedSpaceOf γ
  have hP₁ := isGivenBy_phasedSpaceOf γ₁
  have hP₂ := isGivenBy_phasedSpaceOf γ₂
  have hp := Hp.isPhasedMap hG h₁ hw₂ hc₁ hc₂ hP hP₁
  have hq := Hq.isPhasedMap hG.symm h₂ hw₁ hc₂ hc₁ hP hP₂
  obtain ⟨ev, hev, hev₁, hev₂⟩ := Hp.exists_ev (by omega) hS Hq hG hχ.isOpenEmbedding hd
    hadapted.isOpenEmbedding ho₁ ho₂ ho₃
  refine ⟨γ, hγT, hγ, ev, ?_, ?_⟩
  · rw [← hP₁.sector_right_eq, ← hP₁.sector_left_eq] at D₁
    rw [← hP₂.sector_right_eq, ← hP₂.sector_left_eq] at D₂
    rw [← hP.sector_right_eq, ← hP.sector_left_eq]
    refine Hp.isPositivePairing hG h₁ hP₁ Hq hp h₂ hP₂ hq hℓ (fun s hs => ?_) hj₁ hj₂ hev₁ hev₂
      D₁ D₂
    rw [hP.mem_right_iff, hγT, Complex.neg_re]
    linarith [(hP.mem_left_iff s).1 hs]
  · rintro _ rfl
    exact ⟨hadapted, hev⟩

end SmoothInvolution

namespace HomotopySphereInvolution

variable {k : ℕ} {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ}
  {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}

/-- **Positive pairings of iterated sums.** Let `B` have a positive pairing with two invariant
charts with disjoint images, and let `Q r C` be a property of `r` and `C` that holds for `1` and `B`
and that is passed from `r`, `A` to `r + 1` and each connected sum of `A` and `B`. Then for all
`r ≥ 1` there is `C` with the property `Q r C` that has a positive pairing. -/
theorem exists_iterated_hasPositivePairing (hm : 2 ≤ m) (hn : n = 2 * m + 1) (hk0 : k ≠ 0)
    (hk : k < n) (hℓ : Function.Surjective ℓ) (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v)
    (hℓk : ∀ v, ℓ (linInvolution n k v) = -ℓ v)
    (B : HomotopySphereInvolution n k) {φ χ : Euc n → B.Carrier}
    (hφ : B.involution.IsPositiveChart φ) (hχ : B.involution.IsPositiveChart χ)
    (hd : Disjoint (range χ) (range φ)) (H : HasPositivePairing B.involution.toMap ℓ m ν {φ, χ})
    {Q : ℕ → HomotopySphereInvolution n k → Prop} (hQ : Q 1 B)
    (hQ' : ∀ r A C, Q r A → A.IsConnectedSum B C → Q (r + 1) C) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C, Q r C ∧ ∃ ψ : Euc n → C.Carrier, C.involution.IsPositiveChart ψ ∧
      HasPositivePairing C.involution.toMap ℓ m ν {ψ} := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨B, hQ, φ, hφ, H.mono (by simp)⟩
  | succ r _ ih =>
    obtain ⟨A, hA, ψ, hψ, HA⟩ := ih
    obtain ⟨C, j₁, j₂, h⟩ := A.exists_isSumAlong (by omega) hk0 hk.le B hψ hφ
    refine ⟨C, hQ' r A C hA h.isConnectedSum, j₂ ∘ χ, hχ.comp_embedding h.emb₂ fun v hv => ?_,
      h.hasPositivePairing hm hn A.nonempty_homotopyEquiv B.nonempty_homotopyEquiv hℓ hℓ' hℓk HA H
        hd⟩
    exact hd.le_bot ⟨mem_range_self v, hv ▸ mem_range_self 0⟩

end HomotopySphereInvolution

end TopComb
