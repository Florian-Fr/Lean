module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import TopComb.OddFunctionTubes.SubsetParam

/-!
# Retracts, zero sets and vector bundles with smooth parametrizations

Constructions of smooth parametrizations of subsets of a vector space `V` near a point `x`.

* `TopComb.OddFunctionTubes.exists_isSubsetParam_retract`: the fixed set `{R(v) = v}` of a smooth
  map with `R ∘ R = R` near `x`. The parameter space is the fixed space of `dR_x`.
* `TopComb.OddFunctionTubes.IsSubsetParam.exists_zeroSet`: the zeros in `S` of a smooth map `h`
  whose derivative at `x` maps the tangent space of `S` onto the target. The parameter space is the
  kernel.
* `TopComb.OddFunctionTubes.IsSubsetParam.exists_totalSpace`: the set of the points `(v, a, b)`,
  `v ∈ S`, `a` and `b` in the image of a smooth family of projections `Q(v)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {V T T' H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup T'] [NormedSpace ℝ T']
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **The inverse function theorem** for maps that are smooth near a point: the inverse is smooth
near the image point. -/
theorem exists_smooth_localInverse [CompleteSpace T] {k : T → T'} {a : T} {b : T'}
    (hk : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ k t) (hab : k a = b) (K : T ≃L[ℝ] T')
    (hK : HasFDerivAt k (K : T →L[ℝ] T') a) :
    ∃ j : T' → T, j b = a ∧ (∀ᶠ s in 𝓝 b, ContDiffAt ℝ ∞ j s) ∧ (∀ᶠ t in 𝓝 a, j (k t) = t) ∧
      ∀ᶠ s in 𝓝 b, k (j s) = s := by
  have hk0 := hk.self_of_nhds
  let κ := hk0.toOpenPartialHomeomorph k hK (by simp)
  have ha : a ∈ κ.source := hk0.mem_toOpenPartialHomeomorph_source hK (by simp)
  have hb : b ∈ κ.target := hab ▸ κ.map_source ha
  have hs : κ.symm b = a := by
    have := κ.left_inv ha
    rwa [show κ a = b from hab] at this
  have hc : Tendsto κ.symm (𝓝 b) (𝓝 a) := by
    have := (κ.continuousAt_symm hb).tendsto
    rwa [hs] at this
  have h1 : ∀ᶠ t in 𝓝 a, fderiv ℝ k t ∈ range ((↑) : (T ≃L[ℝ] T') → T →L[ℝ] T') := by
    refine (hk0.continuousAt_fderiv (by simp)).eventually ?_
    rw [hK.fderiv]
    exact ContinuousLinearEquiv.nhds K
  refine ⟨κ.symm, hs, ?_, Filter.eventually_of_mem (κ.open_source.mem_nhds ha)
    fun t ht => κ.left_inv ht, Filter.eventually_of_mem (κ.open_target.mem_nhds hb)
    fun s hs => κ.right_inv hs⟩
  filter_upwards [hc.eventually h1, hc.eventually hk, κ.open_target.mem_nhds hb] with
    t ⟨M, hM⟩ h3 h4
  refine κ.contDiffAt_symm h4 (f₀' := M) ?_ h3
  rw [hM]
  exact (h3.differentiableAt (by simp)).hasFDerivAt

/-- The derivative of an idempotent map at a fixed point is idempotent. -/
theorem fderiv_idempotent {R : V → V} {x : V} (hR : DifferentiableAt ℝ R x) (hx : R x = x)
    (hi : ∀ᶠ v in 𝓝 x, R (R v) = R v) (a : V) :
    fderiv ℝ R x (fderiv ℝ R x a) = fderiv ℝ R x a := by
  have h1 : HasFDerivAt R (fderiv ℝ R x) (R x) := by rw [hx]; exact hR.hasFDerivAt
  exact DFunLike.congr_fun ((h1.comp x hR.hasFDerivAt).unique
    (hR.hasFDerivAt.congr_of_eventuallyEq hi)) a

/-- The space `{a | A a = a}`. -/
def fixedVectors (A : V →L[ℝ] V) : Submodule ℝ V := LinearMap.eqLocus (A : V →ₗ[ℝ] V) .id

theorem mem_fixedVectors {A : V →L[ℝ] V} {a : V} : a ∈ fixedVectors A ↔ A a = a := Iff.rfl

/-- An idempotent map as a map onto its image. -/
def toFixedVectors (A : V →L[ℝ] V) (hA : ∀ a, A (A a) = A a) : V →L[ℝ] fixedVectors A :=
  A.codRestrict _ hA

theorem coe_toFixedVectors (A : V →L[ℝ] V) (hA : ∀ a, A (A a) = A a) (a : V) :
    (toFixedVectors A hA a : V) = A a := rfl

theorem toFixedVectors_coe (A : V →L[ℝ] V) (hA : ∀ a, A (A a) = A a) (a : fixedVectors A) :
    toFixedVectors A hA a = a := Subtype.ext a.2

/-- **Smooth retracts.** Let `R` be smooth near `x = R(x)` with `R ∘ R = R` near `x`, and let `S` be
the set `{R(v) = v}` near `x`. Then `S` has a smooth parametrization near `x` by the fixed space of
`dR_x`, whose derivative is the inclusion. -/
theorem exists_isSubsetParam_retract [FiniteDimensional ℝ V] {S : Set V} {x : V} {R : V → V}
    (hR : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ R v) (hx : R x = x) (hi : ∀ᶠ v in 𝓝 x, R (R v) = R v)
    (hS : ∀ᶠ v in 𝓝 x, v ∈ S ↔ R v = v) :
    ∃ P : OpenPartialHomeomorph (fixedVectors (fderiv ℝ R x)) S, IsSubsetParam S x P ∧
      ∀ a, fderiv ℝ (fun t => (P t : V)) 0 a = a := by
  have hR0 := hR.self_of_nhds
  let Q := fderiv ℝ R x
  have hQd : HasFDerivAt R Q x := (hR0.differentiableAt (by simp)).hasFDerivAt
  have hQ : ∀ a, Q (Q a) = Q a := fderiv_idempotent (hR0.differentiableAt (by simp)) hx hi
  let T := fixedVectors Q
  let q : V →L[ℝ] T := toFixedVectors Q hQ
  have hRc : Tendsto R (𝓝 x) (𝓝 x) := by
    have := hR0.continuousAt.tendsto
    rwa [hx] at this
  let τ : T → V := fun t => x + t
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.add T.subtypeL.contDiff
  have hτ0 : τ 0 = x := add_zero x
  have hτc : Tendsto τ (𝓝 0) (𝓝 x) := by
    have := hτ.continuous.tendsto 0
    rwa [hτ0] at this
  have hτd : HasFDerivAt τ T.subtypeL 0 := T.subtypeL.hasFDerivAt.const_add x
  let φ : T → V := R ∘ τ
  have hφ : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ φ t :=
    (hτc.eventually hR).mono fun t ht => ht.comp t hτ.contDiffAt
  have hφ0 : φ 0 = x := (congrArg R hτ0).trans hx
  have hφc : Tendsto φ (𝓝 0) (𝓝 x) := hRc.comp hτc
  have hφd : HasFDerivAt φ (Q.comp T.subtypeL) 0 := by
    refine HasFDerivAt.comp 0 ?_ hτd
    rw [hτ0]
    exact hQd
  have hφd' : HasFDerivAt φ T.subtypeL 0 := by
    convert hφd using 1
    ext t
    exact t.2.symm
  let k : T → T := fun t => q (φ t - x)
  have hk : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ k t := hφ.mono fun t ht =>
    q.contDiff.contDiffAt.comp t (ht.sub contDiffAt_const)
  have hk0 : k 0 = 0 := by
    change q (φ 0 - x) = 0
    rw [hφ0, sub_self, map_zero]
  have hkd : HasFDerivAt k ((ContinuousLinearEquiv.refl ℝ T : T ≃L[ℝ] T) : T →L[ℝ] T) 0 := by
    have h1 : HasFDerivAt k (q.comp T.subtypeL) 0 :=
      q.hasFDerivAt.comp 0 (hφd'.sub_const x)
    have h2 : q.comp T.subtypeL = ((ContinuousLinearEquiv.refl ℝ T : T ≃L[ℝ] T) : T →L[ℝ] T) :=
      ContinuousLinearMap.ext fun t => toFixedVectors_coe Q hQ t
    rwa [h2] at h1
  obtain ⟨j, hj0, hj, hjk, hkj⟩ := exists_smooth_localInverse hk hk0 _ hkd
  let l : V → T := fun v => j (q (v - x))
  have hqc : Tendsto (fun v => q (v - x)) (𝓝 x) (𝓝 0) := by
    have : Continuous fun v => q (v - x) := q.continuous.comp (continuous_id.sub continuous_const)
    have := this.tendsto x
    rwa [sub_self, map_zero] at this
  have hjc : Tendsto j (𝓝 0) (𝓝 0) := by
    have := hj.self_of_nhds.continuousAt.tendsto
    rwa [hj0] at this
  -- `Q` is injective on `S` near `x`
  have hinj : ∀ᶠ p : V × V in 𝓝 (x, x), R p.1 = p.1 → R p.2 = p.2 → Q (p.1 - p.2) = 0 →
      p.1 = p.2 := by
    have h1 := (hR0.hasStrictFDerivAt hQd (by simp)).isLittleO.def (show (0 : ℝ) < 1 / 2 by
      norm_num)
    filter_upwards [h1] with p h2 h3 h4 h5
    rw [h3, h4, h5, sub_zero] at h2
    have h6 := norm_nonneg (p.1 - p.2)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  have hRφ : ∀ᶠ t in 𝓝 (0 : T), R (φ t) = φ t := hτc.eventually hi
  obtain ⟨P, hP, hPφ⟩ := exists_isSubsetParam (S := S) (x := x) (φ := φ) (l := l)
    (hS.self_of_nhds.2 hx) hφ
    ((hqc.eventually hj).mono fun v hv =>
      hv.comp v (q.contDiff.contDiffAt.comp v (contDiffAt_id.sub contDiffAt_const))) hφ0
    (by filter_upwards [hφc.eventually hS, hRφ] with t h1 h2 using h1.2 h2)
    hjk (by
      have h1 : Tendsto (fun v => (φ (l v), v)) (𝓝 x) (𝓝 (x, x)) :=
        ((hφc.comp (hjc.comp hqc)).prodMk_nhds tendsto_id)
      filter_upwards [h1.eventually hinj, (hjc.comp hqc).eventually hRφ, hqc.eventually hkj, hS]
        with v h2 h3 h4 h5 h6
      refine h2 h3 (h5.1 h6) ?_
      have h7 : Q (φ (l v) - x) = Q (v - x) := congrArg Subtype.val h4
      rw [show φ (l v) - v = (φ (l v) - x) - (v - x) by abel, map_sub, h7, sub_self])
  refine ⟨P, hP, fun a => ?_⟩
  rw [(hφd'.congr_of_eventuallyEq hPφ).fderiv]
  rfl

namespace IsSubsetParam

variable {S : Set V} {x : V} {P : OpenPartialHomeomorph T S}

/-- **Regular zero sets.** Let `S` have a smooth parametrization near `x` with derivative `D₀`, and
let `h` be smooth near `x`, `h(x) = 0`, such that `dh_x ∘ D₀` is onto. Then the set `S'` of the
zeros of `h` in `S` near `x` has a smooth parametrization by the kernel of `dh_x ∘ D₀`, with
derivative the restriction of `D₀`. -/
theorem exists_zeroSet [FiniteDimensional ℝ T] [FiniteDimensional ℝ H] (hP : IsSubsetParam S x P)
    {S' : Set V} {h : V → H} (hh : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ h v) (hx : h x = 0)
    (hs : Function.Surjective ((fderiv ℝ h x).comp (fderiv ℝ (fun t => (P t : V)) 0)))
    (hS : ∀ᶠ v in 𝓝 x, v ∈ S' ↔ v ∈ S ∧ h v = 0) :
    ∃ P' : OpenPartialHomeomorph
        ((fderiv ℝ h x).comp (fderiv ℝ (fun t => (P t : V)) 0)).ker S',
      IsSubsetParam S' x P' ∧
      ∀ a, fderiv ℝ (fun t => (P' t : V)) 0 a = fderiv ℝ (fun t => (P t : V)) 0 a := by
  have := FiniteDimensional.completeSpace ℝ T
  obtain ⟨l, hl, hlP⟩ := hP.exists_leftInverse
  let ψ : T → V := fun t => (P t : V)
  let D := (fderiv ℝ h x).comp (fderiv ℝ ψ 0)
  obtain ⟨π, hπ⟩ : D.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional _
  have hψ0 : ψ 0 = x := hP.apply_zero
  have hψc : Tendsto ψ (𝓝 0) (𝓝 x) := by
    have : Tendsto ψ (𝓝 0) (𝓝 (ψ 0)) := hP.contDiffAt.continuousAt.tendsto
    rwa [hψ0] at this
  let f : T → H × D.ker := fun t => (h (ψ t), π t)
  have hf : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ f t := by
    filter_upwards [hP.eventually_contDiffAt, hψc.eventually hh] with t h1 h2
    exact (h2.comp t h1).prodMk π.contDiff.contDiffAt
  have hf0 : f 0 = 0 := Prod.ext ((congrArg h hψ0).trans hx) (map_zero π)
  have hfd : HasFDerivAt f (D.prod π) 0 := by
    refine HasFDerivAt.prodMk (HasFDerivAt.comp 0 ?_ hP.hasFDerivAt) π.hasFDerivAt
    rw [hψ0]
    exact (hh.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (D.prod π : T →ₗ[ℝ] H × D.ker) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun t ht => ?_)
    have h1 : D t = 0 := congrArg Prod.fst ht
    have h2 : π t = 0 := congrArg Prod.snd ht
    have h3 := hπ ⟨t, h1⟩
    exact congrArg Subtype.val (h3.symm.trans h2)
  have hdim : finrank ℝ T = finrank ℝ (H × D.ker) := by
    have h1 := (D : T →ₗ[ℝ] H).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
    rw [Module.finrank_prod]
    exact h1.symm
  let K : T ≃L[ℝ] H × D.ker :=
    (LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv
  obtain ⟨j, hj0, hj, hjf, hfj⟩ := exists_smooth_localInverse hf hf0 K hfd
  have hjc : Tendsto j (𝓝 0) (𝓝 0) := by
    have := hj.self_of_nhds.continuousAt.tendsto
    rwa [hj0] at this
  have hi : Tendsto (fun w : D.ker => ((0 : H), w)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk continuous_const continuous_id).tendsto' _ _ rfl
  let φ : D.ker → V := fun w => ψ (j (0, w))
  have hφ : ∀ᶠ w in 𝓝 (0 : D.ker), ContDiffAt ℝ ∞ φ w := by
    filter_upwards [hi.eventually hj, (hjc.comp hi).eventually hP.eventually_contDiffAt] with
      w h1 h2
    exact ContDiffAt.comp w (g := ψ) h2 (h1.comp w (contDiffAt_const.prodMk contDiffAt_id))
  have hφ0 : φ 0 = x := (congrArg ψ hj0).trans hψ0
  have hφc : Tendsto φ (𝓝 0) (𝓝 x) := hψc.comp (hjc.comp hi)
  have hfφ : ∀ᶠ w in 𝓝 (0 : D.ker), h (φ w) = 0 ∧ π (j (0, w)) = w :=
    (hi.eventually hfj).mono fun w hw => ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  have hl0 : l x = 0 := by
    have := hlP.self_of_nhds
    rwa [hP.apply_zero] at this
  have hlc : Tendsto l (𝓝 x) (𝓝 0) := by
    have := hl.self_of_nhds.continuousAt.tendsto
    rwa [hl0] at this
  obtain ⟨P', hP', hPφ⟩ := exists_isSubsetParam (S := S') (x := x) (φ := φ) (l := fun v => π (l v))
    (hS.self_of_nhds.2 ⟨hP.mem, hx⟩) hφ (hl.mono fun v hv => π.contDiff.contDiffAt.comp v hv) hφ0
    (by filter_upwards [hφc.eventually hS, hfφ] with w h1 h2 using h1.2 ⟨(P _).2, h2.1⟩)
    (by filter_upwards [(hjc.comp hi).eventually hlP, hfφ] with w h1 h2
        exact (congrArg π h1).trans h2.2)
    (by
      filter_upwards [hS, eventually_nhdsWithin_iff.1 (hP.eventually_right_inv hlP),
        hlc.eventually hjf] with v h1 h2 h3 h4
      obtain ⟨h5, h6⟩ := h1.1 h4
      obtain ⟨t, -, h7, h8⟩ := h2 h5
      have h9 : f (l v) = (0, π (l v)) := by
        rw [h8]
        exact Prod.ext ((congrArg h h7).trans h6) rfl
      change ψ (j (0, π (l v))) = v
      rw [← h9, h3, h8]
      exact h7)
  refine ⟨P', hP', fun a => ?_⟩
  have h1 : HasFDerivAt j (K.symm : H × D.ker →L[ℝ] T) 0 := by
    have h2 := (hj.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt j (fderiv ℝ j 0) (f 0) := by rwa [hf0]
    have h4 := (h3.comp 0 hfd).unique ((hasFDerivAt_id (0 : T)).congr_of_eventuallyEq hjf)
    have h5 : fderiv ℝ j 0 = (K.symm : H × D.ker →L[ℝ] T) := ContinuousLinearMap.ext fun z => by
      obtain ⟨t, rfl⟩ := K.surjective z
      exact (DFunLike.congr_fun h4 t).trans (K.symm_apply_apply t).symm
    rwa [h5] at h2
  have h2 : HasFDerivAt φ ((fderiv ℝ ψ 0).comp ((K.symm : H × D.ker →L[ℝ] T).comp
      (ContinuousLinearMap.inr ℝ H D.ker))) 0 := by
    refine HasFDerivAt.comp 0 (g := ψ) ?_ (HasFDerivAt.comp 0 (g := j) h1
      (ContinuousLinearMap.inr ℝ H D.ker).hasFDerivAt)
    rw [show j (0, 0) = 0 from hj0]
    exact hP.hasFDerivAt
  rw [(h2.congr_of_eventuallyEq hPφ).fderiv]
  change fderiv ℝ ψ 0 (K.symm (0, a)) = _
  congr 1
  rw [K.symm_apply_eq]
  exact Prod.ext a.2.symm (hπ a).symm

end IsSubsetParam

/-- The operator that maps the image of the projection `B` to that of the projection `A`. -/
def projectionComparison (A B : V →L[ℝ] V) : V →L[ℝ] V :=
  A.comp B + (.id ℝ V - A).comp (.id ℝ V - B)

theorem projectionComparison_self {A : V →L[ℝ] V} (hA : ∀ a, A (A a) = A a) :
    projectionComparison A A = .id ℝ V := ContinuousLinearMap.ext fun a => by
  simp [projectionComparison, hA]

theorem projectionComparison_apply {A B : V →L[ℝ] V} {a : V} (ha : B a = a) :
    projectionComparison A B a = A a := by simp [projectionComparison, ha]

theorem apply_projectionComparison {A B : V →L[ℝ] V} (hA : ∀ a, A (A a) = A a)
    (hB : ∀ a, B (B a) = B a) (a : V) :
    A (projectionComparison A B a) = projectionComparison A B (B a) := by
  simp [projectionComparison, hA, hB]

/-- The set of the points `(v, a, b)`, `v ∈ S`, with `a` and `b` in the image of `Q(v)`. -/
def totalSpace (S : Set V) (Q : V → V →L[ℝ] V) : Set (V × V × V) :=
  {p | p.1 ∈ S ∧ Q p.1 p.2.1 = p.2.1 ∧ Q p.1 p.2.2 = p.2.2}

namespace IsSubsetParam

variable {S : Set V} {x : V} {P : OpenPartialHomeomorph T S}

/-- **The total space of the sum of two copies of a vector bundle.** Let `S` have a smooth
parametrization near `x`, and let `Q(v)`, `v ∈ S`, be a smooth family of projections. The set of the
`(v, a, b)`, `v ∈ S`, `a` and `b` in the image of `Q(v)`, has a smooth parametrization near
`(x, 0, 0)`. -/
theorem exists_totalSpace [FiniteDimensional ℝ V] (hP : IsSubsetParam S x P) {Q : V → V →L[ℝ] V}
    (hQ : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ Q v) (hi : ∀ v ∈ S, ∀ a, Q v (Q v a) = Q v a) :
    ∃ P' : OpenPartialHomeomorph (T × fixedVectors (Q x) × fixedVectors (Q x)) (totalSpace S Q),
      IsSubsetParam (totalSpace S Q) (x, 0, 0) P' ∧
      ∀ t a b, fderiv ℝ (fun t => (P' t : V × V × V)) 0 (t, a, b) =
        (fderiv ℝ (fun t => (P t : V)) 0 t, (a : V), (b : V)) := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨l, hl, hlP⟩ := hP.exists_leftInverse
  let ψ : T → V := fun t => (P t : V)
  let B := Q x
  have hB : ∀ a, B (B a) = B a := hi x hP.mem
  let q := toFixedVectors B hB
  let i : fixedVectors B →L[ℝ] V := (fixedVectors B).subtypeL
  have hψ0 : ψ 0 = x := hP.apply_zero
  have hψc : Tendsto ψ (𝓝 0) (𝓝 x) := by
    have : Tendsto ψ (𝓝 0) (𝓝 (ψ 0)) := hP.contDiffAt.continuousAt.tendsto
    rwa [hψ0] at this
  have hl0 : l x = 0 := by
    have := hlP.self_of_nhds
    rwa [hP.apply_zero] at this
  let C : V → V →L[ℝ] V := fun v => projectionComparison (Q v) B
  have hCx : C x = .id ℝ V := projectionComparison_self hB
  have hC : ∀ v, ContDiffAt ℝ ∞ Q v → ContDiffAt ℝ ∞ C v := fun v hv =>
    (hv.clm_comp contDiffAt_const).add ((contDiffAt_const.sub hv).clm_comp contDiffAt_const)
  have hCi : ∀ᶠ v in 𝓝 x, (C v).IsInvertible := by
    refine (hC x hQ.self_of_nhds).continuousAt.eventually ?_
    rw [hCx]
    exact ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ V)
  let φ : T × fixedVectors B × fixedVectors B → V × V × V := fun p =>
    (ψ p.1, C (ψ p.1) p.2.1, C (ψ p.1) p.2.2)
  let L : V × V × V → T × fixedVectors B × fixedVectors B := fun p =>
    (l p.1, q ((C p.1).inverse p.2.1), q ((C p.1).inverse p.2.2))
  have hfst : Tendsto (Prod.fst : T × fixedVectors B × fixedVectors B → T) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  have hfst' : Tendsto (Prod.fst : V × V × V → V) (𝓝 (x, 0, 0)) (𝓝 x) :=
    continuous_fst.tendsto (x, 0, 0)
  have hφ : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ φ p := by
    filter_upwards [hfst.eventually hP.eventually_contDiffAt, (hψc.comp hfst).eventually hQ] with
      p h1 h2
    have h3 : ContDiffAt ℝ ∞ (fun p : T × fixedVectors B × fixedVectors B => ψ p.1) p :=
      ContDiffAt.comp p (g := ψ) h1 contDiffAt_fst
    have h4 : ContDiffAt ℝ ∞ (fun p : T × fixedVectors B × fixedVectors B => C (ψ p.1)) p :=
      ContDiffAt.comp p (g := C) (hC _ h2) h3
    exact h3.prodMk ((h4.clm_apply (i.contDiff.contDiffAt.comp p
      (contDiffAt_fst.comp p contDiffAt_snd))).prodMk (h4.clm_apply
        (i.contDiff.contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd))))
  have hL : ∀ᶠ p in 𝓝 (x, 0, 0), ContDiffAt ℝ ∞ L p := by
    filter_upwards [hfst'.eventually hl, hfst'.eventually hQ, hfst'.eventually hCi] with p h1 h2 h3
    have h4 : ContDiffAt ℝ ∞ (fun p : V × V × V => (C p.1).inverse) p :=
      ContDiffAt.comp p (g := fun A : V →L[ℝ] V => A.inverse) h3.contDiffAt_map_inverse
        ((hC _ h2).comp p contDiffAt_fst)
    exact (h1.comp p contDiffAt_fst).prodMk
      ((q.contDiff.contDiffAt.comp p (h4.clm_apply (contDiffAt_fst.comp p contDiffAt_snd))).prodMk
        (q.contDiff.contDiffAt.comp p (h4.clm_apply (contDiffAt_snd.comp p contDiffAt_snd))))
  have hinv : ∀ {A : V →L[ℝ] V}, A.IsInvertible → ∀ a, A.inverse (A a) = a ∧ A (A.inverse a) = a :=
    fun {A} hA a => ⟨hA.inverse_apply_self a, hA.self_apply_inverse a⟩
  have hCQ : ∀ v ∈ S, ∀ a, Q v (C v a) = C v (B a) := fun v hv =>
    apply_projectionComparison (hi v hv) hB
  obtain ⟨P', hP', hPφ⟩ := exists_isSubsetParam (S := totalSpace S Q) (x := (x, 0, 0)) (φ := φ)
    (l := L) ⟨hP.mem, map_zero _, map_zero _⟩ hφ hL
    (Prod.ext hψ0 (Prod.ext (map_zero (C (ψ 0))) (map_zero (C (ψ 0)))))
    (.of_forall fun p => ⟨(P p.1).2,
      (hCQ _ (P p.1).2 _).trans (congrArg (C (ψ p.1)) p.2.1.2),
      (hCQ _ (P p.1).2 _).trans (congrArg (C (ψ p.1)) p.2.2.2)⟩)
    (by
      filter_upwards [hfst.eventually hlP, (hψc.comp hfst).eventually hCi] with p h1 h2
      refine Prod.ext h1 (Prod.ext ?_ ?_)
      · exact (congrArg q (hinv h2 _).1).trans (toFixedVectors_coe B hB _)
      · exact (congrArg q (hinv h2 _).1).trans (toFixedVectors_coe B hB _))
    (by
      filter_upwards [hfst'.eventually (eventually_nhdsWithin_iff.1 (hP.eventually_right_inv hlP)),
        hfst'.eventually hCi] with p h1 h2 h3
      obtain ⟨t, -, h4, h5⟩ := h1 h3.1
      have h6 : ψ (l p.1) = p.1 := (congrArg ψ h5).trans h4
      have h7 : ∀ a, Q p.1 a = a → C p.1 (B ((C p.1).inverse a)) = a := fun a ha => by
        rw [← hCQ _ h3.1, (hinv h2 a).2, ha]
      refine Prod.ext h6 (Prod.ext ?_ ?_)
      · change C (ψ (l p.1)) (B ((C p.1).inverse p.2.1)) = _
        rw [h6, h7 _ h3.2.1]
      · change C (ψ (l p.1)) (B ((C p.1).inverse p.2.2)) = _
        rw [h6, h7 _ h3.2.2])
  refine ⟨P', hP', fun t a b => ?_⟩
  have h1 : HasFDerivAt (fun p : T × fixedVectors B × fixedVectors B => ψ p.1)
      ((fderiv ℝ ψ 0).comp (.fst ℝ T (fixedVectors B × fixedVectors B))) 0 :=
    HasFDerivAt.comp 0 (g := ψ) hP.hasFDerivAt hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : T × fixedVectors B × fixedVectors B => C (ψ p.1))
      (((fderiv ℝ C x).comp (fderiv ℝ ψ 0)).comp (.fst ℝ T (fixedVectors B × fixedVectors B)))
      0 := by
    refine HasFDerivAt.comp 0 (g := C) ?_ h1
    change HasFDerivAt C _ (ψ 0)
    rw [hψ0]
    exact ((hC x hQ.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.clm_apply (i.hasFDerivAt.comp 0 (hasFDerivAt_fst.comp 0 hasFDerivAt_snd))
  have h4 := h2.clm_apply (i.hasFDerivAt.comp 0 (hasFDerivAt_snd.comp 0 hasFDerivAt_snd))
  have h5 : HasFDerivAt φ _ 0 := h1.prodMk (h3.prodMk h4)
  rw [(h5.congr_of_eventuallyEq hPφ).fderiv]
  have h6 : C (ψ 0) = .id ℝ V := by rw [hψ0, hCx]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [h6, i]
  · simp [h6, i]

end IsSubsetParam

end TopComb.OddFunctionTubes
