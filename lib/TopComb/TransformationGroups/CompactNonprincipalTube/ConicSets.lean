module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Closed sets whose blow-ups are cones

Let `U` be an ultrafilter on `ℕ`. For a subset `Z` of a normed space, a sequence `x` of points and a
sequence `l` of factors the set `blowUp U Z x l` consists of the limits along `U` of the sequences
`lₙ (yₙ - xₙ)` with `yₙ ∈ Z`. The set `Z` is *conic* at the point `t` (`ConicAt`) if for `xₙ → t`
and `lₙ → ∞` each blow-up is a cone with some apex `p`: it is invariant under the maps
`w ↦ p + s (w - p)`, `s > 0`.

* `conicAt_iff_of_hasStrictFDerivAt_equiv`: the notion is invariant under local diffeomorphisms;
* `conicAt_iff_of_surjective`: `h⁻¹(Z)` is conic at `t` exactly if `Z` is conic at `h(t)`, for
  submersions `h`;
* `ConicAt.of_cone`: a closed set which is invariant under multiplication by positive numbers and
  under translation by the vectors of a subspace `F`, and which is conic at the points outside `F`,
  is conic at `0`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb.CompactNonprincipalTube

variable (U : Ultrafilter ℕ) {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The limits along `U` of the sequences `lₙ (yₙ - xₙ)` with `yₙ ∈ Z`. -/
def blowUp (Z : Set V) (x : ℕ → V) (l : ℕ → ℝ) : Set V :=
  {w | ∃ y : ℕ → V, (∀ᶠ n in U, y n ∈ Z) ∧ Tendsto (fun n => l n • (y n - x n)) U (𝓝 w)}

/-- All blow-ups of `Z` at `t` are cones, with arbitrary apex. -/
def ConicAt (Z : Set V) (t : V) : Prop :=
  ∀ (x : ℕ → V) (l : ℕ → ℝ), Tendsto x U (𝓝 t) → Tendsto l U atTop →
    ∃ p, ∀ w ∈ blowUp U Z x l, ∀ s : ℝ, 0 < s → p + s • (w - p) ∈ blowUp U Z x l

variable {U} {Z : Set V} {Z' : Set V'} {t : V} {x y : ℕ → V} {l : ℕ → ℝ} {w : V}

theorem tendsto_of_blowUp (hx : Tendsto x U (𝓝 t)) (hl : Tendsto l U atTop)
    (hy : Tendsto (fun n => l n • (y n - x n)) U (𝓝 w)) : Tendsto y U (𝓝 t) := by
  have h1 : Tendsto (fun n => (l n)⁻¹ • (l n • (y n - x n)) + x n) U (𝓝 ((0 : ℝ) • w + t)) :=
    ((tendsto_inv_atTop_zero.comp hl).smul hy).add hx
  rw [zero_smul, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  rw [inv_smul_smul₀ hn.ne', sub_add_cancel]

/-- Strictly differentiable maps act on the limits of `lₙ (yₙ - xₙ)` by their differential. -/
theorem tendsto_smul_sub_of_hasStrictFDerivAt {h : V → V'} {A : V →L[ℝ] V'}
    (hh : HasStrictFDerivAt h A t) (hx : Tendsto x U (𝓝 t)) (hl : Tendsto l U atTop)
    (hy : Tendsto (fun n => l n • (y n - x n)) U (𝓝 w)) :
    Tendsto (fun n => l n • (h (y n) - h (x n))) U (𝓝 (A w)) := by
  have hy' := tendsto_of_blowUp hx hl hy
  have h1 := hh.isLittleO.comp_tendsto (hy'.prodMk_nhds hx)
  have h2 : (fun n => l n • (h (y n) - h (x n) - A (y n - x n))) =o[(U : Filter ℕ)]
      fun n => l n • (y n - x n) := (Asymptotics.isBigO_refl l _).smul_isLittleO h1
  have h4 : Tendsto (fun n => l n • (h (y n) - h (x n) - A (y n - x n))) U (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp (h2.trans_isBigO (hy.isBigO_one ℝ))
  have h5 := h4.add ((A.continuous.tendsto w).comp hy)
  rw [zero_add] at h5
  refine h5.congr fun n => ?_
  simp only [Function.comp_apply, map_smul]
  rw [← smul_add, sub_add_cancel]

/-- The blow-ups of the preimage under a local diffeomorphism. -/
theorem mem_blowUp_iff_of_equiv [CompleteSpace V] {h : V → V'} {A : V ≃L[ℝ] V'}
    (hh : HasStrictFDerivAt h (A : V →L[ℝ] V') t) (hZ : ∀ᶠ z in 𝓝 t, z ∈ Z ↔ h z ∈ Z')
    (hx : Tendsto x U (𝓝 t)) (hl : Tendsto l U atTop) :
    w ∈ blowUp U Z x l ↔ A w ∈ blowUp U Z' (h ∘ x) l := by
  constructor
  · rintro ⟨y, hyZ, hy⟩
    refine ⟨h ∘ y, ?_, tendsto_smul_sub_of_hasStrictFDerivAt hh hx hl hy⟩
    filter_upwards [hyZ, (tendsto_of_blowUp hx hl hy).eventually hZ] with n h1 h2 using h2.mp h1
  · rintro ⟨y, hyZ, hy⟩
    have hx' : Tendsto (h ∘ x) U (𝓝 (h t)) := hh.continuousAt.tendsto.comp hx
    have hy' := tendsto_of_blowUp hx' hl hy
    set g := hh.localInverse h A t
    have hg : HasStrictFDerivAt g (A.symm : V' →L[ℝ] V) (h t) := hh.to_localInverse
    have hgt : Tendsto g (𝓝 (h t)) (𝓝 t) := hh.localInverse_tendsto
    refine ⟨g ∘ y, ?_, ?_⟩
    · filter_upwards [hyZ, (hgt.comp hy').eventually hZ,
        hy'.eventually hh.eventually_right_inverse] with n h1 h2 h3
      exact h2.mpr (by rwa [Function.comp_apply, h3])
    · have h1 := tendsto_smul_sub_of_hasStrictFDerivAt hg hx' hl hy
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
      refine h1.congr' ?_
      filter_upwards [hx.eventually hh.eventually_left_inverse] with n h2
      rw [Function.comp_apply, Function.comp_apply, show g (h (x n)) = x n from h2]

theorem ConicAt.of_equiv [CompleteSpace V] {h : V → V'} {A : V ≃L[ℝ] V'}
    (hh : HasStrictFDerivAt h (A : V →L[ℝ] V') t) (hZ : ∀ᶠ z in 𝓝 t, z ∈ Z ↔ h z ∈ Z')
    (hc : ConicAt U Z' (h t)) : ConicAt U Z t := by
  intro x l hx hl
  obtain ⟨p, hp⟩ := hc (h ∘ x) l (hh.continuousAt.tendsto.comp hx) hl
  refine ⟨A.symm p, fun w hw s hs => ?_⟩
  rw [mem_blowUp_iff_of_equiv hh hZ hx hl] at hw ⊢
  simpa using hp _ hw s hs

/-- **Conic sets are preserved by local diffeomorphisms.** -/
theorem conicAt_iff_of_hasStrictFDerivAt_equiv [CompleteSpace V] [CompleteSpace V'] {h : V → V'}
    {A : V ≃L[ℝ] V'} (hh : HasStrictFDerivAt h (A : V →L[ℝ] V') t)
    (hZ : ∀ᶠ z in 𝓝 t, z ∈ Z ↔ h z ∈ Z') : ConicAt U Z t ↔ ConicAt U Z' (h t) := by
  refine ⟨fun hc => ?_, .of_equiv hh hZ⟩
  refine .of_equiv (Z' := Z) (h := hh.localInverse h A t) (A := A.symm) hh.to_localInverse ?_
    (by rwa [hh.localInverse_apply_image])
  filter_upwards [hh.eventually_right_inverse, hh.localInverse_tendsto.eventually hZ] with z h1 h2
  rw [h2, h1]

theorem mem_blowUp_prod_univ {x : ℕ → V × V'} {w : V × V'} (hl : Tendsto l U atTop) :
    w ∈ blowUp U (Z ×ˢ (univ : Set V')) x l ↔ w.1 ∈ blowUp U Z (fun n => (x n).1) l := by
  constructor
  · rintro ⟨y, hyZ, hy⟩
    exact ⟨fun n => (y n).1, hyZ.mono fun n hn => hn.1, (continuous_fst.tendsto w).comp hy⟩
  · rintro ⟨y, hyZ, hy⟩
    refine ⟨fun n => (y n, (x n).2 + (l n)⁻¹ • w.2), hyZ.mono fun n hn => ⟨hn, mem_univ _⟩, ?_⟩
    refine (hy.prodMk_nhds (tendsto_const_nhds (x := w.2))).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    refine Prod.ext rfl ?_
    change w.2 = l n • ((x n).2 + (l n)⁻¹ • w.2 - (x n).2)
    rw [add_sub_cancel_left, smul_inv_smul₀ hn.ne']

theorem conicAt_prod_univ {t : V × V'} :
    ConicAt U (Z ×ˢ (univ : Set V')) t ↔ ConicAt U Z t.1 := by
  constructor
  · intro h x l hx hl
    obtain ⟨p, hp⟩ := h (fun n => (x n, t.2)) l (hx.prodMk_nhds tendsto_const_nhds) hl
    refine ⟨p.1, fun w hw s hs => ?_⟩
    have h1 := hp (w, 0) ((mem_blowUp_prod_univ hl).mpr hw) s hs
    exact (mem_blowUp_prod_univ hl).mp h1
  · intro h x l hx hl
    obtain ⟨p, hp⟩ := h (fun n => (x n).1) l ((continuous_fst.tendsto t).comp hx) hl
    refine ⟨(p, 0), fun w hw s hs => ?_⟩
    rw [mem_blowUp_prod_univ hl] at hw ⊢
    exact hp _ hw s hs

/-- **Conic sets and submersions.** If near `t` the set `Z` is the preimage of `Z'` under a map with
surjective strict differential at `t`, then `Z` is conic at `t` exactly if `Z'` is conic at the
image. -/
theorem conicAt_iff_of_surjective [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {h : V → V'}
    {A : V →L[ℝ] V'} (hh : HasStrictFDerivAt h A t) (hA : Function.Surjective A)
    (hZ : ∀ᶠ z in 𝓝 t, z ∈ Z ↔ h z ∈ Z') : ConicAt U Z t ↔ ConicAt U Z' (h t) := by
  have := FiniteDimensional.completeSpace ℝ V
  have := FiniteDimensional.completeSpace ℝ V'
  obtain ⟨P, hP⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  have hr : P.range = ⊤ := LinearMap.range_eq_top.mpr fun k => ⟨k, hP k⟩
  let e := ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl A P (LinearMap.range_eq_top.mpr hA) hr
    (LinearMap.isCompl_of_proj hP)
  have he : (e : V →L[ℝ] V' × A.ker) = A.prod P := rfl
  have h1 : HasStrictFDerivAt (fun z => (h z, P z)) (e : V →L[ℝ] V' × A.ker) t := by
    rw [he]
    exact hh.prodMk P.hasStrictFDerivAt
  have := FiniteDimensional.completeSpace ℝ (V' × A.ker)
  rw [conicAt_iff_of_hasStrictFDerivAt_equiv (Z' := Z' ×ˢ univ) h1 (by simpa using hZ),
    conicAt_prod_univ]

/-! ### Cones -/

section Cone

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- **Closed cones.** Let the closed set `Z` be invariant under multiplication by positive numbers
and under translation by the vectors of the subspace `F`. If `Z` is conic at all points outside
`F`, it is conic at `0`. -/
theorem ConicAt.of_cone {Z : Set S} (hcl : IsClosed Z) (hZ : ∀ s : ℝ, 0 < s → ∀ z ∈ Z, s • z ∈ Z)
    (F : Submodule ℝ S) (hF : ∀ a ∈ F, ∀ z ∈ Z, z + a ∈ Z) (hc : ∀ v ∉ F, ConicAt U Z v) :
    ConicAt U Z 0 := by
  intro x l _ hl
  let b : ℕ → S := fun n => x n - F.starProjection (x n)
  have hb : ∀ n, b n ∈ Fᗮ := fun n => F.sub_starProjection_mem_orthogonal (x n)
  have hF' : ∀ a ∈ F, ∀ z ∈ Z, z - a ∈ Z := fun a ha z hz => by
    rw [sub_eq_add_neg]
    exact hF _ (F.neg_mem ha) z hz
  have h1 : blowUp U Z x l = blowUp U Z b l := by
    ext w
    constructor
    · rintro ⟨y, hyZ, hy⟩
      refine ⟨fun n => y n - F.starProjection (x n),
        hyZ.mono fun n hn => hF' _ (F.starProjection_apply_mem _) _ hn, hy.congr fun n => ?_⟩
      rw [sub_sub_sub_cancel_right]
    · rintro ⟨y, hyZ, hy⟩
      refine ⟨fun n => y n + F.starProjection (x n),
        hyZ.mono fun n hn => hF _ (F.starProjection_apply_mem _) _ hn, hy.congr fun n => ?_⟩
      congr 1
      simp only [b]
      abel
  rw [h1]
  have hl0 := hl.eventually_gt_atTop 0
  by_cases hbd : ∃ C, ∀ᶠ n in U, ‖l n • b n‖ ≤ C
  · -- the points stay near the apex
    obtain ⟨C, hC⟩ := hbd
    obtain ⟨q, -, hq⟩ := (isCompact_closedBall (0 : S) C).ultrafilter_le_nhds
      (U.map fun n => l n • b n) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        filter_upwards [hC] with n hn using mem_closedBall_zero_iff.mpr hn)
    have hq' : Tendsto (fun n => l n • b n) U (𝓝 q) := hq
    have h2 : blowUp U Z b l = {w | w + q ∈ Z} := by
      ext w
      constructor
      · rintro ⟨y, hyZ, hy⟩
        refine hcl.mem_of_tendsto (hy.add hq') ?_
        filter_upwards [hyZ, hl0] with n h3 h4
        rw [← smul_add, sub_add_cancel]
        exact hZ _ h4 _ h3
      · intro hw
        refine ⟨fun n => (l n)⁻¹ • (w + q),
          hl0.mono fun n hn => hZ _ (inv_pos.mpr hn) _ hw, ?_⟩
        have h3 := (tendsto_const_nhds (x := w + q) (f := (U : Filter ℕ))).sub hq'
        rw [add_sub_cancel_right] at h3
        refine h3.congr' ?_
        filter_upwards [hl0] with n hn
        rw [smul_sub (l n) _ (b n), smul_inv_smul₀ hn.ne']
    refine ⟨-q, fun w hw s hs => ?_⟩
    rw [h2] at hw ⊢
    change -q + s • (w - -q) + q ∈ Z
    rw [sub_neg_eq_add, neg_add_eq_sub, sub_add_cancel]
    exact hZ s hs _ hw
  · -- the points are far from the apex, compared with `1 / l`
    push Not at hbd
    have hbd' : ∀ C, ∀ᶠ n in U, C < ‖l n • b n‖ := hbd
    have hr : Tendsto (fun n => l n * ‖b n‖) U atTop := by
      rw [tendsto_atTop]
      intro C
      filter_upwards [hbd' C, hl0] with n h2 h3
      rw [norm_smul, Real.norm_of_nonneg h3.le] at h2
      exact h2.le
    have hb0 : ∀ᶠ n in U, 0 < ‖b n‖ := by
      filter_upwards [hbd' 0] with n hn
      refine norm_pos_iff.mpr fun h0 => ?_
      rw [h0, smul_zero, norm_zero] at hn
      exact lt_irrefl _ hn
    let u : ℕ → S := fun n => ‖b n‖⁻¹ • b n
    have hu1 : ∀ᶠ n in U, u n ∈ Metric.sphere (0 : S) 1 := by
      filter_upwards [hb0] with n hn
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨v, hv, hv'⟩ := (isCompact_sphere (0 : S) 1).ultrafilter_le_nhds (U.map u) (by
      rwa [Ultrafilter.coe_map, le_principal_iff, mem_map])
    have huv : Tendsto u U (𝓝 v) := hv'
    have hvF : v ∉ F := by
      intro h2
      have h3 : v ∈ Fᗮ := F.isClosed_orthogonal.mem_of_tendsto huv
        (Eventually.of_forall fun n => Fᗮ.smul_mem _ (hb n))
      have h4 : v = 0 := inner_self_eq_zero.mp (F.inner_right_of_mem_orthogonal h2 h3)
      rw [mem_sphere_zero_iff_norm, h4, norm_zero] at hv
      exact zero_ne_one hv
    have h2 : blowUp U Z b l = blowUp U Z u (fun n => l n * ‖b n‖) := by
      ext w
      constructor
      · rintro ⟨y, hyZ, hy⟩
        refine ⟨fun n => ‖b n‖⁻¹ • y n, ?_, hy.congr' ?_⟩
        · filter_upwards [hyZ, hb0] with n h3 h4 using hZ _ (inv_pos.mpr h4) _ h3
        · filter_upwards [hb0] with n hn
          rw [← smul_sub, smul_smul, mul_inv_cancel_right₀ hn.ne']
      · rintro ⟨y, hyZ, hy⟩
        refine ⟨fun n => ‖b n‖ • y n, ?_, hy.congr' ?_⟩
        · filter_upwards [hyZ, hb0] with n h3 h4 using hZ _ h4 _ h3
        · filter_upwards [hb0] with n hn
          rw [mul_smul, smul_sub, smul_inv_smul₀ hn.ne']
    rw [h2]
    exact hc v hvF u _ huv hr

end Cone

end TopComb.CompactNonprincipalTube
