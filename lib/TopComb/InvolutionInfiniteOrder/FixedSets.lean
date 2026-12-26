module

public import TopComb.TransformationGroups.BrieskornPages.BrieskornPage
public import TopComb.TransformationGroups.ComplementaryDimensionSectionContractible
public import TopComb.TransformationGroups.InvolutionOrder.FillingTheorem
public import TopComb.TransformationGroups.InvolutionOrder.OddFunction

@[expose] public section

/-!
# The rational homology of the fixed set of an involution with a conical end

Let `h : S → Sⁿ` be a bijection and `J` a smooth involution of `ℝⁿ⁺¹` with `J(r h(s)) = r h(T s)`
for large `r`. Then the fixed set `F` of `J` is a cone outside a ball, so that the intersection of
`F` with a ball is a deformation retract of `F`. By the theorem of P. A. Smith the singular homology
of `F` with rational coefficients vanishes in positive degrees
(`TopComb.InvolutionInfiniteOrder.subsingleton_homology_fixed`). If the fixed set of `T` has
dimension `d`, then `F` has dimension `d + 1`
(`TopComb.InvolutionInfiniteOrder.finrank_fixedSpace_eq_of_end`).
-/

noncomputable section

open Set Filter Topology Metric Module unitInterval TauCeti

open scoped Manifold ContDiff

namespace TopComb.InvolutionInfiniteOrder

variable {n : ℕ} {S : Type} {h : S ≃ USph n} {T : S → S} {J : Euc (n + 1) → Euc (n + 1)} {R : ℝ}

/-- The fixed set of a map with a conical end contains, with a point outside a ball, the segment to
the boundary of the ball. -/
theorem apply_smul_eq_of_cone
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1)))
    {z : Euc (n + 1)} (hz : J z = z) (hz0 : 0 < ‖z‖) (hzR : R < ‖z‖) {c : ℝ}
    (hc : R < c * ‖z‖) : J (c • z) = c • z := by
  obtain ⟨s, hs⟩ := exists_eq_norm_smul h hz0
  have h1 : (h (T s) : Euc (n + 1)) = h s := by
    have h2 := hJT s _ hzR
    rw [← hs, hz] at h2
    nth_rewrite 1 [hs] at h2
    exact (smul_right_injective _ hz0.ne' h2).symm
  rw [hs, smul_smul, hJT s _ hc, h1]

/-- **The fixed set of a smooth involution of `ℝⁿ⁺¹` with a conical end** has no rational homology
in positive degrees: if `J(r h(s)) = r h(T s)` for all `r > R`, then `H_j(F; ℚ) = 0` for `j > 0` and
`F = {x | J x = x}`. -/
theorem subsingleton_homology_fixed (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) {j : ℕ}
    (hj : 0 < j) :
    Subsingleton (((singularChains ℚ).obj (TopCat.of {x | J x = x})).homology j) := by
  let ρ := max R 0 + 1
  have hρ : 0 < ρ := by positivity
  have hρR : R < ρ := (le_max_left R 0).trans_lt (lt_add_one _)
  let a : Euc (n + 1) → ℝ := fun z => ρ / max ρ ‖z‖
  have hm : ∀ z : Euc (n + 1), 0 < max ρ ‖z‖ := fun z => lt_max_of_lt_left hρ
  have ha : Continuous a := continuous_const.div (by fun_prop) fun z => (hm z).ne'
  have ha0 : ∀ z, 0 < a z := fun z => div_pos hρ (hm z)
  have ha1 : ∀ z : Euc (n + 1), ‖z‖ ≤ ρ → a z = 1 := fun z hz => by
    simp only [a, max_eq_left hz]
    exact div_self hρ.ne'
  have ha2 : ∀ z : Euc (n + 1), ρ < ‖z‖ → a z * ‖z‖ = ρ ∧ a z ≤ 1 := fun z hz => by
    have h0 : 0 < ‖z‖ := hρ.trans hz
    simp only [a, max_eq_right hz.le]
    exact ⟨div_mul_cancel₀ _ h0.ne', (div_le_one h0).2 hz.le⟩
  have hball : ∀ z, a z • z ∈ closedBall (0 : Euc (n + 1)) ρ := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha0 z).le]
    rcases le_or_gt ‖z‖ ρ with hz | hz
    · rwa [ha1 z hz, one_mul]
    · exact (ha2 z hz).1.le
  -- the homotopy
  have hfix : ∀ (t : I) (z), J z = z →
      J ((1 - (t : ℝ) + t * a z) • z) = (1 - (t : ℝ) + t * a z) • z := fun t z hz => by
    rcases le_or_gt ‖z‖ ρ with h1 | h1
    · rw [ha1 z h1, mul_one, sub_add_cancel, one_smul, hz]
    · have h0 : 0 < ‖z‖ := hρ.trans h1
      obtain ⟨h2, h3⟩ := ha2 z h1
      have h4 : a z ≤ 1 - (t : ℝ) + t * a z := by
        nlinarith [t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 h3)]
      refine apply_smul_eq_of_cone hJT hz h0 (hρR.trans h1) ?_
      calc R < ρ := hρR
        _ = a z * ‖z‖ := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 h0.le
  let F : Set (Euc (n + 1)) := {x | J x = x}
  have hFc : IsClosed F := isClosed_eq hJ.continuous continuous_id
  let Z := {z : F // (z : Euc (n + 1)) ∈ closedBall (0 : Euc (n + 1)) ρ}
  have : CompactSpace Z := by
    have h1 : IsCompact ((Subtype.val : F → Euc (n + 1)) ⁻¹' closedBall 0 ρ) :=
      hFc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.1 h1
  let i : C(Z, F) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(F, Z) := ⟨fun z => ⟨⟨a z • (z : Euc (n + 1)), by
    have h1 := hfix 1 z z.2
    simp only [Icc.coe_one, sub_self, zero_add, one_mul] at h1
    exact h1⟩, hball z⟩, by fun_prop⟩
  have hri : ∀ z, r (i z) = z := fun z => by
    refine Subtype.ext (Subtype.ext ?_)
    change a z.1 • (z.1 : Euc (n + 1)) = _
    rw [ha1 _ (mem_closedBall_zero_iff.1 z.2), one_smul]
  let H : (ContinuousMap.id F).Homotopy (i.comp r) :=
    { toFun := fun q => ⟨(1 - (q.1 : ℝ) + q.1 * a q.2) • (q.2 : Euc (n + 1)),
        hfix q.1 q.2 q.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by
        change (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * a x) • (x : Euc (n + 1)) = a x • x
        simp) }
  have hZ := subsingleton_cohomology_retract_fixed hJ hi i r hri hj
  have hb := Cech.bijective_cohomologyMap_of_homotopyInverse (ModuleCat.of ℚ ℚ) j i r H hri
    rfl rfl (empty_subset _)
  have hF : Subsingleton (FieldCohomology ℚ j F) := hb.1.subsingleton
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
  have hF' : Subsingleton (Cech.cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)) :=
    Cech.subsingleton_cohomology_succ_of_homeomorph (Homeomorph.refl F)
      (ULift.moduleEquiv : ULift.{0} ℚ ≃ₗ[ℚ] ℚ) hF
  exact (isENR_fixed_euclidean hJ hi).subsingleton_singularHomology_of_cohomology ℚ (m + 1)

/-- **The dimension of the fixed set of an involution of `ℝⁿ⁺¹`** with the end `T`: it is `d + 1` at
all points if the fixed set of `T` has dimension `d` at one point. -/
theorem finrank_fixedSpace_eq_of_end [TopologicalSpace S] [ChartedSpace (Euc n) S]
    (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (hT : ContMDiff (𝓡 n) (𝓡 n) ∞ T)
    (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) {x : S}
    (hx : T x = x) {d : ℕ} {b : Fin d → TangentSpace (𝓡 n) x} (hb : IsFixedFrame (𝓡 n) T x b)
    {z : Euc (n + 1)} (hz : J z = z) : finrank ℝ (fixedSpace J z) = d + 1 := by
  refine (finrank_fixedSpace_le_of_end h hT hJ hi hJT hx hb hz).antisymm ?_
  let r := max R 0 + 1
  have hr : 0 < r := by positivity
  have hrR : R < r := (le_max_left R 0).trans_lt (lt_add_one _)
  -- the map `ψ(s) = r h(s)`
  let ψ : S → Euc (n + 1) := fun s => r • (h s : Euc (n + 1))
  have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ∞ ψ :=
    ((contDiff_const_smul r).contMDiff (n := ∞)).comp
      ((contMDiff_coe_sphere (n := n)).comp h.contMDiff)
  have hy : J (ψ x) = ψ x := (hJT x r hrR).trans (by rw [hx])
  rw [finrank_fixedSpace_eq hJ hi (isPreconnected_fixed_euclidean hi hJ.continuous) hy hz]
  have : Nonempty S := ⟨x⟩
  obtain ⟨p, hp, hps, -⟩ := exists_cone_projection h
  have hy0 : ψ x ≠ 0 := norm_pos_iff.1 (by
    change 0 < ‖r • (h x : Euc (n + 1))‖
    rwa [norm_smul_usph hr.le])
  let D : Euc n →L[ℝ] Euc (n + 1) := mfderiv (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ψ x
  let P : Euc (n + 1) →L[ℝ] Euc n := mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡 n) p (ψ x)
  have hψd := (hψ x).mdifferentiableAt (by simp)
  have hpd := (hps _ hy0).mdifferentiableAt (by simp)
  have hPD : ∀ v, P (D v) = v := fun v => by
    have h1 : p ∘ ψ = id := funext fun s => hp s r hr
    have h2 := mfderiv_comp_apply x hpd hψd v
    rw [h1, mfderiv_id] at h2
    exact h2.symm
  -- the direction of the cone
  have hl : HasDerivAt (fun t : ℝ => t • ψ x) (ψ x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (ψ x)
  have hJy : fderiv ℝ J (ψ x) (ψ x) = ψ x := by
    have h1 : HasDerivAt (J ∘ fun t : ℝ => t • ψ x) (fderiv ℝ J (ψ x) (ψ x)) 1 := by
      refine HasFDerivAt.comp_hasDerivAt 1 ?_ hl
      rw [one_smul]
      exact (hJ.differentiable (by simp) _).hasFDerivAt
    refine h1.unique (hl.congr_of_eventuallyEq ?_)
    have h2 : ∀ᶠ t : ℝ in 𝓝 1, R < t * r :=
      (isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds
        (by simpa using hrR)
    filter_upwards [h2] with t ht
    change J (t • r • (h x : Euc (n + 1))) = t • r • (h x : Euc (n + 1))
    rw [smul_smul, hJT x _ ht, hx]
  have hPy : P (ψ x) = 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ fun t : ℝ => t • ψ x) 1
        (P.comp (ContinuousLinearMap.toSpanSingleton ℝ (ψ x))) := by
      refine HasMFDerivAt.comp 1 ?_ hl.hasFDerivAt.hasMFDerivAt
      rw [one_smul]
      exact hpd.hasMFDerivAt
    have h2 : (p ∘ fun t : ℝ => t • ψ x) =ᶠ[𝓝 1] fun _ => x := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds
        (one_pos : (0 : ℝ) < 1)] with t ht
      change p (t • r • (h x : Euc (n + 1))) = x
      rw [smul_smul, hp x _ (mul_pos (show 0 < t from ht) hr)]
    have h3 := hasMFDerivAt_unique h1 ((hasMFDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq h2)
    have h4 : P ((1 : ℝ) • ψ x) = 0 := DFunLike.congr_fun h3 (1 : ℝ)
    rwa [one_smul] at h4
  have hJD : ∀ v : Euc n, (mfderiv (𝓡 n) (𝓡 n) T x v : Euc n) = v →
      fderiv ℝ J (ψ x) (D v) = D v := fun v hv => by
    have h1 : J ∘ ψ = ψ ∘ T := funext fun s => hJT s r hrR
    have h2 := mfderiv_comp_apply x (hJ.contMDiff.mdifferentiable (by simp) (ψ x)) hψd v
    have h3 := mfderiv_comp_apply x ((hψ (T x)).mdifferentiableAt (by simp))
      (hT.mdifferentiable (by simp) x) v
    rw [h1, mfderiv_eq_fderiv] at h2
    have h4 : (mfderiv (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ψ (T x) : Euc n →L[ℝ] Euc (n + 1)) = D := by
      rw [hx]
    refine (h2.symm.trans h3).trans ?_
    exact (DFunLike.congr_fun h4 _).trans (congrArg D hv)
  let W := fixedSpace J (ψ x)
  let q : W →ₗ[ℝ] Euc n := (P : Euc (n + 1) →ₗ[ℝ] Euc n).domRestrict W
  have hq := q.finrank_range_add_finrank_ker
  have hrange : d ≤ finrank ℝ q.range := by
    have h1 : LinearIndependent ℝ (M := Euc n) b := hb.1
    have h2 : Submodule.span ℝ (range b) ≤ q.range := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨D (b i), hJD _ ((hb.2 _).1 (Submodule.subset_span ⟨i, rfl⟩))⟩, hPD _⟩
    calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      _ = finrank ℝ (Submodule.span ℝ (range b) : Submodule ℝ (Euc n)) :=
        (finrank_span_eq_card h1).symm
      _ ≤ _ := Submodule.finrank_mono h2
  have hker : 1 ≤ finrank ℝ q.ker := by
    have : Nontrivial q.ker :=
      ⟨⟨⟨⟨ψ x, hJy⟩, hPy⟩, 0, fun h0 => hy0 (congrArg (fun w : q.ker => (w : W).1) h0)⟩⟩
    exact finrank_pos
  change d + 1 ≤ finrank ℝ W
  omega

end TopComb.InvolutionInfiniteOrder
