module

public import TopComb.FixedSetClosing.FixedManifolds
public import TopComb.BaseBordism.ThomHomology
public import TopComb.FramedManifolds.AcyclicFibre
public import TopComb.InvolutionInfiniteOrder.FibreClasses
public import TopComb.InvolutionInfiniteOrder.FixedSets
public import TopComb.TransformationGroups.HomotopySphereInvolutions.ZeroCriterion

@[expose] public section

/-!
# The fixed set of an involution of Euclidean space with a conical end

Let `T` be a smooth involution of a homotopy sphere and `J` a smooth involution of `ℝⁿ⁺¹` which is
the cone of `T` outside a ball. The fixed set `F` of `J` is an acyclic manifold with a cylindrical
end over the fixed set of `T` (`TopComb.FixedSetClosing.exists_isCylinderEnd_fixed`).
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open TopComb.FramedManifolds TopComb.InvolutionInfiniteOrder TopComb.BaseBordism

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {n d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]

/-- A smooth involution of `ℝⁿ⁺¹` with the end `T` has a fixed set of dimension `d + 1`, if the
fixed set of `T` has dimension `d`. -/
theorem exists_isFixedFrame_of_end {A : SmoothInvolution n d M} (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n)
    {J : Euc (n + 1) → Euc (n + 1)} {R : ℝ} (hJ : ContDiff ℝ ∞ J) (hi : Involutive J)
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (A s) : Euc (n + 1)))
    {z : Euc (n + 1)} (hz : J z = z) :
    ∃ b : Fin (d + 1) → TangentSpace (𝓡 (n + 1)) z, IsFixedFrame (𝓡 (n + 1)) J z b := by
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  obtain ⟨b, hb⟩ := A.fixedOrientation.exists_positive hx
  have h1 := finrank_fixedSpace_eq_of_end h A.contMDiff hJ hi hJT hx hb.isFixedFrame hz
  obtain ⟨m, c, hc⟩ := exists_isFixedFrame 𝓘(ℝ, Euc (n + 1)) J z
  have h2 : Submodule.span ℝ (range c) = (fixedSpace J z : Submodule ℝ (Euc (n + 1))) := by
    ext v
    refine (hc.2 v).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  have h3 := finrank_span_eq_card (R := ℝ) (M := Euc (n + 1)) hc.1
  rw [Fintype.card_fin] at h3
  obtain rfl : m = d + 1 := h3.symm.trans
    ((congrArg (fun W : Submodule ℝ (Euc (n + 1)) ↦ finrank ℝ W) h2).trans h1)
  exact ⟨c, hc⟩

/-- **The filling of the fixed set.** The fixed set `F` of an involution of `ℝⁿ⁺¹` with the end `A`
is a connected oriented manifold, whose cohomology with coefficients in `ℤ/2`, `ℚ` and `ℝ` vanishes
in positive degrees, and which has a cylindrical end over the fixed set of `A`. -/
theorem exists_isCylinderEnd_fixed (A : SmoothInvolution n d M) [ChartedSpace (Euc d) {x | A x = x}]
    [IsManifold (𝓡 d) ∞ {x | A x = x}]
    (hA : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | A x = x} → M))
    (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {J : Euc (n + 1) → Euc (n + 1)} {R : ℝ} (hJ : ContDiff ℝ ∞ J)
    (hi : Involutive J)
    (hJT : ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (A s) : Euc (n + 1))) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (Euc (d + 1)) F) (_ : T2Space F)
      (_ : IsManifold (𝓡 (d + 1)) ∞ F) (_ : PathConnectedSpace F) (c : ℝ × {x | A x = x} → F)
      (H : F → ℝ), IsCylinderEnd d (Euc (d + 1)) c H ∧
      Nonempty (HomologicalOrientation F (Euc (d + 1)) (d + 1)) ∧
      ∀ q, 0 < q → Subsingleton (AbsH (ZMod 2) F q) ∧ Subsingleton (AbsH ℚ F q) ∧
        Subsingleton (AbsH ℝ F q) := by
  obtain ⟨i1, i2, hF⟩ := exists_fixedStructure hi hJ.contMDiff
    fun z hz ↦ exists_isFixedFrame_of_end h hJ hi hJT hz
  have := connectedSpace_fixed_euclidean hi hJ.continuous
  have : LocallyPathConnectedSpace {x | J x = x} :=
    ChartedSpace.locallyPathConnectedSpace (Euc (d + 1)) {x | J x = x}
  have hpc : PathConnectedSpace {x | J x = x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcl : IsClosed {x | J x = x} := isClosed_eq hJ.continuous continuous_id
  have : LocallyCompactSpace {x | J x = x} := hcl.locallyCompactSpace
  have hsm : ∀ q, 0 < q → Subsingleton (Cech.cohomology PUnit.{1} {x | J x = x} ∅
      (Smith.fieldCoeff.{0, 0} (ZMod 2)) q) := fun q hq ↦
    Smith.subsingleton_of_rankENat_eq_zero
      ((isModCohomologyDisk_fixed (N := n + 1) hi hJ.continuous q).trans (by simp [hq.ne']))
  let a := Real.log (max R 0 + 1)
  have ha : ∀ t : ℝ, R < Real.exp (a + Real.exp t) := fun t ↦ by
    have h1 : R < Real.exp a := by
      rw [Real.exp_log (by positivity)]
      exact (le_max_left R 0).trans_lt (lt_add_one _)
    exact h1.trans (Real.exp_lt_exp.2 (lt_add_of_pos_right _ (Real.exp_pos t)))
  let G : ℝ × M → Euc (n + 1) := fun p ↦ expPolar n (h p.2, a + Real.exp p.1)
  have hG : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ G := fun p ↦ by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (Prod.map (fun t ↦ a + Real.exp t) h) p :=
      ((isLocalDiffeomorph_add_exp a).prodMap h.isLocalDiffeomorph) p
    have h2 := h1.comp
      (hg := (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 n) ℝ (USph n) ∞).isLocalDiffeomorph _)
    exact h2.comp (hg := isLocalDiffeomorph_expPolar _)
  have hGJ : ∀ p : ℝ × {x | A x = x}, J (G (p.1, p.2)) = G (p.1, p.2) := fun p ↦ by
    refine (hJT p.2 _ (ha p.1)).trans ?_
    rw [show A p.2 = p.2 from p.2.2]
    rfl
  let c : ℝ × {x | A x = x} → {x | J x = x} := fun p ↦ ⟨G (p.1, p.2), hGJ p⟩
  have hnorm : ∀ p, ‖(c p : Euc (n + 1))‖ = Real.exp (a + Real.exp p.1) := fun p ↦ norm_expPolar _
  let L : ℝ → ℝ := fun r ↦ Real.log (max (Real.log (max r (Real.exp a)) - a) (Real.exp (-3)))
  have hL0 : ∀ r, Real.exp a ≤ max r (Real.exp a) := fun r ↦ le_max_right _ _
  have hL : Continuous L := by
    refine Continuous.log ?_ fun r ↦ (lt_max_of_lt_right (Real.exp_pos _)).ne'
    refine Continuous.max (Continuous.sub (Continuous.log (by fun_prop) fun r ↦ ?_)
      continuous_const) continuous_const
    exact ((Real.exp_pos a).trans_le (hL0 r)).ne'
  have hLe : ∀ t, L (Real.exp (a + Real.exp t)) = max t (-3) := fun t ↦ by
    simp only [L]
    rw [max_eq_left (Real.exp_le_exp.2 (le_add_of_nonneg_right (Real.exp_pos t).le)), Real.log_exp,
      add_sub_cancel_left, ← Real.exp_monotone.map_max, Real.log_exp]
  refine ⟨{x | J x = x}, inferInstance, i1, inferInstance, i2, hpc, c,
    fun x ↦ L ‖(x : Euc (n + 1))‖,
    ⟨fun p ↦ ?_, fun p q hpq ↦ ?_, by fun_prop, fun p ↦ ?_, fun x hx ↦ ?_, fun r ↦ ?_⟩,
    ?_, fun q hq ↦ ⟨?_, ?_, ?_⟩⟩
  · have hval : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (Prod.map (id : ℝ → ℝ) (Subtype.val : {x | A x = x} → M)) :=
      contMDiff_id.prodMap hA.contMDiff
    refine isLocalDiffeomorphAt_restrict (K := Euc (n + 1)) (by simp [add_comm]) hval ?_ hF (hG _)
      (.of_forall fun p ↦ rfl)
    rw [mfderiv_prodMap mdifferentiableAt_id (hA.contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
    rw [mfderiv_id]
    exact injective_id.prodMap (TopComb.MiddleDimension.injective_mfderiv_level hA p.2)
  · have h1 := injective_expPolar (congrArg Subtype.val hpq)
    have h2 := (Prod.ext_iff.1 h1)
    refine Prod.ext (Real.exp_injective (add_left_cancel h2.2)) (Subtype.ext (h.injective h2.1))
  · rw [hnorm, hLe]
  · have hx1 : Real.exp a < ‖(x : Euc (n + 1))‖ := by
      by_contra h1
      refine hx.ne' ?_
      simp only [L]
      rw [max_eq_right (not_lt.1 h1), Real.log_exp, sub_self, max_eq_right (Real.exp_pos _).le,
        Real.log_exp]
    have hx0 : 0 < ‖(x : Euc (n + 1))‖ := (Real.exp_pos a).trans hx1
    have hx2 : 0 < Real.log ‖(x : Euc (n + 1))‖ - a :=
      sub_pos.2 ((Real.lt_log_iff_exp_lt hx0).2 hx1)
    obtain ⟨s, hs⟩ := exists_eq_norm_smul h.toEquiv hx0
    have hR : R < ‖(x : Euc (n + 1))‖ := by
      refine lt_trans ?_ hx1
      rw [Real.exp_log (by positivity)]
      exact (le_max_left R 0).trans_lt (lt_add_one _)
    have hsA : A s = s := by
      have h2 := hJT s _ hR
      rw [show ‖(x : Euc (n + 1))‖ • (h s : Euc (n + 1)) = x from hs.symm, x.2] at h2
      nth_rewrite 1 [hs] at h2
      exact h.injective (Subtype.ext (smul_right_injective _ hx0.ne' h2)).symm
    refine ⟨(Real.log (Real.log ‖(x : Euc (n + 1))‖ - a), ⟨s, hsA⟩), Subtype.ext ?_⟩
    change Real.exp (a + Real.exp (Real.log (Real.log ‖(x : Euc (n + 1))‖ - a))) •
      (h s : Euc (n + 1)) = x
    rw [Real.exp_log hx2, add_sub_cancel, Real.exp_log hx0]
    exact hs.symm
  · refine hcl.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (0 : Euc (n + 1)) (Real.exp (a + Real.exp r))) |>.of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx ↦ ?_
    refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 ↦ ?_)
    have hx1 : L ‖(x : Euc (n + 1))‖ ≤ r := hx
    have h2 : Real.exp r < Real.log ‖(x : Euc (n + 1))‖ - a := by
      have := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h1)).2 h1
      linarith
    have h3 : Real.exp r < max (Real.log (max ‖(x : Euc (n + 1))‖ (Real.exp a)) - a)
        (Real.exp (-3)) := by
      refine h2.trans_le (le_trans (sub_le_sub_right ?_ _) (le_max_left _ _))
      exact Real.log_le_log ((Real.exp_pos _).trans h1) (le_max_left _ _)
    exact hx1.not_gt ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h3)).2 h3)
  · exact nonempty_homologicalOrientation_of_cohomology_one (by simp) (hsm 1 one_pos)
  · exact (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology (ZMod 2)
      (TopCat.of {x | J x = x}) q).1 (ModuleCat.isZero_iff_subsingleton.2
        (have := hsm q hq
        (isENR_fixed_euclidean hJ hi).subsingleton_singularHomology_of_cohomology (ZMod 2) q))
  · exact (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology ℚ
      (TopCat.of {x | J x = x}) q).1 (ModuleCat.isZero_iff_subsingleton.2
        (subsingleton_homology_fixed (h := h.toEquiv) hJ hi hJT hq))
  · exact subsingleton_absH_of_rat (subsingleton_homology_fixed (h := h.toEquiv) hJ hi hJT hq)

end TopComb.FixedSetClosing
