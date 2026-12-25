module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.LEquivalence
public import TopComb.TransformationGroups.SphereInvolutions.Slab

/-!
# Slabs of `M × ℝ`

* `TopComb.SmoothInvolution.cylSlab`: the embedding `(x, s) ↦ (x, a + c s)` of `M × [0, 1]` into
  `M × ℝ`;
* `TopComb.SmoothInvolution.orientsNear_slab`: local orientations of fixed sets restrict to the
  slab.

The statements extend those of `TopComb.TransformationGroups.SphereInvolutions.Slab` from `Sⁿ` to
manifolds `M`; for `M = Sⁿ` they are statements of that module.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {a c : ℝ}

/-- The embedding `(x, s) ↦ (x, a + c s)` of `M × [0, 1]` in `M × ℝ`. -/
def cylSlab (a c : ℝ) (z : M × Icc (0 : ℝ) 1) : M × ℝ := (z.1, a + c * z.2)

omit [TopologicalSpace M] in
theorem slab_zero (x : M) : cylSlab a c (x, 0) = (x, a) := Prod.ext rfl (by simp [cylSlab])

omit [TopologicalSpace M] in
theorem slab_one (x : M) : cylSlab a c (x, 1) = (x, a + c) := Prod.ext rfl (by simp [cylSlab])

omit [TopologicalSpace M] in
theorem injective_slab (hc : 0 < c) : Function.Injective (cylSlab (M := M) a c) := fun _ _ h =>
  Prod.ext (congrArg (fun p : M × ℝ => p.1) h) (Subtype.ext
    (mul_left_cancel₀ hc.ne' (add_left_cancel (congrArg (fun p : M × ℝ => p.2) h))))

omit [IsManifold (𝓡 n) ∞ M] in
theorem contMDiff_slab : ContMDiff (modelC n) (modelQ n) ∞ (cylSlab (M := M) a c) :=
  contMDiff_fst.prodMk (contMDiff_const.add (contMDiff_const.mul
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_snd)))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of the embedding of the slab. -/
theorem mfderiv_slab (z : M × Icc (0 : ℝ) 1) (v : Euc n × Euc 1) :
    (mfderiv (modelC n) (modelQ n) (cylSlab a c) z v : Euc n × ℝ) = (v.1, c * heightDeriv z v) := by
  have hV := (contMDiff_slab (n := n) (M := M) (a := a) (c := c)).mdifferentiable (by simp) z
  refine Prod.ext ?_ ?_
  · have h := mfderiv_comp_apply z (g := Prod.fst) (f := cylSlab a c) (I' := modelQ n) (I'' := 𝓡 n)
      mdifferentiableAt_fst hV v
    rw [mfderiv_fst] at h
    refine Eq.trans h.symm ?_
    change (mfderiv (modelC n) (𝓡 n) (Prod.fst : M × Icc (0 : ℝ) 1 → M) z v : Euc n) = v.1
    rw [mfderiv_fst]
    rfl
  · have h := mfderiv_comp_apply z (g := Prod.snd) (f := cylSlab a c) (I' := modelQ n)
      (I'' := 𝓘(ℝ, ℝ)) mdifferentiableAt_snd hV v
    rw [mfderiv_snd] at h
    refine Eq.trans h.symm ?_
    have h1 : HasDerivAt (fun t : ℝ => a + c * t) c (z.2 : ℝ) := by
      simpa using ((hasDerivAt_id (z.2 : ℝ)).const_mul c).const_add a
    have h2 := mfderiv_comp_apply z (g := fun t : ℝ => a + c * t)
      (f := fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      h1.differentiableAt.mdifferentiableAt
      (((contMDiff_subtypeVal_Icc (n := 1)).comp
        (contMDiff_snd (I := 𝓡 n) (M := M))).mdifferentiable (by simp) z) v
    refine h2.trans ?_
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv]
    exact mul_comm (heightDeriv z v) c

/-- The unit tangent vector of `[0, 1]`. -/
def tangentOne (s : Icc (0 : ℝ) 1) : Euc 1 := (1 : TangentSpace (𝓡∂ 1) s)

/-- The tangent vector of `M × [0, 1]` with given component in `M` and given derivative of the
height. -/
def liftVec (z : M × Icc (0 : ℝ) 1) (v : Euc n) (r : ℝ) : Euc n × Euc 1 :=
  (v, r • tangentOne z.2 + 0)

omit [IsManifold (𝓡 n) ∞ M] in
theorem heightDeriv_liftVec (z : M × Icc (0 : ℝ) 1) (v : Euc n) (r : ℝ) :
    heightDeriv z (liftVec z v r) = r := by
  refine (heightDeriv_eq z _).trans ?_
  rw [liftVec, add_zero]
  refine (map_smul _ _ _).trans ?_
  exact (congrArg (r * ·) (mfderiv_subtypeVal_Icc_one z.2)).trans (mul_one r)

theorem continuous_one_Icc : Continuous fun s : Icc (0 : ℝ) 1 =>
    (⟨s, tangentOne s⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)) := by
  have h1 := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).continuousOn_tangentMapWithin
    le_rfl (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have h2 : Continuous fun s : Icc (0 : ℝ) 1 =>
      (⟨(s : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  refine (h1.comp_continuous h2 fun s => s.2).congr fun s => ?_
  have h3 : ∀ t : Icc (0 : ℝ) 1, t = s → (⟨t, (1 : TangentSpace (𝓡∂ 1) t)⟩ :
      TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)) = ⟨s, (1 : TangentSpace (𝓡∂ 1) s)⟩ := by
    rintro _ rfl
    rfl
  refine Eq.trans (congrArg (Bundle.TotalSpace.mk _) ?_) (h3 _ (projIcc_val zero_le_one s))
  exact mfderivWithin_projIcc_one s.2

theorem continuousAt_liftVec {z₀ : M × Icc (0 : ℝ) 1} {v : M × Icc (0 : ℝ) 1 → Euc n}
    {r : M × Icc (0 : ℝ) 1 → ℝ}
    (hv : ContinuousAt (fun z => (⟨z.1, v z⟩ : TangentBundle (𝓡 n) M)) z₀)
    (hr : ContinuousAt r z₀) : ContinuousAt (fun z => (⟨z, liftVec z (v z) (r z)⟩ :
      TangentBundle (modelC n) (M × Icc (0 : ℝ) 1))) z₀ := by
  have hs : ContinuousAt (fun z : M × Icc (0 : ℝ) 1 => z.2) z₀ := continuous_snd.continuousAt
  have h1 := continuousAt_smul_add (I := 𝓡∂ 1) (γ := fun z : M × Icc (0 : ℝ) 1 => z.2)
    (u := fun z => tangentOne z.2) (v := fun _ => (0 : Euc 1)) hr
    (continuous_one_Icc.continuousAt.comp hs) (continuousAt_zero_field hs)
  exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 n) (M := M) (I' := 𝓡∂ 1)
    (M' := Icc (0 : ℝ) 1)).continuous.continuousAt.comp
      (f := fun z : M × Icc (0 : ℝ) 1 => ((⟨z.1, v z⟩,
        ⟨z.2, (r z • tangentOne z.2 + 0 : Euc 1)⟩) :
          TangentBundle (𝓡 n) M × TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1))) (hv.prodMk h1)

omit [IsManifold (𝓡 n) ∞ M] in
theorem injective_mfderiv_slab (hc : 0 < c) (z : M × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (modelC n) (modelQ n) (cylSlab a c) z) := fun v w h => by
  have h1 := ((mfderiv_slab z v).symm.trans h).trans (mfderiv_slab z w)
  exact tangent_ext (p := z) (congrArg (fun p : Euc n × ℝ => p.1) h1)
    (mul_left_cancel₀ hc.ne' (congrArg (fun p : Euc n × ℝ => p.2) h1))

omit [IsManifold (𝓡 n) ∞ M] in
theorem exists_equiv_slab (hc : 0 < c) (z : M × Icc (0 : ℝ) 1) :
    ∃ L : TangentSpace (modelC n) z ≃L[ℝ] TangentSpace (modelQ n) (cylSlab a c z),
      ∀ v, L v = mfderiv (modelC n) (modelQ n) (cylSlab a c) z v := by
  let f : Euc n × Euc 1 →ₗ[ℝ] Euc n × ℝ :=
    (mfderiv (modelC n) (modelQ n) (cylSlab a c) z).toLinearMap
  exact ⟨(LinearMap.linearEquivOfInjective f (injective_mfderiv_slab hc z)
    (by simp)).toContinuousLinearEquiv, fun _ => rfl⟩

variable {m : ℕ}

/-- **Local orientations restrict to the slab.** -/
theorem orientsNear_slab (hc : 0 < c) {T : M × ℝ → M × ℝ}
    {P : ∀ y : M × ℝ, (Fin m → TangentSpace (modelQ n) y) → Prop} {z : M × Icc (0 : ℝ) 1}
    (hP : OrientsNear (modelQ n) T P (cylSlab a c z))
    (hT : ∀ᶠ y in 𝓝 (cylSlab a c z), MDifferentiableAt (modelQ n) (modelQ n) T y)
    {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1} (hJ : MDifferentiable (modelC n) (modelC n) J)
    (h : ∀ᶠ y in 𝓝 z, cylSlab a c (J y) = T (cylSlab a c y)) :
    OrientsNear (modelC n) J (fun y b => P (cylSlab a c y)
      fun j => mfderiv (modelC n) (modelQ n) (cylSlab a c) y (b j)) z := by
  obtain ⟨W, hW, hW'⟩ := hP
  have hV := contMDiff_slab (n := n) (M := M) (a := a) (c := c)
  let w : Fin m → M × Icc (0 : ℝ) 1 → Euc n × ℝ := fun j y => W (cylSlab a c y) j
  have hw : ∀ j, ContinuousAt (fun y => (⟨cylSlab a c y, w j y⟩ :
      TangentBundle (modelQ n) (M × ℝ))) z := fun j =>
    ContinuousAt.comp (g := fun y => (⟨y, W y j⟩ : TangentBundle (modelQ n) (M × ℝ)))
      (f := cylSlab a c) (hW j) hV.continuous.continuousAt
  have hlift : ∀ j y, (mfderiv (modelC n) (modelQ n) (cylSlab a c) y
      (liftVec y (w j y).1 ((w j y).2 / c)) : Euc n × ℝ) = w j y := fun j y => by
    refine (mfderiv_slab y _).trans (Prod.ext rfl ?_)
    change c * heightDeriv y _ = _
    rw [heightDeriv_liftVec, mul_div_cancel₀ _ hc.ne']
  refine ⟨fun y j => liftVec y (w j y).1 ((w j y).2 / c), fun j => ?_, ?_⟩
  · have h1 : Continuous (tangentMap (modelQ n) (𝓡 n) (Prod.fst : M × ℝ → M)) :=
      (contMDiff_fst (n := 1)).continuous_tangentMap le_rfl
    have h2 : Continuous (tangentMap (modelQ n) 𝓘(ℝ, ℝ) (Prod.snd : M × ℝ → ℝ)) :=
      (contMDiff_snd (n := 1)).continuous_tangentMap le_rfl
    refine continuousAt_liftVec ?_ (ContinuousAt.div_const ?_ c)
    · refine (h1.continuousAt.comp (hw j)).congr (.of_forall fun y => ?_)
      exact congrArg (Bundle.TotalSpace.mk (y.1 : M)) (by rw [mfderiv_fst]; rfl)
    · have h3 := (continuous_snd.comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp h2
      refine (h3.continuousAt.comp (hw j)).congr (.of_forall fun y => ?_)
      change (mfderiv (modelQ n) 𝓘(ℝ, ℝ) Prod.snd (cylSlab a c y) (w j y) : ℝ) = _
      rw [mfderiv_snd]
      rfl
  · filter_upwards [hV.continuous.continuousAt.eventually hW',
      hV.continuous.continuousAt.eventually hT, h.eventually_nhds] with y hy hTy hh hJy
    obtain ⟨h1, h2⟩ := hy (by rw [← hh.self_of_nhds, hJy])
    obtain ⟨L, hL⟩ := exists_equiv_slab (n := n) (a := a) hc y
    have h3 : (fun j => (mfderiv (modelC n) (modelQ n) (cylSlab a c) y
        (liftVec y (w j y).1 ((w j y).2 / c)) : Euc n × ℝ)) = W (cylSlab a c y) :=
      funext fun j => hlift j y
    refine ⟨(isFixedFrame_map_iff_of_equiv (hV.mdifferentiable (by simp) y) L hL (hJ y) hTy
      hJy hh).1 (h3 ▸ h1), fun b => (h2 _).trans ?_⟩
    rw [← h3]
    exact sameSide_map_iff (L := (mfderiv (modelC n) (modelQ n) (cylSlab a c) y).toLinearMap)
      (injective_mfderiv_slab hc y)

end TopComb.SmoothInvolution
