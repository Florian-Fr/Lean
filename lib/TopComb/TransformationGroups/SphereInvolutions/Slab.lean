module

public import TopComb.TransformationGroups.SphereInvolutions.LEquivalence

/-!
# From cylinders to `L`-equivalences

* `TopComb.SphereInvolution.CylEquivalent.lEquivalent`: a cylinder with product ends gives an
  involution of `Sⁿ × [0, 1]`;
* `TopComb.SphereInvolution.LEquivalent.trans`: `L`-equivalence is transitive.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {n k m : ℕ} {a c : ℝ}

/-! ### The slab -/

/-- The embedding `(x, s) ↦ (x, a + c s)` of `Sⁿ × [0, 1]` in `Sⁿ × ℝ`. -/
def cylSlab (a c : ℝ) (z : USph n × Icc (0 : ℝ) 1) : USph n × ℝ := (z.1, a + c * z.2)

theorem slab_zero (x : USph n) : cylSlab a c (x, 0) = (x, a) := Prod.ext rfl (by simp [cylSlab])

theorem slab_one (x : USph n) : cylSlab a c (x, 1) = (x, a + c) := Prod.ext rfl (by simp [cylSlab])

theorem injective_slab (hc : 0 < c) : Function.Injective (cylSlab (n := n) a c) := fun _ _ h =>
  Prod.ext (congrArg (fun p : USph n × ℝ => p.1) h) (Subtype.ext
    (mul_left_cancel₀ hc.ne' (add_left_cancel (congrArg (fun p : USph n × ℝ => p.2) h))))

theorem contMDiff_slab : ContMDiff (modelC n) (modelQ n) ∞ (cylSlab (n := n) a c) :=
  contMDiff_fst.prodMk (contMDiff_const.add (contMDiff_const.mul
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_snd)))

/-- The differential of the embedding of the slab. -/
theorem mfderiv_slab (z : USph n × Icc (0 : ℝ) 1) (v : Euc n × Euc 1) :
    (mfderiv (modelC n) (modelQ n) (cylSlab a c) z v : Euc n × ℝ) = (v.1, c * heightDeriv z v) := by
  have hV := (contMDiff_slab (n := n) (a := a) (c := c)).mdifferentiable (by simp) z
  refine Prod.ext ?_ ?_
  · have h := mfderiv_comp_apply z (g := Prod.fst) (f := cylSlab a c) (I' := modelQ n) (I'' := 𝓡 n)
      mdifferentiableAt_fst hV v
    rw [mfderiv_fst] at h
    refine Eq.trans h.symm ?_
    change (mfderiv (modelC n) (𝓡 n) (Prod.fst : USph n × Icc (0 : ℝ) 1 → USph n) z v : Euc n) = v.1
    rw [mfderiv_fst]
    rfl
  · have h := mfderiv_comp_apply z (g := Prod.snd) (f := cylSlab a c) (I' := modelQ n)
      (I'' := 𝓘(ℝ, ℝ)) mdifferentiableAt_snd hV v
    rw [mfderiv_snd] at h
    refine Eq.trans h.symm ?_
    have h1 : HasDerivAt (fun t : ℝ => a + c * t) c (z.2 : ℝ) := by
      simpa using ((hasDerivAt_id (z.2 : ℝ)).const_mul c).const_add a
    have h2 := mfderiv_comp_apply z (g := fun t : ℝ => a + c * t)
      (f := fun q : USph n × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      h1.differentiableAt.mdifferentiableAt
      (((contMDiff_subtypeVal_Icc (n := 1)).comp
        (contMDiff_snd (I := 𝓡 n) (M := USph n))).mdifferentiable (by simp) z) v
    refine h2.trans ?_
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv]
    exact mul_comm (heightDeriv z v) c

/-- The unit tangent vector of `[0, 1]`. -/
def tangentOne (s : Icc (0 : ℝ) 1) : Euc 1 := (1 : TangentSpace (𝓡∂ 1) s)

/-- The tangent vector of `Sⁿ × [0, 1]` with given component in `Sⁿ` and given derivative of the
height. -/
def liftVec (z : USph n × Icc (0 : ℝ) 1) (v : Euc n) (r : ℝ) : Euc n × Euc 1 :=
  (v, r • tangentOne z.2 + 0)

theorem heightDeriv_liftVec (z : USph n × Icc (0 : ℝ) 1) (v : Euc n) (r : ℝ) :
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

theorem continuousAt_liftVec {z₀ : USph n × Icc (0 : ℝ) 1} {v : USph n × Icc (0 : ℝ) 1 → Euc n}
    {r : USph n × Icc (0 : ℝ) 1 → ℝ}
    (hv : ContinuousAt (fun z => (⟨z.1, v z⟩ : TangentBundle (𝓡 n) (USph n))) z₀)
    (hr : ContinuousAt r z₀) : ContinuousAt (fun z => (⟨z, liftVec z (v z) (r z)⟩ :
      TangentBundle (modelC n) (USph n × Icc (0 : ℝ) 1))) z₀ := by
  have hs : ContinuousAt (fun z : USph n × Icc (0 : ℝ) 1 => z.2) z₀ := continuous_snd.continuousAt
  have h1 := continuousAt_smul_add (I := 𝓡∂ 1) (γ := fun z : USph n × Icc (0 : ℝ) 1 => z.2)
    (u := fun z => tangentOne z.2) (v := fun _ => (0 : Euc 1)) hr
    (continuous_one_Icc.continuousAt.comp hs) (continuousAt_zero_field hs)
  exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 n) (M := USph n) (I' := 𝓡∂ 1)
    (M' := Icc (0 : ℝ) 1)).continuous.continuousAt.comp
      (f := fun z : USph n × Icc (0 : ℝ) 1 => ((⟨z.1, v z⟩,
        ⟨z.2, (r z • tangentOne z.2 + 0 : Euc 1)⟩) :
          TangentBundle (𝓡 n) (USph n) × TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1))) (hv.prodMk h1)

theorem injective_mfderiv_slab (hc : 0 < c) (z : USph n × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (modelC n) (modelQ n) (cylSlab a c) z) := fun v w h => by
  have h1 := ((mfderiv_slab z v).symm.trans h).trans (mfderiv_slab z w)
  exact tangent_ext (p := z) (congrArg (fun p : Euc n × ℝ => p.1) h1)
    (mul_left_cancel₀ hc.ne' (congrArg (fun p : Euc n × ℝ => p.2) h1))

theorem exists_equiv_slab (hc : 0 < c) (z : USph n × Icc (0 : ℝ) 1) :
    ∃ L : TangentSpace (modelC n) z ≃L[ℝ] TangentSpace (modelQ n) (cylSlab a c z),
      ∀ v, L v = mfderiv (modelC n) (modelQ n) (cylSlab a c) z v := by
  let f : Euc n × Euc 1 →ₗ[ℝ] Euc n × ℝ :=
    (mfderiv (modelC n) (modelQ n) (cylSlab a c) z).toLinearMap
  exact ⟨(LinearMap.linearEquivOfInjective f (injective_mfderiv_slab hc z)
    (by simp)).toContinuousLinearEquiv, fun _ => rfl⟩

/-- **The restriction of an orientation to the slab**: `T` is a map of `Sⁿ × ℝ` that restricts to
the map `J` of `Sⁿ × [0, 1]`. -/
def _root_.TopComb.FixedOrientation.restrictSlab {T : USph n × ℝ → USph n × ℝ}
    (o : FixedOrientation (modelQ n) T m) (hc : 0 < c)
    (hT : MDifferentiable (modelQ n) (modelQ n) T)
    {J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1}
    (hJ : MDifferentiable (modelC n) (modelC n) J)
    (h : ∀ z, cylSlab a c (J z) = T (cylSlab a c z)) :
    FixedOrientation (modelC n) J m where
  Positive z b := J z = z ∧
    o.Positive (cylSlab a c z) fun j => mfderiv (modelC n) (modelQ n) (cylSlab a c) z (b j)
  apply_eq_of_positive h := h.1
  orientsNear z hz := by
    obtain ⟨W, hW, hW'⟩ := o.orientsNear (cylSlab a c z) (by rw [← h, hz])
    have hV := contMDiff_slab (n := n) (a := a) (c := c)
    let w : Fin m → USph n × Icc (0 : ℝ) 1 → Euc n × ℝ := fun j y => W (cylSlab a c y) j
    have hw : ∀ j, ContinuousAt (fun y => (⟨cylSlab a c y, w j y⟩ :
        TangentBundle (modelQ n) (USph n × ℝ))) z := fun j =>
      ContinuousAt.comp (g := fun y => (⟨y, W y j⟩ : TangentBundle (modelQ n) (USph n × ℝ)))
        (f := cylSlab a c) (hW j) hV.continuous.continuousAt
    have hlift : ∀ j y, (mfderiv (modelC n) (modelQ n) (cylSlab a c) y
        (liftVec y (w j y).1 ((w j y).2 / c)) : Euc n × ℝ) = w j y := fun j y => by
      refine (mfderiv_slab y _).trans (Prod.ext rfl ?_)
      change c * heightDeriv y _ = _
      rw [heightDeriv_liftVec, mul_div_cancel₀ _ hc.ne']
    refine ⟨fun y j => liftVec y (w j y).1 ((w j y).2 / c), fun j => ?_, ?_⟩
    · have h1 : Continuous (tangentMap (modelQ n) (𝓡 n) (Prod.fst : USph n × ℝ → USph n)) :=
        (contMDiff_fst (n := 1)).continuous_tangentMap le_rfl
      have h2 : Continuous (tangentMap (modelQ n) 𝓘(ℝ, ℝ) (Prod.snd : USph n × ℝ → ℝ)) :=
        (contMDiff_snd (n := 1)).continuous_tangentMap le_rfl
      refine continuousAt_liftVec ?_ (ContinuousAt.div_const ?_ c)
      · refine (h1.continuousAt.comp (hw j)).congr (.of_forall fun y => ?_)
        exact congrArg (Bundle.TotalSpace.mk (y.1 : USph n)) (by rw [mfderiv_fst]; rfl)
      · have h3 := (continuous_snd.comp
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp h2
        refine (h3.continuousAt.comp (hw j)).congr (.of_forall fun y => ?_)
        change (mfderiv (modelQ n) 𝓘(ℝ, ℝ) Prod.snd (cylSlab a c y) (w j y) : ℝ) = _
        rw [mfderiv_snd]
        rfl
    · filter_upwards [hV.continuous.continuousAt.eventually hW'] with y hy hJy
      obtain ⟨h1, h2⟩ := hy (by rw [← h, hJy])
      obtain ⟨L, hL⟩ := exists_equiv_slab (a := a) hc y
      have h3 : (fun j => (mfderiv (modelC n) (modelQ n) (cylSlab a c) y
          (liftVec y (w j y).1 ((w j y).2 / c)) : Euc n × ℝ)) = W (cylSlab a c y) :=
        funext fun j => hlift j y
      refine ⟨(isFixedFrame_map_iff_of_equiv (hV.mdifferentiable (by simp) y) L hL (hJ y) (hT _)
        hJy (.of_forall h)).1 (h3 ▸ h1), fun b => (and_iff_right hJy).trans ((h2 _).trans ?_)⟩
      rw [← h3]
      exact sameSide_map_iff (L := (mfderiv (modelC n) (modelQ n) (cylSlab a c) y).toLinearMap)
        (injective_mfderiv_slab hc y)

/-- The restricted orientation at the ends of the slab. -/
theorem restrictSlab_positive {T : USph n × ℝ → USph n × ℝ}
    {o : FixedOrientation (modelQ n) T (m + 1)} {hc : 0 < c}
    {hT : MDifferentiable (modelQ n) (modelQ n) T}
    {J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1}
    {hJ : MDifferentiable (modelC n) (modelC n) J} {h : ∀ z, cylSlab a c (J z) = T (cylSlab a c z)}
    {z : USph n × Icc (0 : ℝ) 1} (hz : J z = z) {b : Fin m → Euc n}
    (hb : o.Positive (cylSlab a c z) (consFrame (0, 1) b)) {ν : Euc n × Euc 1}
    (hν : 0 < heightDeriv z ν) (hν' : (mfderiv (modelC n) (modelC n) J z ν : Euc n × Euc 1) = ν) :
    (o.restrictSlab hc hT hJ h).Positive z
      (Fin.cons ν fun j => (b j, 0) : Fin (m + 1) → Euc n × Euc 1) := by
  refine ⟨hz, (hb.iff_sameSide _).2 ?_⟩
  have h1 : (fun j => (mfderiv (modelC n) (modelQ n) (cylSlab a c) z
      ((Fin.cons ν fun j => (b j, 0) : Fin (m + 1) → Euc n × Euc 1) j) : Euc n × ℝ)) =
      consFrame (ν.1, c * heightDeriv z ν) b := by
    refine funext (Fin.cases (mfderiv_slab z ν) fun j => (mfderiv_slab z (b j, 0)).trans ?_)
    rw [heightDeriv_horizontal, mul_zero]
    rfl
  have h2 := mfderiv_mfderiv_of_commute (contMDiff_slab.mdifferentiable (by simp) z) (hJ z) (hT _)
    hz (.of_forall h) ν
  have h3 : (mfderiv (modelQ n) (modelQ n) T (cylSlab a c z)
      (mfderiv (modelC n) (modelQ n) (cylSlab a c) z ν) : Euc n × ℝ) =
        mfderiv (modelC n) (modelQ n) (cylSlab a c) z ν :=
    h2.trans (congrArg (mfderiv (modelC n) (modelQ n) (cylSlab a c) z) hν')
  have h4 := (hb.isFixedFrame.2 _).2 h3
  have h5 := (mem_span_consFrame (E := Euc n) one_ne_zero).1
    ((mfderiv_slab (a := a) (c := c) z ν) ▸ h4)
  have h6 : SameSide (E := Euc n × ℝ) (consFrame (ν.1, c * heightDeriv z ν) b)
      (consFrame (0, 1) b) := (sameSide_consFrame_iff (mul_pos hc hν) one_pos (by
    rw [smul_zero, sub_zero] at h5 ⊢
    exact h5)).2 (.refl b)
  exact h1 ▸ h6

namespace SphereInvolution

variable {A B C : SphereInvolution n k}

/-- **Restriction of a cylinder to a slab** that contains the region between the product ends. -/
theorem Cylinder.exists_slab (K : Cylinder A B) : ∃ (a c : ℝ)
    (J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1), 0 < c ∧ a < K.lo ∧ K.hi < a + c ∧
      ContMDiff (modelC n) (modelC n) ∞ J ∧ Function.Involutive J ∧
      (∀ z, cylSlab a c (J z) = K (cylSlab a c z)) ∧ (∀ x, J (x, 0) = (A x, 0)) ∧
      ∀ x, J (x, 1) = (B x, 1) := by
  set a := min K.lo K.hi - 1 with ha
  set b := max K.lo K.hi + 1 with hb
  have ha' : a < K.lo := by linarith [min_le_left K.lo K.hi]
  have hb' : K.hi < b := by linarith [le_max_right K.lo K.hi]
  have hab : 0 < b - a := by linarith [min_le_left K.lo K.hi, le_max_left K.lo K.hi]
  set c := b - a
  have hc : a + c = b := add_sub_cancel a b
  have hslab : ∀ z : USph n × Icc (0 : ℝ) 1, (cylSlab a c z).2 ∈ Icc a b := fun z => by
    have h1 := mul_nonneg hab.le z.2.2.1
    have h2 := mul_le_mul_of_nonneg_left z.2.2.2 hab.le
    exact ⟨le_add_of_nonneg_right h1, by change a + c * z.2 ≤ b; linarith⟩
  have hK : ∀ z : USph n × ℝ, z.2 ∈ Icc a b → (K z).2 ∈ Icc a b := fun z hz => by
    refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · have h1 := congrArg Prod.snd ((K.involutive z).symm.trans
        (K.eq_lo (K z).1 (K z).2 (h.trans ha').le))
      exact h.not_ge (h1 ▸ hz.1)
    · have h1 := congrArg Prod.snd ((K.involutive z).symm.trans
        (K.eq_hi (K z).1 (K z).2 (hb'.trans h).le))
      exact h.not_ge (h1 ▸ hz.2)
  let J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1 := fun z =>
    ((K (cylSlab a c z)).1, ⟨((K (cylSlab a c z)).2 - a) / c, by
      have h1 := hK _ (hslab z)
      exact ⟨div_nonneg (by linarith [h1.1]) hab.le,
        (div_le_one hab).2 (sub_le_sub_right h1.2 a)⟩⟩)
  have hJK : ∀ z, cylSlab a c (J z) = K (cylSlab a c z) := fun z => Prod.ext rfl (by
    change a + c * (((K (cylSlab a c z)).2 - a) / c) = _
    rw [mul_div_cancel₀ _ hab.ne']
    ring)
  have hinj := injective_slab (n := n) (a := a) hab
  have hKs := K.contMDiff.comp (contMDiff_slab (n := n) (a := a) (c := c))
  have hJs : ContMDiff (modelC n) (modelC n) ∞ J :=
    (contMDiff_fst.comp hKs).prodMk (contMDiff_Icc_of_coe
      (((contMDiff_snd.comp hKs).sub contMDiff_const).div_const c))
  have hi : Function.Involutive J := fun z => hinj (by rw [hJK, hJK, K.involutive])
  exact ⟨a, c, J, hab, ha', hc ▸ hb', hJs, hi, hJK,
    fun x => hinj (by rw [hJK, slab_zero, slab_zero, K.eq_lo x a ha'.le]),
    fun x => hinj (by rw [hJK, slab_one, slab_one, hc, K.eq_hi x b hb'.le])⟩

/-- **A cylinder with product ends gives an `L`-equivalence.** -/
theorem CylEquivalent.lEquivalent (h : A.CylEquivalent B) : A.LEquivalent B := by
  obtain ⟨A', B', ⟨h₀, hA⟩, ⟨h₁, hB⟩, ⟨K⟩⟩ := h
  obtain ⟨a, c, J, hab, ha', hb', hJs, hi, hJK, hJ₀, hJ₁⟩ := K.exists_slab
  have hJd := hJs.mdifferentiable (by simp)
  have hKd := K.contMDiff.mdifferentiable (by simp)
  let o₁ : FixedOrientation (modelQ n) (Prod.map id id : USph n × ℝ → _) (n + 1) :=
    A'.orientation.prodLine mdifferentiable_id
  have hprod : MDifferentiable (modelQ n) (modelQ n) (Prod.map id id : USph n × ℝ → _) :=
    mdifferentiable_id.prodMap mdifferentiable_id
  have hid : ∀ (z : USph n × Icc (0 : ℝ) 1) (ν : Euc n × Euc 1),
      (mfderiv (modelC n) (modelC n) id z ν : Euc n × Euc 1) = ν := fun z ν => by
    rw [mfderiv_id]
    rfl
  let p₁ : FixedOrientation (modelC n) (id : USph n × Icc (0 : ℝ) 1 → _) (n + 1) :=
    o₁.restrictSlab (a := a) hab hprod mdifferentiable_id fun _ => rfl
  let p₂ : FixedOrientation (modelC n) J (k + 1) := K.fo.restrictSlab hab hKd hJd hJK
  have hp₁ : ∀ {y : USph n} {i : Icc (0 : ℝ) 1} {b : Fin n → Euc n} {ν : Euc n × Euc 1},
      A'.orientation.Positive y b → 0 < heightDeriv (y, i) ν → p₁.Positive (y, i)
        (Fin.cons ν fun j => (b j, 0) : Fin (n + 1) → Euc n × Euc 1) := fun {y i b ν} hb hν =>
    restrictSlab_positive (a := a) (o := o₁) (z := (y, i)) (b := b) rfl ⟨b, hb, .refl _⟩ hν
      (hid _ ν)
  refine ⟨J, p₁, p₂, hJs, hi, ?_, ?_⟩
  · refine ⟨h₀, fun x => ?_, fun x b ν hb hν => ?_, fun x b ν hb hν hν' => ?_⟩
    · rw [hJ₀, hA.apply_eq]
    · exact hp₁ (hA.preserves x b hb) hν
    · have h1 := hA.preserves_fixed x b hb
      exact restrictSlab_positive (by rw [hJ₀, A'.fixedOrientation.apply_eq_of_positive h1])
        (slab_zero (a := a) (c := c) (h₀ x) ▸ K.pos_lo _ a ha' _ h1) hν hν'
  · refine ⟨h₁, fun x => ?_, fun x b ν hb hν => ?_, fun x b ν hb hν hν' => ?_⟩
    · rw [hJ₁, hB.apply_eq]
    · exact hp₁ (K.orientation_eq ▸ hB.preserves x b hb) hν
    · have h1 := hB.preserves_fixed x b hb
      exact restrictSlab_positive (by rw [hJ₁, B'.fixedOrientation.apply_eq_of_positive h1])
        (slab_one (a := a) (c := c) (h₁ x) ▸ K.pos_hi _ _ hb' _ h1) hν hν'

theorem Equivalent.lEquivalent (h : A.Equivalent B) : A.LEquivalent B :=
  h.cylEquivalent.lEquivalent

@[refl] theorem LEquivalent.refl (A : SphereInvolution n k) : A.LEquivalent A :=
  (Equivalent.refl A).lEquivalent

@[symm] theorem LEquivalent.symm (h : A.LEquivalent B) : B.LEquivalent A :=
  h.cylEquivalent.symm.lEquivalent

/-- **`L`-equivalence is transitive** (Bredon, *Introduction to Compact Transformation Groups*,
p. 338). -/
@[trans] theorem LEquivalent.trans (h : A.LEquivalent B) (h' : B.LEquivalent C) : A.LEquivalent C :=
  (h.cylEquivalent.trans h'.cylEquivalent).lEquivalent

end SphereInvolution

end TopComb
