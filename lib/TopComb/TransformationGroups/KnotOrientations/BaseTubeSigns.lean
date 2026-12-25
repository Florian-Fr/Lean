module

public import TopComb.TransformationGroups.KnotOrientations.Triples

/-!
# Diffeomorphisms and orientations, and the changes of the tubes of `Σ`

* `TopComb.PreservesOrientation`: a map carries an orientation of a fixed set to another one;
* `TopComb.preservesOrientation_of_positive_iff`: for a diffeomorphism of a connected manifold it
  is enough to consider one frame;
* `TopComb.IsKnotTube.sameSide_baseFrame_iff`: the change of the frames of `X` with the tube of `Σ`
  in terms of the derivative of the change of the tubes (compare G. E. Bredon, *Introduction to
  Compact Transformation Groups*, Academic Press, 1972, p. 337).
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module Bundle

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

section Preserve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [IsManifold I 1 A] {T : A → A} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {A' : Type*}
  [TopologicalSpace A'] [ChartedSpace H' A'] [IsManifold I' 1 A'] {T' : A' → A'} {m : ℕ}

/-- **Maps that preserve orientations.** The derivative of `f` carries the positive frames, and only
these, to positive frames. -/
def PreservesOrientation (f : A → A') (o : FixedOrientation I T m)
    (o' : FixedOrientation I' T' m) : Prop :=
  ∀ x b, IsFixedFrame I T x b →
    (o.Positive x b ↔ o'.Positive (f x) fun i ↦ mfderiv I I' f x (b i))

/-- **One frame is enough.** A diffeomorphism of a connected manifold preserves the orientation if
it does so for one frame. -/
theorem preservesOrientation_of_positive_iff [FiniteDimensional ℝ E] [NeZero m]
    [PreconnectedSpace A]
    {o : FixedOrientation I (id : A → A) m} {o' : FixedOrientation I' (id : A' → A') m}
    (f : A ≃ₘ⟮I, I'⟯ A') {x₀ : A} {b₀ : Fin m → TangentSpace I x₀}
    (hb₀ : IsFixedFrame I (id : A → A) x₀ b₀)
    (h : o.Positive x₀ b₀ ↔ o'.Positive (f x₀) fun i ↦ mfderiv I I' f x₀ (b₀ i)) :
    PreservesOrientation f o o' := by
  let P : ∀ x : A, (Fin m → TangentSpace I x) → Prop := fun x b ↦
    o'.Positive (f x) fun i ↦ mfderiv I I' f x (b i)
  have hd : ∀ y (v : E'), (mfderiv I I' f (f.symm y) (mfderiv I' I f.symm y v : E) : E') = v := by
    intro y v
    have h1 := mfderiv_apply_of_eventually (I := I') (I' := I) (J := I') (g := (id : A' → A'))
      (f.symm.contMDiff.mdifferentiableAt (by simp) (x := y))
      (f.contMDiff.mdifferentiableAt (by simp)) rfl
      (.of_forall fun z ↦ (f.apply_symm_apply z).symm) v
    rw [mfderiv_id] at h1
    exact h1.symm
  let o₁ : FixedOrientation I (id : A → A) m := ⟨P, fun _ ↦ rfl, fun x _ ↦ by
    have h1 := (o'.orientsNear (f x) rfl).map (T := id) (P := P) rfl
      (f.symm.isLocalDiffeomorph (f x)) (.of_forall fun _ ↦ mdifferentiableAt_id)
      (.of_forall fun _ ↦ mdifferentiableAt_id) (.of_forall fun _ ↦ rfl)
      (.of_forall fun y _ b ↦ ?_)
    · rwa [f.symm_apply_apply] at h1
    · exact ⟨fun h2 ↦ h2.congr_point (f.apply_symm_apply y).symm fun i ↦ hd y (b i),
        fun h2 ↦ h2.congr_point (f.apply_symm_apply y) fun i ↦ (hd y (b i)).symm⟩⟩
  have hA : IsPreconnected {x : A | id x = x} := by
    simpa only [id, ofPred_true] using isPreconnected_univ
  have h1 : o = o₁ := by
    by_cases h2 : o.Positive x₀ b₀
    · exact FixedOrientation.eq_of_isPreconnected hA h2 (h.1 h2)
    · exact FixedOrientation.eq_of_isPreconnected hA ((o.positive_flipFrame_iff rfl hb₀).2 h2)
        ((o₁.positive_flipFrame_iff rfl hb₀).2 fun h3 ↦ h2 (h.2 h3))
  intro x b _
  rw [h1]

/-- Compositions of diffeomorphisms that preserve orientations preserve orientations. -/
theorem PreservesOrientation.comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {A'' : Type*}
    [TopologicalSpace A''] [ChartedSpace H'' A''] [IsManifold I'' 1 A''] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (hE : finrank ℝ E = m) (hE' : finrank ℝ E' = m)
    {o : FixedOrientation I (id : A → A) m} {o' : FixedOrientation I' (id : A' → A') m}
    {o'' : FixedOrientation I'' (id : A'' → A'') m} {f : A ≃ₘ⟮I, I'⟯ A'} {g : A' ≃ₘ⟮I', I''⟯ A''}
    (hf : PreservesOrientation f o o') (hg : PreservesOrientation g o' o'') :
    PreservesOrientation (g ∘ f) o o'' := fun x b hb ↦ by
  have h1 : ∀ v : E, (mfderiv I I'' (g ∘ f) x v : E'') =
      mfderiv I' I'' g (f x) (mfderiv I I' f x v) :=
    fun v ↦ DFunLike.congr_fun (mfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp))) v
  have h2 : LinearIndependent (M := E') ℝ fun i ↦ mfderiv I I' f x (b i) :=
    LinearIndependent.map' ((isFixedFrame_id_iff hE).1 hb)
      (mfderiv I I' f x : E →L[ℝ] E').toLinearMap (LinearMap.ker_eq_bot.2 fun v v' hv ↦ by
        have h3 := f.isLocalDiffeomorph x
        refine (h3.mfderivToContinuousLinearEquiv (by simp)).injective ?_
        rw [← ContinuousLinearEquiv.coe_coe, h3.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact hv)
  refine (hf x b hb).trans ((hg (f x) _ ((isFixedFrame_id_iff hE').2 h2)).trans ?_)
  exact ⟨fun h4 ↦ h4.congr_point rfl fun i ↦ h1 (b i),
    fun h4 ↦ h4.congr_point rfl fun i ↦ (h1 (b i)).symm⟩

end Preserve

section Signs

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}

local notation "𝓑" => ModelWithCorners.prod 𝓘(ℝ, ℝ × ℂ) (𝓡 k)

/-- **The frame `c` of `Σ`** at the point `κ(0, y)`. -/
def baseZeroFrame (κ : (ℝ × ℂ) × N → X) (y : N) (c : Fin k → TangentSpace (𝓡 k) y) :
    Fin k → TangentSpace (𝓡∂ (k + 2 + 1)) (κ (0, y)) := fun i ↦
  mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ {p | 0 ≤ p.1.1} (0, y)
    ((0 : ℝ × ℂ), (c i : EuclideanSpace ℝ (Fin k)))

/-- The frame `c` of `Σ` in terms of the map `u ↦ κ(0, u)`. -/
theorem IsBaseTube.baseZeroFrame_eq {κ : (ℝ × ℂ) × N → X} (hb : IsBaseTube Z κ) (y : N)
    (c : Fin k → TangentSpace (𝓡 k) y) (i : Fin k) :
    (baseZeroFrame κ y c i : EuclideanSpace ℝ (Fin (k + 2 + 1))) =
      mfderiv (𝓡 k) (𝓡∂ (k + 2 + 1)) (fun u ↦ κ (0, u)) y (c i) := by
  have h1 : MDifferentiableWithinAt (𝓡 k) 𝓑 (fun u : N ↦ ((0 : ℝ × ℂ), u)) univ y :=
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt
  have h2 := mfderivWithin_apply_of_eventually (g := fun u ↦ κ (0, u)) h1
    ((hb.contMDiffOn (0, y) (le_refl (0 : ℝ))).mdifferentiableWithinAt (by simp)) rfl (mem_univ y)
    (.of_forall fun u ↦ ⟨le_refl (0 : ℝ), rfl⟩) (uniqueMDiffWithinAt_univ _) (c i)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_prod_right] at h2
  exact h2.symm

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
  {φ : M → X} {φ' : M' → X} {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
  {τ' : FramePair n × N' → M'} {κ' : (ℝ × ℂ) × N' → X}

/-- **The change of the frames of `X` with the tube of `Σ`.** Let `κ`, `κ'` be tubes of `Σ` with
`κ(0, y) = κ'(0, y')`, and let `D` be the derivative of the component of `κ'⁻¹ κ(·, y)` in `ℝ₊ × ℂ`,
`D(0, w) = (0, α w + β w̄)`. The frames of `X` change as those of `Σ` if and only if `|β| < |α|`. -/
theorem IsKnotTube.sameSide_baseFrame_iff (h : IsKnotTube Z φ τ κ) (h' : IsKnotTube Z φ' τ' κ')
    (hb : IsBaseTube Z κ) (hb' : IsBaseTube Z κ') {y : N} {y' : N'} (hy : κ (0, y) = κ' (0, y'))
    {κi : X → (ℝ × ℂ) × N'} (hκs : ContMDiffOn (𝓡∂ (k + 2 + 1)) 𝓑 ∞ κi (κ' '' {p | 0 ≤ p.1.1}))
    (hκi : ∀ q : (ℝ × ℂ) × N', 0 ≤ q.1.1 → κi (κ' q) = q) {D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)}
    (hD : HasFDerivWithinAt (fun p : ℝ × ℂ ↦ (κi (κ (p, y))).1) D {p | 0 ≤ p.1} 0)
    {c : Fin k → TangentSpace (𝓡 k) y} {c' : Fin k → TangentSpace (𝓡 k) y'}
    (hc : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c)
    (hc' : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c') :
    SameSide (E := EuclideanSpace ℝ (Fin (k + 2 + 1))) (baseFrame κ y c) (baseFrame κ' y' c') ↔
      (‖conjCoeff D‖ < ‖linCoeff D‖ ↔ SameSide (E := EuclideanSpace ℝ (Fin (k + 2 + 1)))
        (baseZeroFrame κ y c) (baseZeroFrame κ' y' c')) := by
  have h0 : ((0 : ℝ × ℂ), y) ∈ {p : (ℝ × ℂ) × N | 0 ≤ p.1.1} := le_refl (0 : ℝ)
  have h0' : ((0 : ℝ × ℂ), y') ∈ {p : (ℝ × ℂ) × N' | 0 ≤ p.1.1} := le_refl (0 : ℝ)
  have hκ0 := h.contMDiffOn_base _ h0
  have hmem : κ (0, y) ∈ κ' '' {p | 0 ≤ p.1.1} := ⟨_, h0', hy.symm⟩
  let H : (ℝ × ℂ) × N → (ℝ × ℂ) × N' := κi ∘ κ
  have hH0 : H (0, y) = (0, y') := (congrArg κi hy).trans (hκi _ h0')
  have hH : MDifferentiableWithinAt 𝓑 𝓑 H {p | 0 ≤ p.1.1} (0, y) :=
    ((hκs.contMDiffAt (h'.isOpen_base.mem_nhds hmem)).comp_contMDiffWithinAt _
      hκ0).mdifferentiableWithinAt (by simp)
  have hκH : ∀ᶠ p in 𝓝[{p : (ℝ × ℂ) × N | 0 ≤ p.1.1}] (0, y), 0 ≤ (H p).1.1 ∧ κ p = κ' (H p) := by
    filter_upwards [hκ0.continuousWithinAt.eventually (h'.isOpen_base.mem_nhds hmem)] with p hp
    obtain ⟨q, hq, hqp⟩ := hp
    have h1 : H p = q := (congrArg κi hqp).symm.trans (hκi q hq)
    rw [h1]
    exact ⟨hq, hqp.symm⟩
  let R : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →L[ℝ] (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) :=
    mfderivWithin 𝓑 𝓑 H {p | 0 ≤ p.1.1} (0, y)
  let L : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2 + 1)) :=
    (mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ' {p | 0 ≤ p.1.1} (0, y') :
      (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2 + 1))).toLinearMap
  have hR : ∀ v : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k),
      (mfderivWithin 𝓑 (𝓡∂ (k + 2 + 1)) κ {p | 0 ≤ p.1.1} (0, y) v :
        EuclideanSpace ℝ (Fin (k + 2 + 1))) = L (R v) :=
    mfderivWithin_apply_of_eventually hH
      ((h'.contMDiffOn_base _ h0').mdifferentiableWithinAt (by simp)) hH0 h0 hκH
      (uniqueMDiffWithinAt_base y)
  have hL : Injective L := h'.injective_mfderivWithin y'
  have hRi : Injective R := fun v v' hv ↦
    h.injective_mfderivWithin y ((hR v).trans ((congrArg L hv).trans (hR v').symm))
  -- The derivative `R` on `ℝ × ℂ`.
  have hcurve : ∀ v : ℝ × ℂ, 0 ≤ v.1 →
      HasDerivWithinAt (fun s : ℝ ↦ (H (s • v, y)).1) (D v) (Ici 0) 0 := fun v hv ↦ by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ s • v) v (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt (s := Ici 0)
    exact HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hD h1
      (fun s hs ↦ mul_nonneg hs hv) (zero_smul ℝ v).symm
  have hRD : ∀ v : ℝ × ℂ, 0 ≤ v.1 → (R (v, 0)).1 = D v := fun v hv ↦ by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ s • v) v (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt (s := Ici 0)
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (hasDerivWithinAt_fst_curve hH h1 (zero_smul ℝ v) fun s hs ↦ mul_nonneg hs hv) (hcurve v hv)
  have hlim : ∀ v : ℝ × ℂ, 0 ≤ v.1 → ∀ᶠ s in 𝓝[≥] (0 : ℝ),
      0 ≤ (H (s • v, y)).1.1 ∧ κ (s • v, y) = κ' (H (s • v, y)) := fun v hv ↦ by
    have h2 : Continuous fun s : ℝ ↦ (s • v, y) := by fun_prop
    refine Tendsto.eventually (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) hκH
    · simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_nonneg hs hv
  have hfst : ∀ v : ℝ × ℂ, 0 ≤ v.1 →
      HasDerivWithinAt (fun s : ℝ ↦ (H (s • v, y)).1.1) (D v).1 (Ici 0) 0 := fun v hv ↦
    (hasFDerivAt_fst.comp_hasDerivWithinAt (0 : ℝ) (hcurve v hv) :)
  have hR0 : ∀ w : ℂ, (D (0, w)).1 = 0 := fun w ↦ by
    refine (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hfst (0, w) (le_refl (0 : ℝ))) ?_
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_ (by
      rw [zero_smul]
      exact congrArg (fun p ↦ p.1.1) hH0)
    filter_upwards [hlim (0, w) (le_refl (0 : ℝ))] with s hs
    refine (hb'.mem_boundary_iff _ (H (s • (0, w), y)).2 hs.1).1 ?_
    rw [Prod.mk.eta, ← hs.2]
    exact (hb.mem_boundary_iff _ y (by simp)).2 (by simp)
  have hd : 0 ≤ (D (1, 0)).1 := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      ((hfst (1, 0) zero_le_one).mono Ioi_subset_Ici_self)
    refine ge_of_tendsto h1 ?_
    filter_upwards [nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self (hlim (1, 0) zero_le_one),
      self_mem_nhdsWithin] with s hs hs0
    have h3 : (H ((0 : ℝ) • ((1 : ℝ), (0 : ℂ)), y)).1.1 = 0 := by
      rw [zero_smul]
      exact congrArg (fun p ↦ p.1.1) hH0
    rw [slope_def_module, h3, sub_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.2 (mem_Ioi.1 hs0).le) hs.1
  -- The derivative `R` on the tangent space of `N`.
  have hRB : ∀ v, (R (0, v)).1 = 0 := fun v ↦ by
    have h1 : MDifferentiableAt (𝓡 k) 𝓑 (fun u : N ↦ ((0 : ℝ × ℂ), u)) y :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h2 := (hasMFDerivAt_fst (H (0, y))).comp y (hasMFDerivWithinAt_univ.1
      (hH.hasMFDerivWithinAt.comp y h1.hasMFDerivAt.hasMFDerivWithinAt
        fun u _ ↦ le_refl (0 : ℝ)))
    have h3 : (fun u : N ↦ (H (0, u)).1) = fun _ ↦ 0 := funext fun u ↦ by
      obtain ⟨u', hu'⟩ : κ (0, u) ∈ range fun u' ↦ κ' (0, u') := by
        rw [h'.range_zero, ← h.range_zero]
        exact ⟨u, rfl⟩
      exact congrArg Prod.fst ((congrArg κi hu').symm.trans (hκi (0, u') (le_refl (0 : ℝ))))
    replace h2 := h2.congr_of_eventuallyEq (.of_eq h3.symm)
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_const 0 y)) v
    rw [mfderiv_prod_right] at h4
    exact h4
  let B : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (LinearMap.snd ℝ _ _).comp (R.toLinearMap.comp (LinearMap.inr ℝ _ _))
  have hRB' : ∀ v, R (0, v) = (0, B v) := fun v ↦ Prod.ext (hRB v) rfl
  have hBi : Injective B := fun v v' hv ↦
    congrArg Prod.snd (@hRi (0, v) (0, v') ((hRB' v).trans ((congrArg (Prod.mk 0) hv).trans
      (hRB' v').symm)))
  have hRw : ∀ w : ℂ, (R ((0, w), 0)).1 = (0, linCoeff D * w + conjCoeff D * conj w) := fun w ↦ by
    rw [hRD _ (le_refl (0 : ℝ)), ← snd_eq_linCoeff_add_conjCoeff]
    exact Prod.ext (hR0 w) rfl
  have hd' : 0 < (R ((1, 0), 0)).1.1 := by
    rw [hRD _ zero_le_one]
    refine hd.lt_of_ne fun h1 ↦ ?_
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := R.toLinearMap) hRi ((1, 0), 0)
    have h2 : v = v.1.1 • ((1, 0), 0) + ((0, v.1.2), 0) + (0, v.2) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
    have h3 : (R v).1.1 = 0 := by
      rw [h2, map_add, map_add, _root_.map_smul, hRB']
      simp [hRw, hRD (1, 0) zero_le_one, ← h1]
    exact zero_ne_one (h3.symm.trans (congrArg (fun p ↦ p.1.1) hv))
  have hne : ‖linCoeff D‖ ≠ ‖conjCoeff D‖ := norm_ne_norm_of_injective fun w hw ↦ by
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hBi (R ((0, w), 0)).2
    have h1 : R ((0, w), 0) = (0, B v) := Prod.ext ((hRw w).trans (Prod.ext rfl hw)) hv.symm
    exact congrArg (fun p ↦ p.1.2) (@hRi ((0, w), 0) (0, v) (h1.trans (hRB' v).symm))
  have hsq : ∀ x : ℂ, Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq
  have h1 := sameSide_joinFrame_base_iff (R := R.toLinearMap) (α := linCoeff D) (β := conjCoeff D)
    (by simp) (by rwa [hsq, hsq, Ne, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]) B hBi hRw hd'
    hRB' hc hc'
  rw [sub_pos, hsq, hsq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1
  have h2 : (baseFrame κ y c : Fin (3 + k) → EuclideanSpace ℝ (Fin (k + 2 + 1))) =
      fun i ↦ L (R (joinFrame baseVec c i)) := funext fun i ↦ hR _
  have h3 : (baseZeroFrame κ y c : Fin k → EuclideanSpace ℝ (Fin (k + 2 + 1))) =
      fun i ↦ L (LinearMap.inr ℝ (ℝ × ℂ) _ (B (c i))) := funext fun i ↦
    (hR (0, c i)).trans (congrArg L (hRB' (c i)))
  rw [h2, h3]
  refine (sameSide_map_iff hL).trans (h1.trans (iff_congr Iff.rfl ?_))
  exact (sameSide_map_iff (L := L.comp (LinearMap.inr ℝ (ℝ × ℂ) _))
    (hL.comp LinearMap.inr_injective)).symm

/-- The map `(p₀, w) ↦ (p₀, c w)`. -/
def fibreRotation (c : ℂ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
  ((ContinuousLinearMap.mul ℝ ℂ c).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

theorem fibreRotation_apply (c : ℂ) (p : ℝ × ℂ) : fibreRotation c p = (p.1, c * p.2) := rfl

theorem norm_conjCoeff_fibreRotation_lt {c : ℂ} (hc : ‖c‖ = 1) :
    ‖conjCoeff (fibreRotation c)‖ < ‖linCoeff (fibreRotation c)‖ := by
  have h4 : conjCoeff (fibreRotation c) = 0 := by
    simp only [conjCoeff, fibreRotation_apply]
    linear_combination (c / 2) * Complex.I_sq
  have h5 : linCoeff (fibreRotation c) = c := by
    simp only [linCoeff, fibreRotation_apply]
    linear_combination (-c / 2) * Complex.I_sq
  rw [h4, h5, norm_zero, hc]
  exact one_pos

/-! ### Transport of tubes with frames -/

namespace KnotTubePoint

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X']
  {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')} {ψ : M' → X'} (t : KnotTubePoint n Z φ)
  (f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M')
  (hf : ∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p)
  (e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
  (he : e '' (Subtype.val '' Z) = Subtype.val '' Z') (hfe : ∀ p, ψ (f p) = e (φ p))

/-- **The image of a tube** with a frame under an equivariant diffeomorphism `f : M ≅ M'` that
covers a diffeomorphism `e` of the pairs. -/
def map : KnotTubePoint n Z' ψ where
  Base := t.Base
  tube := f ∘ t.tube
  baseTube := e ∘ t.baseTube
  isKnotTube := by
    have h1 := (t.isKnotTube.comp_diffeomorph e he).comp_equivariant f.symm fun g x ↦ by
      refine f.injective ?_
      change f (f.symm _) = f (g • f.symm x)
      rw [hf, f.apply_symm_apply, f.apply_symm_apply]
    rwa [show (e ∘ φ) ∘ f.symm = ψ from funext fun x ↦
      (hfe _).symm.trans (congrArg ψ (f.apply_symm_apply x))] at h1
  pt := t.pt
  frame := t.frame
  linearIndependent := t.linearIndependent

omit [MulAction (orthogonalGroup (Fin n) ℝ) M'] in
theorem mfderiv_tube_map (v : FramePair n × EuclideanSpace ℝ (Fin k)) :
    (mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) (f ∘ t.tube) (0, t.pt) v :
      EuclideanSpace ℝ (Fin (2 * n + k))) = mfderiv (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) f t.point
        (mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube (0, t.pt) v) :=
  mfderiv_apply_of_eventually ((t.isKnotTube.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp)) rfl (.of_forall fun _ ↦ rfl) v

theorem totalFrame_map : (t.map f hf e he hfe).totalFrame =
    fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) f t.point (t.totalFrame i) :=
  funext fun _ ↦ t.mfderiv_tube_map f _

theorem fixedFrame_map : (t.map f hf e he hfe).fixedFrame =
    fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) f t.point (t.fixedFrame i) :=
  funext fun _ ↦ t.mfderiv_tube_map f _

/-- The frame of `X'` is the image of the frame of `X`. -/
theorem baseFrame_comp (i : Fin (3 + k)) :
    (baseFrame (e ∘ t.baseTube) t.pt t.frame i : EuclideanSpace ℝ (Fin (k + 2 + 1))) =
      mfderiv (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) e t.basePoint (t.orbitFrame i) := by
  have h1 := mfderivWithin_apply_of_eventually (t := univ) (f := e) (g := e ∘ t.baseTube)
    ((t.isKnotTube.contMDiffOn_base (0, t.pt) (le_refl (0 : ℝ))).mdifferentiableWithinAt (by simp))
    (e.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt rfl (le_refl (0 : ℝ))
    (.of_forall fun _ ↦ ⟨mem_univ _, rfl⟩) (uniqueMDiffWithinAt_base t.pt)
    (joinFrame (F := EuclideanSpace ℝ (Fin k)) baseVec t.frame i)
  rw [mfderivWithin_univ] at h1
  exact h1

theorem orbitFrame_map : (t.map f hf e he hfe).orbitFrame =
    fun i ↦ mfderiv (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) e t.basePoint (t.orbitFrame i) :=
  funext fun i ↦ t.baseFrame_comp e i

end KnotTubePoint

end Signs

end TopComb
