module

public import TopComb.CircleBoundaryIndex.ClutchingBundles

@[expose] public section

/-!
# Clutching maps of bundles with stably trivial complexification

Let `R` be the bundle over the one-point compactification of `E` with clutching map
`α : E ∖ 0 → GL(Z)`. If `R ⊗ ℂ` is stably trivial, then `α ⊕ α ⊕ 1` is homotopic to a constant map
on the unit sphere (`TopComb.exists_stable_homotopy`). By a rotation of `Z ⊕ Z` the square of
`α ⊕ 1 ⊕ 1` is homotopic to a constant map as well (`TopComb.homotopic_sq`).
-/

noncomputable section

open Set Function Module Topology Metric Filter

open scoped RealInnerProductSpace OnePoint unitInterval

namespace TopComb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Trivializations

variable {X V Q Q' : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q'] {ι : Type} [Fintype ι]
  {R : ProjectionBundle X V} (b : OrthonormalBasis ι ℝ V)

/-- The maps `(w₁, w₂, c) ↦ φ(w₁ + i w₂, c)`. -/
def realPart (φ : ComplexProjectionBundle.FiberMap (.id X)
    ((R.complexify b).sum (.trivial X Q)) (.trivial X Q')) (x : X) : (V × V) × Q →ₗ[ℝ] Q' where
  toFun p := φ.op x (WithLp.toLp 2 (Complexify.mkVec b p.1.1 p.1.2, p.2))
  map_add' p q := by
    rw [← map_add]
    refine congrArg (φ.op x) ((WithLp.equiv 2 _).injective (Prod.ext ?_ rfl))
    change Complexify.mkVec b (p.1.1 + q.1.1) (p.1.2 + q.1.2) =
      Complexify.mkVec b p.1.1 p.1.2 + Complexify.mkVec b q.1.1 q.1.2
    simp only [Complexify.mkVec, map_add, smul_add]
    abel
  map_smul' c p := by
    refine Eq.trans ?_ ((φ.op x).map_smul_of_tower c _)
    refine congrArg (φ.op x) ((WithLp.equiv 2 _).injective (Prod.ext ?_ rfl))
    change Complexify.mkVec b (c • p.1.1) (c • p.1.2) = c • Complexify.mkVec b p.1.1 p.1.2
    simp only [Complexify.mkVec, map_smul, smul_add, smul_comm c Complex.I]

variable {b} (φ : ComplexProjectionBundle.FiberMap (.id X)
    ((R.complexify b).sum (.trivial X Q)) (.trivial X Q'))

omit [FiniteDimensional ℂ Q] in
theorem continuous_realPart :
    Continuous fun p : X × ((V × V) × Q) ↦ realPart b φ p.1 p.2 := by
  have h1 : Continuous (Complexify.incl b) := (Complexify.incl b).continuous_of_finiteDimensional
  refine (φ.op.continuous.comp continuous_fst).clm_apply
    ((WithLp.prod_continuous_toLp 2 _ _).comp ?_)
  exact ((h1.comp (by fun_prop)).add ((h1.comp (by fun_prop)).const_smul Complex.I)).prodMk
    (by fun_prop)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ Q] in
theorem realPart_eq_zero {x : X} {p : (V × V) × Q} (h₁ : p.1.1 ∈ R.fiber x)
    (h₂ : p.1.2 ∈ R.fiber x) (h : realPart b φ x p = 0) : p = 0 := by
  have h3 := φ.inj x (WithLp.toLp 2 (Complexify.mkVec b p.1.1 p.1.2, p.2)) ?_ h
  · have h4 : Complexify.mkVec b p.1.1 p.1.2 = 0 := congrArg (fun p ↦ WithLp.fst p) h3
    have h5 : p.2 = 0 := congrArg (fun p ↦ WithLp.snd p) h3
    have h6 := congrArg (Complexify.re b) h4
    have h7 := congrArg (Complexify.im b) h4
    rw [Complexify.re_mkVec, map_zero] at h6
    rw [Complexify.im_mkVec, map_zero] at h7
    exact Prod.ext (Prod.ext h6 h7) h5
  · refine (ComplexProjectionBundle.mem_fiber_sum _).2 ⟨(R.mem_fiber_complexify b).2 ?_, ?_⟩
    · exact ⟨(Complexify.re_mkVec b _ _).symm ▸ h₁, (Complexify.im_mkVec b _ _).symm ▸ h₂⟩
    · exact ⟨_, rfl⟩

end Trivializations

section Homotopy

/-- The maps `(t, y) ↦ t⁻¹ y`, with the value `∞` for `t = 0`. -/
def outerRay (p : I × sphere (0 : E) 1) : OnePoint E :=
  open scoped Classical in if (p.1 : ℝ) = 0 then ∞ else (((p.1 : ℝ)⁻¹ • (p.2 : E) : E) : OnePoint E)

theorem outerRay_zero (y : sphere (0 : E) 1) : outerRay (0, y) = ∞ := ite_eq_left rfl

theorem outerRay_of_ne {p : I × sphere (0 : E) 1} (h : (p.1 : ℝ) ≠ 0) :
    outerRay p = (((p.1 : ℝ)⁻¹ • (p.2 : E) : E) : OnePoint E) := ite_eq_right h

theorem continuous_outerRay : Continuous (outerRay (E := E)) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : (p.1 : ℝ) = 0
  · have h0 : outerRay p = ∞ := ite_eq_left hp
    intro s hs
    rw [h0, OnePoint.nhds_infty_eq] at hs
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨K, ⟨-, hK⟩, hKs⟩ := hasBasis_coclosedCompact.mem_iff.1 h1
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    have h3 : ∀ᶠ q : I × sphere (0 : E) 1 in 𝓝 p, (q.1 : ℝ) * (|r| + 1) < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hp])
    change ∀ᶠ q in 𝓝 p, outerRay q ∈ s
    filter_upwards [h3] with q hq
    by_cases hq0 : (q.1 : ℝ) = 0
    · exact (show outerRay q = ∞ from ite_eq_left hq0) ▸ h2
    · refine (outerRay_of_ne hq0) ▸ hKs ?_
      intro hK'
      have h4 := hr _ hK'
      have h5 : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (Ne.symm hq0)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h5.le, mem_sphere_zero_iff_norm.1 q.2.2, mul_one,
        inv_le_iff_one_le_mul₀ h5] at h4
      nlinarith [le_abs_self r]
  · have h1 : ∀ᶠ q : I × sphere (0 : E) 1 in 𝓝 p, (q.1 : ℝ) ≠ 0 :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hp
    refine ContinuousAt.congr (f := fun q : I × sphere (0 : E) 1 ↦
      (((q.1 : ℝ)⁻¹ • (q.2 : E) : E) : OnePoint E)) ?_ ?_
    · refine OnePoint.continuous_coe.continuousAt.comp
        (ContinuousAt.smul (ContinuousAt.inv₀ ?_ hp) ?_)
      · fun_prop
      · fun_prop
    · filter_upwards [h1] with q hq using (outerRay_of_ne hq).symm

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {X : Type} [TopologicalSpace X] (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] (α : C(X, (Z →L[ℝ] Z)ˣ))

/-- The family `α ⊕ α ⊕ 1` of automorphisms of `Z ⊕ Z ⊕ Q`. -/
def doubleFamily (v : X) : ((Z × Z) × Q) ≃ₗ[ℝ] ((Z × Z) × Q) :=
  ((unitsFamily α v).prodCongr (unitsFamily α v)).prodCongr (.refl ℝ Q)

/-- The family `α ⊕ 1 ⊕ 1` of automorphisms of `Z ⊕ Z ⊕ Q`. -/
def singleFamily (v : X) : ((Z × Z) × Q) ≃ₗ[ℝ] ((Z × Z) × Q) :=
  ((unitsFamily α v).prodCongr (.refl ℝ Z)).prodCongr (.refl ℝ Q)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Q] in
theorem isContinuousFamily_doubleFamily : IsContinuousFamily (doubleFamily Q α) := by
  have h := (isContinuousFamily_unitsFamily α).continuous
  exact ((h.comp (by fun_prop : Continuous fun p : X × ((Z × Z) × Q) ↦
    (p.1, p.2.1.1))).prodMk (h.comp (by fun_prop :
      Continuous fun p : X × ((Z × Z) × Q) ↦ (p.1, p.2.1.2)))).prodMk
    (continuous_snd.comp continuous_snd)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Q] in
theorem isContinuousFamily_singleFamily : IsContinuousFamily (singleFamily Q α) := by
  have h := (isContinuousFamily_unitsFamily α).continuous
  exact ((h.comp (by fun_prop : Continuous fun p : X × ((Z × Z) × Q) ↦
    (p.1, p.2.1.1))).prodMk (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- The rotation of `Z ⊕ Z` by the angle `t`, extended by the identity of `Q`. -/
def rotationFamily (Z Q : Type) [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Q] [Module ℝ Q]
    (t : ℝ) : ((Z × Z) × Q) ≃ₗ[ℝ] ((Z × Z) × Q) where
  toFun p := ((Real.cos t • p.1.1 - Real.sin t • p.1.2, Real.sin t • p.1.1 + Real.cos t • p.1.2),
    p.2)
  invFun p := ((Real.cos t • p.1.1 + Real.sin t • p.1.2, -Real.sin t • p.1.1 + Real.cos t • p.1.2),
    p.2)
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c p := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module
  left_inv p := by
    have h := Real.sin_sq_add_cos_sq t
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · linear_combination (norm := module) h • p.1.1
    · linear_combination (norm := module) h • p.1.2
  right_inv p := by
    have h := Real.sin_sq_add_cos_sq t
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · linear_combination (norm := module) h • p.1.1
    · linear_combination (norm := module) h • p.1.2

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Q] in
theorem isContinuousFamily_rotationFamily : IsContinuousFamily (rotationFamily Z Q) := by
  change Continuous fun p : ℝ × ((Z × Z) × Q) ↦
    ((Real.cos p.1 • p.2.1.1 - Real.sin p.1 • p.2.1.2,
      Real.sin p.1 • p.2.1.1 + Real.cos p.1 • p.2.1.2), p.2.2)
  fun_prop

/-- **The square of** `α ⊕ 1 ⊕ 1` is homotopic to `α ⊕ α ⊕ 1`. -/
theorem homotopic_sq_single : ((isContinuousFamily_singleFamily Q α).units *
    (isContinuousFamily_singleFamily Q α).units).Homotopic
      (isContinuousFamily_doubleFamily Q α).units := by
  have h1 := (isContinuousFamily_singleFamily Q α).comp (continuous_snd (X := I) (Y := X))
  have h2 := (isContinuousFamily_rotationFamily (Z := Z) Q).comp
    (f := fun p : I × X ↦ (p.1 : ℝ) * (Real.pi / 2)) (by fun_prop)
  refine ⟨⟨(((h2.symm.trans h1).trans h2).trans h1).units, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · refine Units.ext <| ContinuousLinearMap.ext fun z ↦ ?_
    change singleFamily Q α x (rotationFamily Z Q (((0 : I) : ℝ) * (Real.pi / 2))
      (singleFamily Q α x ((rotationFamily Z Q (((0 : I) : ℝ) * (Real.pi / 2))).symm z))) =
        singleFamily Q α x (singleFamily Q α x z)
    rw [Set.Icc.coe_zero, zero_mul]
    have h3 : ∀ z, rotationFamily Z Q 0 z = z := fun z ↦ by
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [rotationFamily]
    rw [h3, (rotationFamily Z Q 0).symm_apply_eq.2 (h3 z).symm]
  · refine Units.ext <| ContinuousLinearMap.ext fun z ↦ ?_
    change singleFamily Q α x (rotationFamily Z Q (((1 : I) : ℝ) * (Real.pi / 2))
      (singleFamily Q α x ((rotationFamily Z Q (((1 : I) : ℝ) * (Real.pi / 2))).symm z))) =
        doubleFamily Q α x z
    rw [Set.Icc.coe_one, one_mul]
    have h3 : ∀ z, rotationFamily Z Q (Real.pi / 2) z = ((-z.1.2, z.1.1), z.2) := fun z ↦ by
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [rotationFamily]
    have h4 : (rotationFamily Z Q (Real.pi / 2)).symm z = ((z.1.2, -z.1.1), z.2) := by
      rw [LinearEquiv.symm_apply_eq, h3, neg_neg]
    rw [h4, h3]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact congrArg (unitsFamily α x) (neg_neg z.1.1)

variable {Q α} in
/-- If `α ⊕ α ⊕ 1` is homotopic to a constant map and `α` has the value `1`, then the square of
`α ⊕ 1 ⊕ 1` is null-homotopic. -/
theorem homotopic_one_of_double {x₀ : X} (h₀ : α x₀ = 1)
    (h : ∃ a, (isContinuousFamily_doubleFamily Q α).units.Homotopic (.const _ a)) :
    ((isContinuousFamily_singleFamily Q α).units *
      (isContinuousFamily_singleFamily Q α).units).Homotopic 1 := by
  obtain ⟨a, ⟨H⟩⟩ := h
  have h1 : (isContinuousFamily_doubleFamily Q α).units x₀ = 1 :=
    Units.ext <| ContinuousLinearMap.ext fun z ↦ by
      change (((α x₀ : Z →L[ℝ] Z) z.1.1, (α x₀ : Z →L[ℝ] Z) z.1.2), z.2) = z
      rw [h₀]
      rfl
  refine ((homotopic_sq_single Q α).trans ⟨H⟩).trans (.symm ⟨⟨⟨fun p ↦ H (p.1, x₀), by fun_prop⟩,
    fun x ↦ (H.map_zero_left x₀).trans h1, fun x ↦ H.map_one_left x₀⟩⟩)

end Homotopy

section Bundles

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [FiniteDimensional ℂ Q] {α : C({v : E // v ≠ 0}, (Z →L[ℝ] Z)ˣ)}

/-- **Bundles with stably trivial complexification.** Let `R` be the bundle over the one-point
compactification of `E` with clutching map `α`. If `R ⊗ ℂ` is stably trivial, then `α ⊕ α ⊕ 1` is
homotopic to a constant map on the unit sphere. -/
theorem exists_stable_homotopy {Q' : Type} [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q']
    [FiniteDimensional ℂ Q'] {R : ProjectionBundle (OnePoint E) (WithLp 2 (Z × Z))}
    (h₁ : ∀ (v : E) w, w ∈ R.fiber v ↔ ∃ z, clutchingFrame α v z = w)
    (h₂ : ∀ w, w ∈ R.fiber ∞ ↔ w.fst = 0) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (Z × Z)))
    (φ : ComplexProjectionBundle.FiberMap (.id (OnePoint E))
      ((R.complexify b).sum (.trivial (OnePoint E) Q)) (.trivial (OnePoint E) Q'))
    (hd : finrank ℝ ((Z × Z) × Q) = finrank ℝ Q') :
    ∃ a, ((isContinuousFamily_doubleFamily Q α).units.comp (unitSphereIncl E)).Homotopic
      (.const _ a) := by
  have : FiniteDimensional ℝ Q := .complexToReal Q
  have : FiniteDimensional ℝ Q' := .complexToReal Q'
  -- the trivialization in the frame over `E`
  let D (v : E) : ((Z × Z) × Q) →ₗ[ℝ] Q' := realPart b φ v ∘ₗ
    ((clutchingFrame α v).toLinearMap.prodMap (clutchingFrame α v).toLinearMap).prodMap .id
  have hD : ∀ v, Injective (D v) := fun v ↦ (injective_iff_map_eq_zero _).2 fun p hp ↦ by
    have h := realPart_eq_zero φ ((h₁ v _).2 ⟨p.1.1, rfl⟩) ((h₁ v _).2 ⟨p.1.2, rfl⟩) hp
    exact Prod.ext (Prod.ext (injective_clutchingFrame α v ((congrArg (fun p ↦ p.1.1) h).trans
      (map_zero _).symm)) (injective_clutchingFrame α v ((congrArg (fun p ↦ p.1.2) h).trans
      (map_zero _).symm))) (congrArg (fun p ↦ p.2) h)
  -- the trivialization on the complement of the ball
  let j : Z →ₗ[ℝ] WithLp 2 (Z × Z) :=
    (WithLp.linearEquiv 2 ℝ (Z × Z)).symm.toLinearMap ∘ₗ .inr ℝ Z Z
  have hj : Injective j := fun a b h ↦ congrArg (fun p : WithLp 2 (Z × Z) ↦ p.snd) h
  let D' (x : OnePoint E) : ((Z × Z) × Q) →ₗ[ℝ] Q' := realPart b φ x ∘ₗ (j.prodMap j).prodMap .id
  have hout : ∀ p : I × sphere (0 : E) 1, ∀ z, j z ∈ R.fiber (outerRay p) := fun p z ↦ by
    by_cases hp : (p.1 : ℝ) = 0
    · rw [show outerRay p = ∞ from ite_eq_left hp]
      exact (h₂ _).2 rfl
    · rw [outerRay_of_ne hp]
      refine (h₁ _ _).2 ((exists_clutchingFrame_eq_iff α ?_ _).2 rfl)
      have h5 : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hp)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h5.le, mem_sphere_zero_iff_norm.1 p.2.2, mul_one]
      exact (one_le_inv₀ h5).2 p.1.2.2
  have hD' : ∀ p, Injective (D' (outerRay p)) := fun p ↦ (injective_iff_map_eq_zero _).2
    fun q hq ↦ by
      have h := realPart_eq_zero φ (hout p q.1.1) (hout p q.1.2) hq
      exact Prod.ext (Prod.ext (hj (congrArg (fun p ↦ p.1.1) h))
        (hj (congrArg (fun p ↦ p.1.2) h))) (congrArg (fun p ↦ p.2) h)
  let L (v : E) := (D v).linearEquivOfInjective (hD v) hd
  let L' (p : I × sphere (0 : E) 1) := (D' (outerRay p)).linearEquivOfInjective (hD' p) hd
  have hL : IsContinuousFamily L := by
    have h := (continuous_clutchingFrame α)
    refine (continuous_realPart φ).comp ((OnePoint.continuous_coe.comp continuous_fst).prodMk ?_)
    exact (((h.comp continuous_fst).clm_apply (by fun_prop)).prodMk
      ((h.comp continuous_fst).clm_apply (by fun_prop))).prodMk (by fun_prop)
  have hL' : IsContinuousFamily L' := by
    have h : Continuous j := j.continuous_of_finiteDimensional
    exact (continuous_realPart φ).comp ((continuous_outerRay.comp continuous_fst).prodMk
      (((h.comp (by fun_prop)).prodMk (h.comp (by fun_prop))).prodMk (by fun_prop)))
  have hH := (hL.comp (f := fun p : I × sphere (0 : E) 1 ↦ (p.1 : ℝ) • (p.2 : E))
    (by fun_prop)).trans hL'.symm
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hS | ⟨⟨y₀⟩⟩
  · refine ⟨1, ?_⟩
    rw [show (isContinuousFamily_doubleFamily Q α).units.comp (unitSphereIncl E) = .const _ 1 from
      ContinuousMap.ext fun y ↦ hS.elim y]
  refine ⟨hH.units (0, y₀), .symm ⟨⟨hH.units, fun y ↦ ?_, fun y ↦ ?_⟩⟩⟩
  · refine Units.ext <| ContinuousLinearMap.ext fun z ↦ (L' _).symm_apply_eq.2 ?_
    have h1 : outerRay ((0 : I), y) = outerRay ((0 : I), y₀) :=
      (outerRay_zero y).trans (outerRay_zero y₀).symm
    refine Eq.trans ?_ (congrArg (fun x ↦ D' x ((L' (0, y₀)).symm (L (((0 : I) : ℝ) • (y₀ : E)) z)))
      h1).symm
    refine Eq.trans ?_ ((L' (0, y₀)).apply_symm_apply _).symm
    change L (((0 : I) : ℝ) • (y : E)) z = L (((0 : I) : ℝ) • (y₀ : E)) z
    rw [Set.Icc.coe_zero, zero_smul, zero_smul]
  · refine Units.ext <| ContinuousLinearMap.ext fun z ↦ (L' _).symm_apply_eq.2 ?_
    have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have h1 : outerRay ((1 : I), y) = ((y : E) : OnePoint E) := by
      rw [outerRay_of_ne (by simp)]
      simp
    have h2 : ∀ z, clutchingFrame α (y : E) z = j ((α (unitSphereIncl E y) : Z →L[ℝ] Z) z) := by
      intro z
      rw [clutchingFrame_apply, cutoff_eq_one hy.ge, sub_self, zero_smul,
        cutoffClutching_apply α (ne_zero_of_mem_unit_sphere y), cutoff_eq_one hy.ge, one_smul]
      rfl
    change D (((1 : I) : ℝ) • (y : E)) z = D' (outerRay (1, y)) _
    rw [h1, Set.Icc.coe_one, one_smul]
    refine congrArg (realPart b φ ((y : E) : OnePoint E)) ?_
    exact Prod.ext (Prod.ext (h2 z.1.1) (h2 z.1.2)) rfl

end Bundles

end TopComb
