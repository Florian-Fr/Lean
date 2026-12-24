module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.LinearModel
public import TopComb.Connectivity.ArrangementComplement
public import TopComb.Dimension.ManifoldDimension
public import TopComb.Homotopy.Sphere

/-!
# The Hopf map on a disk

Let `K` be `ℂ` or `ℍ`, of real dimension `d`, and `E = ℝ ⊕ K`. The map

  `λ : K² - 0 → S(E)`, `λ(a, b) = (|a|² - |b|², 2 a* b)/(|a|² + |b|²)`

is the quotient by the left multiplications with scalars (`TopComb.UnitaryKnot.lam_eq_of_mul`,
`TopComb.UnitaryKnot.exists_mul_of_lam_eq`). For `y ∈ K² - 0` there is a map `δ_y : D(K) → K² - 0`
with `δ_y(z) = z y` for `|z| = 1` such that `λ ∘ δ_y : D(K) → S(E)` collapses the boundary and is
injective elsewhere (`TopComb.UnitaryKnot.exists_disk`). Maps `D(K) → K² - 0` with equal
restrictions to the boundary are homotopic relative to the boundary, since `d + 1 < 2 d`
(`TopComb.UnitaryKnot.exists_homotopy_disk`). The conclusion is a criterion for maps of the sphere
`S(E)` to be homotopic to the identity (`TopComb.UnitaryKnot.exists_rightInverse_of_disk`), which
is used for Exercise V.6 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 294.
-/

@[expose] public section

noncomputable section

open Set Metric Function Topology TopologicalSpace Module unitInterval TopComb.Arrangement

namespace TopComb

/-! ### Dimension and general position -/

/-- **Injective maps do not lower the dimension** of real vector spaces. -/
theorem finrank_le_of_injective_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : Continuous f) (hi : Injective f) : finrank ℝ E ≤ finrank ℝ F := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let e' : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let D := closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let g : D → EuclideanSpace ℝ (Fin (finrank ℝ F)) := fun x => e' (f (e x))
  have hg : IsEmbedding g := (Continuous.isClosedEmbedding (by fun_prop)
    (e'.injective.comp (hi.comp (e.injective.comp Subtype.val_injective)))).isEmbedding
  have hψ : IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      (Homeomorph.unitBall x : EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have hφ := UnitaryKnot.isOpenEmbedding_codRestrict hψ (s := D) fun x =>
    ball_subset_closedBall (Homeomorph.unitBall x).2
  have h := IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding hg ⟨_, hφ, 0, rfl⟩
  rw [coveringDim_euclideanSpace] at h
  exact_mod_cast h

/-- **Extension by general position**: if `dim E + dim W < dim F` for a subspace `W ⊆ F`, then
maps from the unit sphere of `E` to `F - W` extend to the unit ball. -/
theorem exists_extension_compl_submodule {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (W : Submodule ℝ F) (h : finrank ℝ E + finrank ℝ W < finrank ℝ F)
    (g : C(sphere (0 : E) 1, {x : F // x ∉ W})) :
    ∃ G : C(closedBall (0 : E) 1, {x : F // x ∉ W}),
      ∀ x : sphere (0 : E) 1, G ⟨x, sphere_subset_closedBall x.2⟩ = g x := by
  refine (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).1 ?_
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let u := unitSphereHomeomorph L
  have harr : ∀ x : F, x ∈ (arr (fun _ : Unit => (0 : F)) fun _ => W)ᶜ ↔ x ∉ W := fun x => by
    simp [arr]
  let a : C({x : F // x ∉ W}, ↥(arr (fun _ : Unit => (0 : F)) fun _ => W)ᶜ) :=
    ⟨fun x => ⟨x, (harr x).2 x.2⟩, by fun_prop⟩
  let b : C(↥(arr (fun _ : Unit => (0 : F)) fun _ => W)ᶜ, {x : F // x ∉ W}) :=
    ⟨fun x => ⟨x, (harr x).1 x.2⟩, by fun_prop⟩
  have h1 := nullhomotopic_of_arrangement (fun _ : Unit => (0 : F)) (fun _ => W)
    (fun _ => by rwa [finrank_euclideanSpace_fin]) ((a.comp g).comp (u.symm : C(_, _)))
  have h2 := (h1.comp_right b).comp_left ⟨u, u.continuous⟩
  convert h2 using 1
  ext x
  exact congrArg (fun z => (g z : F)) (u.symm_apply_apply x).symm

/-- Maps constant on the fibres of a quotient map descend. -/
theorem exists_descend_quotient {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace Y] {κ : C(P, Q)} (hκ : IsQuotientMap κ) (g : C(P, Y))
    (h : ∀ a a', κ a = κ a' → g a = g a') : ∃ φ : C(Q, Y), ∀ a, φ (κ a) = g a :=
  ⟨hκ.lift g h, fun a => ContinuousMap.congr_fun (hκ.lift_comp g h) a⟩

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K]

/-! ### The quotient of `K² - 0` by the scalars -/

variable (K) in
/-- The space `K² - 0`. -/
abbrev PuncturedPlane : Type := {p : K × K // p ≠ 0}

omit [StarRing K] [UnitaryScalars K] [NormedAlgebra ℝ K] in
theorem sq_add_sq_pos (p : PuncturedPlane K) : 0 < ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 := by
  by_contra h
  have h1 : ‖p.1.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1.1‖, sq_nonneg ‖p.1.2‖]
  have h2 : ‖p.1.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1.1‖, sq_nonneg ‖p.1.2‖]
  exact p.2 (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)))

/-- `(a*, b*)/|(a, b)|`, a point of the unit sphere of `K²`. -/
def unitStar (p : PuncturedPlane K) : K × K :=
  ((Real.sqrt (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2))⁻¹ • star p.1.1,
    (Real.sqrt (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2))⁻¹ • star p.1.2)

theorem unitStar_mem (p : PuncturedPlane K) : unitStar p ∈ TwoSphere K := by
  have h := sq_add_sq_pos p
  change ‖_ • star p.1.1‖ ^ 2 + ‖_ • star p.1.2‖ ^ 2 = 1
  rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, norm_star, norm_star, norm_inv, inv_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem continuous_unitStar : Continuous (unitStar : PuncturedPlane K → K × K) := by
  have h : Continuous fun p : PuncturedPlane K => (Real.sqrt (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p => (Real.sqrt_pos.2 (sq_add_sq_pos p)).ne'
  exact (h.smul (by fun_prop)).prodMk (h.smul (by fun_prop))

/-- **The map `λ : K² - 0 → S(E)`**, `λ(a, b) = (|a|² - |b|², 2 a* b)/(|a|² + |b|²)`. -/
def lam : C(PuncturedPlane K, sphere (0 : ESpace K) 1) :=
  ⟨fun p => ⟨hopf (unitStar p), mem_sphere_zero_iff_norm.2 (norm_hopf_of_mem (unitStar_mem p))⟩,
    (continuous_hopf.comp continuous_unitStar).subtype_mk _⟩

theorem coe_lam (p : PuncturedPlane K) : (lam p : ESpace K) =
    (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2)⁻¹ •
      WithLp.toLp 2 (‖p.1.1‖ ^ 2 - ‖p.1.2‖ ^ 2, (2 : ℝ) • (star p.1.1 * p.1.2)) := by
  have h := sq_add_sq_pos p
  have h1 : (Real.sqrt (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2))⁻¹ ^ 2 = (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h.le]
  change hopf (unitStar p) = _
  rw [hopf, ← WithLp.toLp_smul, Prod.smul_mk]
  congr 1
  refine Prod.ext ?_ ?_
  · change ‖_ • star p.1.1‖ ^ 2 - ‖_ • star p.1.2‖ ^ 2 = _ • (_ : ℝ)
    rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_sub, norm_star, norm_star, Real.norm_eq_abs,
      sq_abs, h1, smul_eq_mul]
  · change (2 : ℝ) • ((_ • star p.1.1) * star (_ • star p.1.2)) = _ • (2 : ℝ) • _
    rw [star_real_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← h1,
      smul_smul]
    congr 1
    ring

theorem lam_eq_of_mul {p p' : PuncturedPlane K} {c : K}
    (h : p'.1 = (c * p.1.1, c * p.1.2)) : lam p' = lam p := by
  have hc : c ≠ 0 := fun h0 => p'.2 (by rw [h, h0, zero_mul, zero_mul]; rfl)
  have hc' := norm_pos_iff.2 hc
  have h1 : ‖p'.1.1‖ ^ 2 + ‖p'.1.2‖ ^ 2 = ‖c‖ ^ 2 * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2) := by
    rw [h, norm_mul, norm_mul]
    ring
  refine Subtype.ext ?_
  have h2 := sq_add_sq_pos p
  have h3 : star (c * p.1.1) * (c * p.1.2) = ‖c‖ ^ 2 • (star p.1.1 * p.1.2) := by
    rw [star_mul, mul_assoc, ← mul_assoc (star c), star_mul_self, Algebra.smul_def,
      ← mul_assoc, ← ofR_comm, mul_assoc]
  rw [coe_lam, coe_lam, h1, h, h3, norm_mul, norm_mul, ← WithLp.toLp_smul, ← WithLp.toLp_smul]
  congr 1
  refine Prod.ext ?_ ?_
  · change (‖c‖ ^ 2 * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2))⁻¹ * ((‖c‖ * ‖p.1.1‖) ^ 2 -
      (‖c‖ * ‖p.1.2‖) ^ 2) = (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2)⁻¹ * (‖p.1.1‖ ^ 2 - ‖p.1.2‖ ^ 2)
    field_simp
  · change _ • (2 : ℝ) • _ • _ = _ • (2 : ℝ) • _
    simp only [smul_smul]
    congr 1
    field_simp

/-- **`λ` is the quotient by the scalars.** -/
theorem exists_mul_of_lam_eq {p p' : PuncturedPlane K} (h : lam p = lam p') :
    ∃ c : K, p'.1 = (c * p.1.1, c * p.1.2) := by
  obtain ⟨c, hc, h1⟩ := eq_mul_of_hopf_eq (unitStar_mem p) (unitStar_mem p')
    (congrArg Subtype.val h)
  have ht := Real.sqrt_pos.2 (sq_add_sq_pos p')
  refine ⟨(Real.sqrt (‖p'.1.1‖ ^ 2 + ‖p'.1.2‖ ^ 2) *
    (Real.sqrt (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2))⁻¹) • star c, ?_⟩
  have key : ∀ (a a' : K) (s t : ℝ), 0 < t → t⁻¹ • star a' = (s • star a) * c →
      a' = ((t * s) • star c) * a := fun a a' s t ht h => by
    have h2 := congrArg star (congrArg (t • ·) h)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, star_star, star_real_smul, star_mul,
      star_real_smul, star_star] at h2
    rw [h2, mul_smul_comm, smul_smul, smul_mul_assoc]
  exact Prod.ext (key _ _ _ _ ht (congrArg Prod.fst h1)) (key _ _ _ _ ht (congrArg Prod.snd h1))

theorem lam_surjective : Surjective (lam : PuncturedPlane K → sphere (0 : ESpace K) 1) := by
  intro w
  obtain ⟨x, hx, hxw⟩ := exists_hopf_eq (mem_sphere_zero_iff_norm.1 w.2)
  have hx' : ‖star x.1‖ ^ 2 + ‖star x.2‖ ^ 2 = 1 := by
    rw [norm_star, norm_star]
    exact hx
  refine ⟨⟨(star x.1, star x.2), fun h => ?_⟩, Subtype.ext ?_⟩
  · have h1 : star x.1 = 0 := congrArg Prod.fst h
    have h2 : star x.2 = 0 := congrArg Prod.snd h
    rw [h1, h2] at hx'
    simp at hx'
  · change hopf (unitStar _) = (w : ESpace K)
    rw [← hxw]
    congr 1
    refine Prod.ext ?_ ?_
    · change (Real.sqrt (‖star x.1‖ ^ 2 + ‖star x.2‖ ^ 2))⁻¹ • star (star x.1) = x.1
      rw [hx', Real.sqrt_one, inv_one, one_smul, star_star]
    · change (Real.sqrt (‖star x.1‖ ^ 2 + ‖star x.2‖ ^ 2))⁻¹ • star (star x.2) = x.2
      rw [hx', Real.sqrt_one, inv_one, one_smul, star_star]

/-! ### Disks -/

variable (K) in
/-- The unit disk of `K`. -/
abbrev Disk : Type := closedBall (0 : K) 1

omit [StarRing K] [UnitaryScalars K] in
omit [NormedAlgebra ℝ K] in
/-- Every `y ≠ 0` is a member of a basis `(y, u)` of the left vector space `K²`. -/
theorem exists_basis (y : PuncturedPlane K) : ∃ J : C(K × K, K × K), Bijective J ∧
    (∀ c α β, J (c * α, c * β) = (c * (J (α, β)).1, c * (J (α, β)).2)) ∧
      ∀ α, J (α, 0) = (α * y.1.1, α * y.1.2) := by
  by_cases ha : y.1.1 = 0
  · have hb : y.1.2 ≠ 0 := fun hb => y.2 (Prod.ext ha hb)
    refine ⟨⟨fun p => (p.2, p.1 * y.1.2), by fun_prop⟩, ⟨fun p q h => ?_, fun p => ?_⟩,
      fun c α β => ?_, fun α => ?_⟩
    · have h1 : p.2 = q.2 := congrArg Prod.fst h
      have h2 : p.1 * y.1.2 = q.1 * y.1.2 := congrArg Prod.snd h
      exact Prod.ext (mul_right_cancel₀ hb h2) h1
    · exact ⟨(p.2 * y.1.2⁻¹, p.1), Prod.ext rfl (inv_mul_cancel_right₀ hb _)⟩
    · exact Prod.ext rfl (mul_assoc _ _ _)
    · exact Prod.ext (by rw [ha, mul_zero]; rfl) rfl
  · refine ⟨⟨fun p => (p.1 * y.1.1, p.1 * y.1.2 + p.2), by fun_prop⟩, ⟨fun p q h => ?_,
      fun p => ?_⟩, fun c α β => ?_, fun α => ?_⟩
    · have h1 : p.1 = q.1 := mul_right_cancel₀ ha (congrArg Prod.fst h)
      have h2 : p.1 * y.1.2 + p.2 = q.1 * y.1.2 + q.2 := congrArg Prod.snd h
      rw [h1] at h2
      exact Prod.ext h1 (add_left_cancel h2)
    · exact ⟨(p.1 * y.1.1⁻¹, p.2 - p.1 * y.1.1⁻¹ * y.1.2), Prod.ext (inv_mul_cancel_right₀ ha _)
        (add_sub_cancel _ _)⟩
    · refine Prod.ext (mul_assoc _ _ _) ?_
      change c * α * y.1.2 + c * β = c * (α * y.1.2 + β)
      rw [mul_add, mul_assoc]
    · exact Prod.ext rfl (add_zero _)

/-- **The disk `δ_y`**: a map `δ : D(K) → K² - 0` with `δ(z) = z y` on the boundary such that
`λ ∘ δ : D(K) → S(E)` is surjective, collapses the boundary and is injective elsewhere. -/
theorem exists_disk (y : PuncturedPlane K) : ∃ δ : C(Disk K, PuncturedPlane K),
    (∀ z : Disk K, ‖(z : K)‖ = 1 → (δ z).1 = (z * y.1.1, z * y.1.2)) ∧
      Surjective (fun z => lam (δ z)) ∧
        ∀ z z', lam (δ z) = lam (δ z') → z = z' ∨ (‖(z : K)‖ = 1 ∧ ‖(z' : K)‖ = 1) := by
  obtain ⟨J, hJ, hJc, hJy⟩ := exists_basis y
  have hJ0 : J (0, 0) = 0 := by
    rw [hJy, zero_mul, zero_mul]
    rfl
  let s : Disk K → ℝ := fun z => Real.sqrt (1 - ‖(z : K)‖ ^ 2)
  have hsc : Continuous s := by fun_prop
  have hz1 : ∀ z : Disk K, ‖(z : K)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hs2 : ∀ z, s z ^ 2 = 1 - ‖(z : K)‖ ^ 2 := fun z =>
    Real.sq_sqrt (by nlinarith [hz1 z, norm_nonneg (z : K)])
  have hs0 : ∀ z, s z = 0 ↔ ‖(z : K)‖ = 1 := fun z => by
    rw [← pow_eq_zero_iff two_ne_zero, hs2, sub_eq_zero, eq_comm]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  have hsn : ∀ z, 0 ≤ s z := fun z => Real.sqrt_nonneg _
  let δ : C(Disk K, PuncturedPlane K) := ⟨fun z => ⟨J (z, ofR K (s z)), fun h => by
      have h1 := hJ.1 (h.trans hJ0.symm)
      have h2 : (z : K) = 0 := congrArg Prod.fst h1
      have h3 : s z = 0 := ofR_injective ((congrArg Prod.snd h1).trans (map_zero _).symm)
      rw [hs0, h2, norm_zero] at h3
      exact zero_ne_one h3⟩,
    (J.continuous.comp (continuous_subtype_val.prodMk
      ((continuous_algebraMap ℝ K).comp hsc))).subtype_mk _⟩
  have hδ : ∀ z, (δ z).1 = J (z, ofR K (s z)) := fun z => rfl
  have hδ1 : ∀ z : Disk K, ‖(z : K)‖ = 1 → (δ z).1 = (z * y.1.1, z * y.1.2) := fun z hz => by
    rw [hδ, (hs0 z).2 hz, map_zero, hJy]
  refine ⟨δ, hδ1, fun w => ?_, fun z z' h => ?_⟩
  · obtain ⟨p, rfl⟩ := lam_surjective w
    obtain ⟨⟨α, β⟩, hαβ⟩ := hJ.2 p.1
    by_cases hβ : β = 0
    · subst hβ
      have hα : α ≠ 0 := fun h => p.2 (by rw [← hαβ, h, hJ0])
      let z : Disk K := ⟨1, by simp⟩
      refine ⟨z, (lam_eq_of_mul (c := α) (p := δ z) (p' := p) ?_).symm⟩
      rw [← hαβ, hJy, hδ1 z norm_one]
      simp [z]
    · set γ := β⁻¹ * α with hγ
      have hpos : 0 < 1 + ‖γ‖ ^ 2 := by positivity
      set t := (Real.sqrt (1 + ‖γ‖ ^ 2))⁻¹ with ht
      have htp : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hpos)
      have ht2 : t ^ 2 * (1 + ‖γ‖ ^ 2) = 1 := by
        rw [ht, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hn : ‖ofR K t * γ‖ = t * ‖γ‖ := by rw [norm_mul, norm_ofR, abs_of_pos htp]
      let z : Disk K := ⟨ofR K t * γ, mem_closedBall_zero_iff.2 (by
        rw [hn]
        nlinarith [norm_nonneg γ, mul_nonneg htp.le (norm_nonneg γ), sq_nonneg (t * ‖γ‖ - 1)])⟩
      have hsz : s z = t := by
        have h1 : s z ^ 2 = t ^ 2 := by
          rw [hs2]
          change 1 - ‖ofR K t * γ‖ ^ 2 = _
          rw [hn]
          linarith
        exact (pow_left_inj₀ (hsn z) htp.le two_ne_zero).1 h1
      refine ⟨z, lam_eq_of_mul (c := ofR K t * β⁻¹) ?_⟩
      rw [hδ, hsz, ← hαβ, ← hJc]
      congr 1
      refine Prod.ext ?_ ?_
      · change ofR K t * (β⁻¹ * α) = _
        rw [mul_assoc]
      · change ofR K t = ofR K t * β⁻¹ * β
        rw [inv_mul_cancel_right₀ hβ]
  · obtain ⟨c, hc⟩ := exists_mul_of_lam_eq h
    rw [hδ, hδ, ← hJc] at hc
    have h1 := hJ.1 hc
    have h2 : (z' : K) = c * z := congrArg Prod.fst h1
    have h3 : ofR K (s z') = c * ofR K (s z) := congrArg Prod.snd h1
    by_cases hz : s z = 0
    · rw [hz, map_zero, mul_zero] at h3
      exact Or.inr ⟨(hs0 z).1 hz, (hs0 z').1 (ofR_injective (h3.trans (map_zero _).symm))⟩
    · left
      have h4 : c = ofR K (s z' / s z) := by
        rw [map_div₀, h3, mul_div_cancel_right₀]
        exact fun h => hz (ofR_injective (h.trans (map_zero _).symm))
      have h5 : ‖c‖ = s z' / s z := by
        rw [h4, norm_ofR, abs_of_nonneg (div_nonneg (hsn _) (hsn _))]
      have h6 : ‖c‖ = 1 := by
        have h7 : s z' = ‖c‖ * s z := by rw [h5, div_mul_cancel₀ _ hz]
        have h8 : ‖(z' : K)‖ = ‖c‖ * ‖(z : K)‖ := by rw [h2, norm_mul]
        have h9 := hs2 z
        have h10 := hs2 z'
        rw [h7, h8] at h10
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 ?_
        nlinarith
      rw [h5] at h6
      rw [h4, h6, map_one, one_mul] at h2
      exact Subtype.ext h2.symm

/-- **Disks in `K² - 0` with the same boundary are homotopic relative to the boundary**, as
`d + 1 < 2 d` for the real dimension `d` of `K`. -/
theorem exists_homotopy_disk (g₀ g₁ : C(Disk K, PuncturedPlane K))
    (h : ∀ z : Disk K, ‖(z : K)‖ = 1 → g₀ z = g₁ z) :
    ∃ H : C(I × Disk K, PuncturedPlane K), (∀ z, H (0, z) = g₀ z) ∧ (∀ z, H (1, z) = g₁ z) ∧
      ∀ t (z : Disk K), ‖(z : K)‖ = 1 → H (t, z) = g₀ z := by
  have hd := UnitaryScalars.two_le (K := K)
  let b : sphere (0 : K × ℝ) 1 → PuncturedPlane K := fun p =>
    if p.1.2 ≤ 0 then g₀ ⟨p.1.1, mem_closedBall_zero_iff.2
      ((norm_fst_le _).trans (mem_sphere_zero_iff_norm.1 p.2).le)⟩
    else g₁ ⟨p.1.1, mem_closedBall_zero_iff.2
      ((norm_fst_le _).trans (mem_sphere_zero_iff_norm.1 p.2).le)⟩
  have hb : Continuous b := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun p hp => h _ ?_
    have h1 := mem_sphere_zero_iff_norm.1 p.2
    rw [Prod.norm_def, hp, norm_zero, max_eq_left (norm_nonneg _)] at h1
    exact h1
  obtain ⟨G, hG⟩ := exists_extension_compl_submodule (E := K × ℝ) (F := K × K) ⊥ (by
      rw [finrank_bot, finrank_prod, finrank_prod, finrank_self]
      omega) ⟨fun p => ⟨b p, fun h => (b p).2 ((Submodule.mem_bot ℝ).1 h)⟩, by fun_prop⟩
  have hG' : ∀ p : sphere (0 : K × ℝ) 1, (G ⟨p, sphere_subset_closedBall p.2⟩).1 = (b p).1 :=
    fun p => congrArg Subtype.val (hG p)
  have hmem : ∀ q : I × Disk K, ((q.2 : K), 2 * (q.1 : ℝ) - 1) ∈ closedBall (0 : K × ℝ) 1 :=
    fun q => mem_closedBall_zero_iff.2 (max_le (mem_closedBall_zero_iff.1 q.2.2) (by
      change |2 * (q.1 : ℝ) - 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith [q.1.2.1, q.1.2.2]))
  let H : C(I × Disk K, PuncturedPlane K) := ⟨fun q => ⟨G ⟨_, hmem q⟩, fun h =>
      (G ⟨_, hmem q⟩).2 ((Submodule.mem_bot ℝ).2 h)⟩, by fun_prop⟩
  have hH : ∀ (t : I) (z : Disk K) (hs : ((z : K), 2 * (t : ℝ) - 1) ∈ sphere (0 : K × ℝ) 1),
      H (t, z) = b ⟨_, hs⟩ := fun t z hs => Subtype.ext (hG' ⟨_, hs⟩)
  have hz1 : ∀ z : Disk K, ‖(z : K)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  refine ⟨H, fun z => ?_, fun z => ?_, fun t z hz => ?_⟩
  · have hs : ((z : K), 2 * ((0 : I) : ℝ) - 1) ∈ sphere (0 : K × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      simpa using hz1 z
    rw [hH 0 z hs]
    exact ite_eq_left (by change 2 * ((0 : I) : ℝ) - 1 ≤ 0; simp)
  · have hs : ((z : K), 2 * ((1 : I) : ℝ) - 1) ∈ sphere (0 : K × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      norm_num
      exact hz1 z
    rw [hH 1 z hs]
    exact ite_eq_right (by change ¬ 2 * ((1 : I) : ℝ) - 1 ≤ 0; norm_num)
  · have hs : ((z : K), 2 * (t : ℝ) - 1) ∈ sphere (0 : K × ℝ) 1 := by
      refine mem_sphere_zero_iff_norm.2 (le_antisymm
        (mem_closedBall_zero_iff.1 (hmem (t, z))) ?_)
      exact hz.ge.trans (norm_fst_le ((z : K), 2 * (t : ℝ) - 1))
    rw [hH t z hs]
    change (if _ then g₀ z else g₁ z) = _
    rw [← h z hz, ite_self]

/-- **A criterion for right inverses up to homotopy** of a map `ω : Y → S(E)`: let `g : D(K) → Y`
be constant on the boundary and let `ω ∘ g` lift through `λ` to a map `μ : D(K) → K² - 0` with
`μ(z) = z y` on the boundary. Then there is `φ : S(E) → Y` with `ω ∘ φ` homotopic to the
identity. -/
theorem exists_rightInverse_of_disk {Y : Type*} [TopologicalSpace Y]
    (ω : C(Y, sphere (0 : ESpace K) 1)) (g : C(Disk K, Y))
    (hg : ∀ z z' : Disk K, ‖(z : K)‖ = 1 → ‖(z' : K)‖ = 1 → g z = g z')
    (μ : C(Disk K, PuncturedPlane K)) (y : PuncturedPlane K)
    (hμ : ∀ z : Disk K, ‖(z : K)‖ = 1 → (μ z).1 = (z * y.1.1, z * y.1.2))
    (hω : ∀ z, ω (g z) = lam (μ z)) :
    ∃ φ : C(sphere (0 : ESpace K) 1, Y), (ω.comp φ).Homotopic (.id _) := by
  obtain ⟨δ, hδ, hs, hi⟩ := exists_disk y
  obtain ⟨H, hH0, hH1, hH⟩ := exists_homotopy_disk μ δ fun z hz =>
    Subtype.ext ((hμ z hz).trans (hδ z hz).symm)
  let κ : C(Disk K, sphere (0 : ESpace K) 1) := lam.comp δ
  have hκ : IsQuotientMap κ := κ.continuous.isClosedMap.isQuotientMap κ.continuous hs
  obtain ⟨φ, hφ⟩ := exists_descend_quotient hκ g fun z z' h => by
    rcases hi z z' h with rfl | ⟨h1, h2⟩
    · rfl
    · exact hg z z' h1 h2
  let P : C(I × Disk K, I × sphere (0 : ESpace K) 1) := (ContinuousMap.id I).prodMap κ
  have hP : IsQuotientMap P := P.continuous.isClosedMap.isQuotientMap P.continuous
    (surjective_id.prodMap hs)
  have hbd : ∀ t (z z' : Disk K), ‖(z : K)‖ = 1 → ‖(z' : K)‖ = 1 →
      lam (H (t, z)) = lam (H (t, z')) := fun t z z' h h' => by
    have h1 : ∀ z : Disk K, ‖(z : K)‖ = 1 → lam (H (t, z)) = lam y := fun z hz =>
      lam_eq_of_mul (c := z) (by rw [hH t z hz, hμ z hz])
    rw [h1 z h, h1 z' h']
  obtain ⟨Φ, hΦ⟩ := exists_descend_quotient hP (lam.comp H) fun q q' h => by
    obtain ⟨t, z⟩ := q
    obtain ⟨t', z'⟩ := q'
    have h0 : (t, κ z) = (t', κ z') := h
    obtain rfl : t = t' := congrArg Prod.fst h0
    rcases hi z z' (congrArg Prod.snd h0) with rfl | ⟨h2, h3⟩
    · rfl
    · exact hbd t z z' h2 h3
  have hΦ' : ∀ t z, Φ (t, κ z) = lam (H (t, z)) := fun t z => hΦ (t, z)
  refine ⟨φ, ⟨⟨Φ, fun w => ?_, fun w => ?_⟩⟩⟩
  · obtain ⟨z, rfl⟩ := hs w
    change Φ (0, κ z) = ω (φ (κ z))
    rw [hΦ', hH0, hφ, hω]
  · obtain ⟨z, rfl⟩ := hs w
    change Φ (1, κ z) = κ z
    rw [hΦ', hH1]
    rfl

end UnitaryKnot

end TopComb
