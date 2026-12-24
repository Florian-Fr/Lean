module

public import TopComb.TransformationGroups.LensSpaceGluing
public import TopComb.TransformationGroups.LensSpaceHomology
public import TopComb.TransformationGroups.SigmaSpaceBasic

/-!
# `Σ_k^3 ≅ L(k, 1)` and `H₁(Σ_k^3; ℤ) ≅ ℤ_k`

The `O(2)`-space `Σ_k^3 = S¹ × D² ∪_{φ^k} S¹ × D²` of Section I.7 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 50
(`TopComb.SigmaSpace 2 k`), is homeomorphic to the lens space `L(k, 1)` for `k ≥ 1`
(`TopComb.nonempty_homeomorph_sigmaSpace_lensSpace`), and so `H₁(Σ_k^3; ℤ) ≅ ℤ_k`
(`TopComb.nonempty_addEquiv_singularH₁_sigmaSpace`). For `k = 0`, `Σ_0^3 ≅ S¹ × S²`
(`TopComb.nonempty_homeomorph_sigmaSpace_zero`) and `H₁(Σ_0^3; ℤ) ≅ ℤ`
(`TopComb.nonempty_addEquiv_singularH₁_sigmaSpace_zero`).

The identification `ℝ² = ℂ` (`e₀ ↦ 1`, `e₁ ↦ i`) turns the reflection `θ_x(y) = 2⟨x, y⟩x - y`
through `ℝx`, `|x| = 1`, into `y ↦ x² ȳ` (`TopComb.sigmaComplex_sigmaTheta`), so
`φ(x, y) = (θ_x y, x)` becomes `(x, y) ↦ (x² ȳ, x)` on `S¹ × S¹`, and `φ^k` the linear map
`TopComb.sigmaTwist k` of matrix `[[k+1, -k], [k, 1-k]]` (`TopComb.sigmaCircles_sigmaPhi_zpow`).
With `S¹ × D² ≅ D² × S¹`, `(x, y) ↦ (y, x)` (`TopComb.sigmaPieceSolidTorus`), `Σ_k^3` is the
adjunction space of two solid tori of `TopComb.nonempty_homeomorph_lensSpace_of_adjunction`.
-/

@[expose] public section

noncomputable section

open Set Function Metric TauCeti ComplexConjugate RealInnerProductSpace

namespace TopComb

/-- The identification `ℝ² = ℂ`, `e₀ ↦ 1`, `e₁ ↦ i`. -/
def sigmaComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- **The reflection through `ℝx` is `y ↦ x² ȳ`** for `|x| = 1`. -/
theorem sigmaComplex_sigmaTheta {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    sigmaComplex (sigmaTheta x y) = sigmaComplex x ^ 2 * conj (sigmaComplex y) := by
  set z := sigmaComplex x
  set v := sigmaComplex y
  have hz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, LinearIsometryEquiv.norm_map, hx]
    norm_num
  have hin : (⟪x, y⟫ : ℂ) = (conj z * v + z * conj v) / 2 := by
    rw [← sigmaComplex.inner_map_map, Complex.inner, Complex.re_eq_add_conj]
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [sigmaTheta_def, map_sub, map_smul, Complex.real_smul, Complex.ofReal_mul, hin]
  push_cast
  linear_combination v * hz

/-- The point of `S¹ ⊆ ℂ` of a unit vector of `ℝ²`. -/
def sigmaCircle {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) : Circle :=
  ⟨sigmaComplex x, mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map, hx])⟩

@[simp]
theorem coe_sigmaCircle {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    (sigmaCircle hx : ℂ) = sigmaComplex x :=
  rfl

/-- **`S¹ × D² ≅ D² × S¹`**: `(x, y) ↦ (y, x)` in complex coordinates. -/
def sigmaPieceSolidTorus : SigmaPiece 2 ≃ₜ SolidTorus where
  toFun p := (⟨sigmaComplex p.snd, mem_closedBall_zero_iff.2
      (by rw [LinearIsometryEquiv.norm_map]; exact p.norm_snd_le)⟩, sigmaCircle p.norm_fst)
  invFun q := SigmaPiece.mk (sigmaComplex.symm q.2) (sigmaComplex.symm q.1)
    (by rw [LinearIsometryEquiv.norm_map, Circle.norm_coe])
    (by rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 q.1.2)
  left_inv p := SigmaPiece.ext (by simp [sigmaCircle]) (by simp)
  right_inv q := Prod.ext (Subtype.ext (by simp)) (Circle.ext (by simp [sigmaCircle]))
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact sigmaComplex.continuous.comp SigmaPiece.continuous_snd
    · exact sigmaComplex.continuous.comp SigmaPiece.continuous_fst
  continuous_invFun :=
    SigmaPiece.continuous_mk
      (sigmaComplex.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
      (sigmaComplex.symm.continuous.comp (continuous_subtype_val.comp continuous_fst))
      (fun q => by
        simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.1 q.2.2) fun q => by
        simpa using mem_closedBall_zero_iff.1 q.1.2

theorem coe_sigmaPieceSolidTorus_fst (p : SigmaPiece 2) :
    ((sigmaPieceSolidTorus p).1 : ℂ) = sigmaComplex p.snd :=
  rfl

theorem sigmaPieceSolidTorus_snd (p : SigmaPiece 2) :
    (sigmaPieceSolidTorus p).2 = sigmaCircle p.norm_fst :=
  rfl

/-- The coordinates `(u, w) = (y, x)` in `S¹ × S¹ ⊆ ℂ²` of a point `(x, y)` of the torus. -/
def sigmaCircles (a : SigmaTorus 2) : Circle × Circle :=
  (sigmaCircle a.norm_snd, sigmaCircle a.norm_fst)

theorem sigmaPieceSolidTorus_torus (a : SigmaTorus 2) :
    sigmaPieceSolidTorus a.val = SolidTorus.boundaryInclusion (sigmaCircles a) :=
  Prod.ext
    (Subtype.ext (by rw [coe_sigmaPieceSolidTorus_fst, SolidTorus.coe_boundaryInclusion_fst]; rfl))
    (by rw [sigmaPieceSolidTorus_snd, SolidTorus.boundaryInclusion_snd]; rfl)

/-- **`φ` is the twist `sigmaTwist 1`** in the coordinates `(u, w) = (y, x)`. -/
theorem sigmaCircles_sigmaPhi (a : SigmaTorus 2) :
    sigmaCircles (sigmaPhi 2 a) = sigmaTwist 1 (sigmaCircles a) := by
  rw [sigmaTwist_one]
  refine Prod.ext (Circle.ext ?_) (Circle.ext ?_)
  · simp [sigmaCircles]
  · simp only [sigmaCircles, coe_sigmaCircle, sigmaPhi_fst, Circle.coe_mul, Circle.coe_pow,
      Circle.coe_inv_eq_conj]
    exact sigmaComplex_sigmaTheta a.norm_fst _

/-- **`φ^k` is the twist `sigmaTwist k`** in the coordinates `(u, w) = (y, x)`: the linear map
of matrix `[[k+1, -k], [k, 1-k]]` of `S¹ × S¹`. -/
theorem sigmaCircles_sigmaPhi_zpow (k : ℤ) (a : SigmaTorus 2) :
    sigmaCircles ((sigmaPhi 2 ^ k) a) = sigmaTwist k (sigmaCircles a) := by
  have hinv : ∀ b : SigmaTorus 2,
      sigmaCircles ((sigmaPhi 2)⁻¹ b) = sigmaTwist (-1) (sigmaCircles b) := by
    intro b
    have h := sigmaCircles_sigmaPhi ((sigmaPhi 2)⁻¹ b)
    rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h
    rw [h, ← sigmaTwist_add, neg_add_cancel, sigmaTwist_zero, Homeomorph.inv_apply]
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ m ih =>
      rw [zpow_add_one, Homeomorph.mul_apply, ih, sigmaCircles_sigmaPhi, ← sigmaTwist_add]
  | pred m ih =>
      rw [zpow_sub_one, Homeomorph.mul_apply, ih, hinv, ← sigmaTwist_add, ← sub_eq_add_neg]

/-- **`Σ_k^3 ≅ L(k, 1)`** for `k ≥ 1` (Bredon, pp. 53 and 260): the lens space as a quotient of `S³`
is the union `Σ_k^3` of two copies of `S¹ × D²`. -/
theorem nonempty_homeomorph_sigmaSpace_lensSpace (k : ℕ) [NeZero k] :
    Nonempty (SigmaSpace 2 k ≃ₜ LensSpace k ![1, 1]) := by
  refine nonempty_homeomorph_lensSpace_of_adjunction k sigmaPieceSolidTorus sigmaPieceSolidTorus
    (fun p => ?_) fun a c hc => ?_
  · change ‖(p : SigmaPiece 2).snd‖ = 1 ↔ _
    rw [coe_sigmaPieceSolidTorus_fst, LinearIsometryEquiv.norm_map]
  · set a' := SigmaTorus.ofMem a.1 a.2
    have hac : sigmaCircles a' = c := by
      have h := (sigmaPieceSolidTorus_torus a').symm.trans hc
      have h1 := congrArg (fun x : SolidTorus => (x.1 : ℂ)) h
      have h2 := congrArg Prod.snd h
      simp only [SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd] at h1 h2
      exact Prod.ext (Circle.ext h1) h2
    show sigmaPieceSolidTorus ((sigmaPhi 2 ^ (k : ℤ)) a').val = _
    rw [← hac, ← sigmaCircles_sigmaPhi_zpow]
    exact sigmaPieceSolidTorus_torus _

/-- **`H₁(Σ_k^3; ℤ) ≅ ℤ_k`** for `k ≥ 1`. -/
theorem nonempty_addEquiv_singularH₁_sigmaSpace (k : ℕ) [NeZero k] :
    Nonempty (SingularH₁ (SigmaSpace 2 k) ≃+ ZMod k) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigmaSpace_lensSpace k
  obtain ⟨f⟩ := nonempty_addEquiv_singularH₁_lensSpace k le_rfl (![1, 1] : Fin 2 → (ZMod k)ˣ)
  exact ⟨(SingularH₁.addEquivOfHomeomorph e).trans f⟩

/-! ### The case `k = 0`: `Σ_0^3 ≅ S¹ × S²` -/

/-- The two hemispheres: `(u, w) ↦ (w, (u, s √(1 - |u|²))) ∈ S¹ × S²`, `s = ±1`. -/
def solidTorusHemisphere (s : ℝ) (hs : s ^ 2 = 1) :
    C(SolidTorus, Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := (x.2, ⟨WithLp.toLp 2 ![(x.1 : ℂ).re, (x.1 : ℂ).im, s * √(1 - ‖(x.1 : ℂ)‖ ^ 2)], by
    have h1 : ‖(x.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.1.2
    have h2 : 0 ≤ 1 - ‖(x.1 : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (x.1 : ℂ)]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    change ‖(x.1 : ℂ).re‖ ^ 2 + ‖(x.1 : ℂ).im‖ ^ 2 + ‖s * √(1 - ‖(x.1 : ℂ)‖ ^ 2)‖ ^ 2 = 1
    have h3 : ‖(x.1 : ℂ)‖ ^ 2 = (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, mul_pow,
      Real.sq_sqrt h2, hs, h3]
    ring⟩)
  continuous_toFun := by
    refine continuous_snd.prodMk (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).pow 2)))

theorem solidTorusHemisphere_apply_snd_two (s : ℝ) (hs : s ^ 2 = 1) (x : SolidTorus) :
    ((solidTorusHemisphere s hs x).2 : EuclideanSpace ℝ (Fin 3)) 2 =
      s * √(1 - ‖(x.1 : ℂ)‖ ^ 2) :=
  rfl

theorem solidTorusHemisphere_injective (s : ℝ) (hs : s ^ 2 = 1) :
    Injective (solidTorusHemisphere s hs) := by
  intro x y h
  have h0 := congrArg (fun p => (p.2 : EuclideanSpace ℝ (Fin 3)) 0) h
  have h1 := congrArg (fun p => (p.2 : EuclideanSpace ℝ (Fin 3)) 1) h
  simp only [solidTorusHemisphere, ContinuousMap.coe_mk] at h0 h1
  exact Prod.ext (Subtype.ext (Complex.ext h0 h1)) (congrArg Prod.fst h)

/-- **The double of a solid torus is `S¹ × S²`.** Let `Y ∪_f X` be an adjunction space of two
solid tori: homeomorphisms `X ≅ D² × S¹` and `Y ≅ D² × S¹` carry `A` to the boundary torus, and
`f` is the identity of the boundary tori. Then `Y ∪_f X` is homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_adjunction {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {f : A → Y} (eX : X ≃ₜ SolidTorus) (eY : Y ≃ₜ SolidTorus)
    (hA : ∀ x, x ∈ A ↔ ‖((eX x).1 : ℂ)‖ = 1) (hf : ∀ a : A, eY (f a) = eX a) :
    Nonempty (AdjunctionSpace A f ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : CompactSpace X := eX.symm.compactSpace
  have : CompactSpace Y := eY.symm.compactSpace
  let p := (solidTorusHemisphere (-1) (by norm_num)).comp ⟨eX, eX.continuous⟩
  let q := (solidTorusHemisphere 1 (by norm_num)).comp ⟨eY, eY.continuous⟩
  have hpq : ∀ a : A, p a = q (f a) := by
    intro a
    have ha : ‖((eX a).1 : ℂ)‖ = 1 := (hA a).1 a.2
    simp only [p, q, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf a]
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [solidTorusHemisphere, ha]
  refine ⟨AdjunctionSpace.homeomorphOfDesc p q hpq
    ⟨AdjunctionSpace.injective_desc p q hpq
      ((solidTorusHemisphere_injective 1 (by norm_num)).comp eY.injective)
      ((solidTorusHemisphere_injective (-1) (by norm_num)).comp eX.injective).injOn
      fun x hx y h => hx ?_,
    AdjunctionSpace.surjective_desc p q hpq fun t => ?_⟩⟩
  · have h2 := congrArg (fun t => (t.2 : EuclideanSpace ℝ (Fin 3)) 2) h
    simp only [p, q, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      solidTorusHemisphere_apply_snd_two] at h2
    have hle : ‖((eX x).1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (eX x).1.2
    have h3 : √(1 - ‖((eX x).1 : ℂ)‖ ^ 2) = 0 := by
      nlinarith [Real.sqrt_nonneg (1 - ‖((eX x).1 : ℂ)‖ ^ 2),
        Real.sqrt_nonneg (1 - ‖((eY y).1 : ℂ)‖ ^ 2)]
    rw [Real.sqrt_eq_zero'] at h3
    exact (hA x).2 (le_antisymm hle (by nlinarith [norm_nonneg ((eX x).1 : ℂ)]))
  · obtain ⟨w, v⟩ := t
    have hv : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hv
    simp only [Real.norm_eq_abs, sq_abs] at hv
    set a := (v : EuclideanSpace ℝ (Fin 3)) 0
    set b := (v : EuclideanSpace ℝ (Fin 3)) 1
    set c := (v : EuclideanSpace ℝ (Fin 3)) 2
    have hu : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      ring
    have hu1 : ‖(⟨a, b⟩ : ℂ)‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), hu]
      nlinarith
    have hsq : √(1 - ‖(⟨a, b⟩ : ℂ)‖ ^ 2) = |c| := by
      rw [hu, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    let x : SolidTorus := (⟨⟨a, b⟩, mem_closedBall_zero_iff.2 hu1⟩, w)
    have key : ∀ (s : ℝ) (hs : s ^ 2 = 1), s * |c| = c →
        solidTorusHemisphere s hs x = (w, v) := by
      intro s hs hsc
      refine Prod.ext rfl (Subtype.ext ?_)
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact (congrArg (s * ·) hsq).trans hsc
    rcases le_or_gt c 0 with hc | hc
    · exact .inl ⟨eX.symm x, by
        simpa [p] using key (-1) (by norm_num) (by rw [abs_of_nonpos hc]; ring)⟩
    · exact .inr ⟨eY.symm x, by
        simpa [q] using key 1 (by norm_num) (by rw [abs_of_pos hc]; ring)⟩

/-- **`Σ_0^3 ≅ S¹ × S²`.** -/
theorem nonempty_homeomorph_sigmaSpace_zero :
    Nonempty (SigmaSpace 2 0 ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_circle_prod_sphere_of_adjunction sigmaPieceSolidTorus sigmaPieceSolidTorus
    (fun p => by
      change ‖(p : SigmaPiece 2).snd‖ = 1 ↔ _
      rw [coe_sigmaPieceSolidTorus_fst, LinearIsometryEquiv.norm_map])
    fun a => by
      change sigmaPieceSolidTorus ((sigmaPhi 2 ^ (0 : ℤ)) (SigmaTorus.ofMem a.1 a.2)).val = _
      rw [zpow_zero]
      rfl

/-- **`H₁(Σ_0^3; ℤ) ≅ ℤ`.** -/
theorem nonempty_addEquiv_singularH₁_sigmaSpace_zero :
    Nonempty (SingularH₁ (SigmaSpace 2 0) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigmaSpace_zero
  obtain ⟨f⟩ := nonempty_addEquiv_singularH₁_circle_prod_sphere (m := 2) le_rfl
  exact ⟨(SingularH₁.addEquivOfHomeomorph e).trans f⟩

end TopComb
