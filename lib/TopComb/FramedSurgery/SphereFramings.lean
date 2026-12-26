module

public import TopComb.FramedSurgery.Operation
public import TopComb.FramedSurgery.FramingUnion
public import TopComb.FramedSurgery.CollarFrames

@[expose] public section

/-!
# The framings of `Sⁱ × ℝˡ⁺¹` and `ℝⁱ⁺¹ × Sˡ`

Let `V` be a real vector space with `ℓ : V → ℝ` and `ℓ(v₁) = 1`. The normal vectors of the unit
spheres give the framings

* `(ξ, β, v) ↦ (ξ + ℓ(v) x, β, v - ℓ(v) v₁)` of `Sⁱ × ℝˡ⁺¹` at `(x, b)`,
* `(α, η, v) ↦ (α, η - ℓ(v) y, v - ℓ(v) v₁)` of `ℝⁱ⁺¹ × Sˡ` at `(a, y)`

with values in `ℝⁱ⁺¹ ⊕ ℝˡ⁺¹ ⊕ ker ℓ`.

* `TopComb.FramedSurgery.coreFraming`, `TopComb.FramedSurgery.cocoreFraming`: these framings;
* `TopComb.FramedSurgery.planeRotation`: the rotations in the plane of two unit vectors;
* `TopComb.FramedSurgery.cocoreFraming_polarMap`: under `(x, t y) ↦ (t x, y)` the framings differ
  at the points with `t = 1` by the rotation by a right angle in the plane of `x` and `y`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module Bundle

open scoped ContDiff Manifold EuclideanSpace RealInnerProductSpace

namespace TopComb.FramedSurgery

/-- The space `ℝⁿ⁺¹` that contains the sphere `Sⁿ`. -/
abbrev Ambient (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

section Tangent

variable {n : ℕ}

/-- The inclusion `T_x Sⁿ → ℝⁿ⁺¹` of the tangent space. -/
def sphereTangent (x : UnitSphere n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Ambient n :=
  (mvfderiv (𝓡 n) ((↑) : UnitSphere n → Ambient n) x).toLinearMap

theorem inner_sphereTangent (x : UnitSphere n) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪(x : Ambient n), sphereTangent x ξ⟫ = 0 := by
  have h1 : sphereTangent x ξ ∈ (ℝ ∙ (x : Ambient n))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (E := Ambient n) (n := n) x]
    exact ⟨ξ, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1

theorem inner_self_unit (x : UnitSphere n) : ⟪(x : Ambient n), (x : Ambient n)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- The tangent space and the normal vector span `ℝⁿ⁺¹`. -/
theorem exists_sphereTangent_eq (x : UnitSphere n) (w : Ambient n) :
    ∃ ξ, sphereTangent x ξ = w - ⟪(x : Ambient n), w⟫ • (x : Ambient n) := by
  have h1 : w - ⟪(x : Ambient n), w⟫ • (x : Ambient n) ∈ (ℝ ∙ (x : Ambient n))ᗮ := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    rw [inner_sub_right, inner_smul_right, inner_self_unit, mul_one, sub_self]
  rw [← range_mvfderiv_subtypeVal (E := Ambient n) (n := n) x] at h1
  exact h1

theorem injective_sphereTangent (x : UnitSphere n) : Injective (sphereTangent x) :=
  injective_mvfderiv_subtypeVal_sphere x

/-- The vector part of a tangent vector of a vector space. -/
theorem continuous_vectorTangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous fun e : TangentBundle 𝓘(ℝ, E) E ↦ (e.2 : E) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous

theorem continuous_sphereTangent :
    Continuous fun e : TangentBundle (𝓡 n) (UnitSphere n) ↦ sphereTangent e.proj e.2 :=
  continuous_vectorTangent.comp
    ((contMDiff_coe_sphere (n := n) (E := Ambient n) (m := 1)).continuous_tangentMap le_rfl)

end Tangent

variable {i l : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The space `ℝⁱ⁺¹ ⊕ ℝˡ⁺¹ ⊕ ker ℓ` of values of the framings. -/
abbrev FrameSpace (i l : ℕ) (f : V →ₗ[ℝ] ℝ) : Type := Ambient i × Ambient l × LinearMap.ker f

/-- The projection `v ↦ v - ℓ(v) v₁` of `V` onto the kernel of `ℓ`. -/
def kerProj (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) : V →ₗ[ℝ] LinearMap.ker f :=
  (LinearMap.id - f.smulRight v₁).codRestrict _ fun v ↦ by simp [hf]

theorem coe_kerProj (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (v : V) :
    (kerProj f hf v : V) = v - f v • v₁ := rfl

theorem kerProj_eq_zero (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) {v v' : V}
    (h : kerProj f hf v = kerProj f hf v') (h' : f v = f v') : v = v' := by
  have h1 := congrArg Subtype.val h
  rw [coe_kerProj, coe_kerProj, h'] at h1
  exact sub_left_injective h1

theorem exists_kerProj_eq (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (κ : LinearMap.ker f) (s : ℝ) :
    ∃ v, f v = s ∧ kerProj f hf v = κ := by
  have h1 : f (κ + s • v₁) = s := by
    rw [map_add, κ.2, map_smul, hf, smul_eq_mul, mul_one, zero_add]
  refine ⟨κ + s • v₁, h1, Subtype.ext ?_⟩
  rw [coe_kerProj, h1, add_sub_cancel_right]

/-- **The framing of** `Sⁱ × ℝˡ⁺¹`: `(ξ, β, v) ↦ (ξ + ℓ(v) x, β, v - ℓ(v) v₁)` at `(x, b)`. -/
def coreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i) :
    (EuclideanSpace ℝ (Fin i) × Ambient l) × V →ₗ[ℝ] FrameSpace i l f where
  toFun z := (sphereTangent x z.1.1 + f z.2 • (x : Ambient i), z.1.2, kerProj f hf z.2)
  map_add' z z' := by
    refine Prod.ext ?_ (Prod.ext rfl (map_add _ _ _))
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' c z := by
    refine Prod.ext ?_ (Prod.ext rfl (map_smul _ _ _))
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul]

/-- **The framing of** `ℝⁱ⁺¹ × Sˡ`: `(α, η, v) ↦ (α, η - ℓ(v) y, v - ℓ(v) v₁)` at `(a, y)`. -/
def cocoreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (y : UnitSphere l) :
    (Ambient i × EuclideanSpace ℝ (Fin l)) × V →ₗ[ℝ] FrameSpace i l f where
  toFun z := (z.1.1, sphereTangent y z.1.2 - f z.2 • (y : Ambient l), kerProj f hf z.2)
  map_add' z z' := by
    refine Prod.ext rfl (Prod.ext ?_ (map_add _ _ _))
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' c z := by
    refine Prod.ext rfl (Prod.ext ?_ (map_smul _ _ _))
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply, smul_sub,
      smul_smul]

theorem bijective_coreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i) :
    Bijective (coreFraming (l := l) f hf x) := by
  constructor
  · rintro ⟨⟨ξ, β⟩, v⟩ ⟨⟨ξ', β'⟩, v'⟩ h
    obtain ⟨h1, h2, h3⟩ : sphereTangent x ξ + f v • (x : Ambient i) =
        sphereTangent x ξ' + f v' • (x : Ambient i) ∧ β = β' ∧ kerProj f hf v = kerProj f hf v' :=
      ⟨congrArg Prod.fst h, congrArg (fun q ↦ q.2.1) h, congrArg (fun q ↦ q.2.2) h⟩
    have h4 := congrArg (fun w ↦ ⟪(x : Ambient i), w⟫) h1
    simp only [inner_add_right, inner_sphereTangent, inner_smul_right, inner_self_unit, mul_one,
      zero_add] at h4
    rw [h4] at h1
    rw [injective_sphereTangent x (add_right_cancel h1), h2, kerProj_eq_zero f hf h3 h4]
  · rintro ⟨w, β, κ⟩
    obtain ⟨ξ, hξ⟩ := exists_sphereTangent_eq x w
    obtain ⟨v, hv, hκ⟩ := exists_kerProj_eq f hf κ ⟪(x : Ambient i), w⟫
    refine ⟨((ξ, β), v), Prod.ext ?_ (Prod.ext rfl hκ)⟩
    change sphereTangent x ξ + f v • (x : Ambient i) = w
    rw [hξ, hv, sub_add_cancel]

theorem bijective_cocoreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (y : UnitSphere l) :
    Bijective (cocoreFraming (i := i) f hf y) := by
  constructor
  · rintro ⟨⟨α, η⟩, v⟩ ⟨⟨α', η'⟩, v'⟩ h
    obtain ⟨h2, h1, h3⟩ : α = α' ∧ sphereTangent y η - f v • (y : Ambient l) =
        sphereTangent y η' - f v' • (y : Ambient l) ∧ kerProj f hf v = kerProj f hf v' :=
      ⟨congrArg Prod.fst h, congrArg (fun q ↦ q.2.1) h, congrArg (fun q ↦ q.2.2) h⟩
    have h4 := congrArg (fun w ↦ ⟪(y : Ambient l), w⟫) h1
    simp only [inner_sub_right, inner_sphereTangent, inner_smul_right, inner_self_unit, mul_one,
      zero_sub, neg_inj] at h4
    rw [h4] at h1
    rw [injective_sphereTangent y (sub_left_injective h1), h2, kerProj_eq_zero f hf h3 h4]
  · rintro ⟨α, w, κ⟩
    obtain ⟨η, hη⟩ := exists_sphereTangent_eq y w
    obtain ⟨v, hv, hκ⟩ := exists_kerProj_eq f hf κ (-⟪(y : Ambient l), w⟫)
    refine ⟨((α, η), v), Prod.ext rfl (Prod.ext ?_ hκ)⟩
    change sphereTangent y η - f v • (y : Ambient l) = w
    rw [hη, hv, neg_smul, sub_neg_eq_add, sub_add_cancel]

variable [FiniteDimensional ℝ V]

/-- The framing of `Sⁱ × ℝˡ⁺¹` by the normal vector of the sphere. -/
theorem isFraming_coreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) :
    IsFraming (I := (𝓡 i).prod 𝓘(ℝ, Ambient l)) (V := V)
      fun p : UnitSphere i × Ambient l ↦ coreFraming f hf p.1 := by
  have h1 : Continuous f := f.continuous_of_finiteDimensional
  have h2 : Continuous (kerProj f hf) := (kerProj f hf).continuous_of_finiteDimensional
  refine ⟨fun p ↦ bijective_coreFraming f hf p.1, ?_⟩
  have h3 := (contMDiff_equivTangentBundleProd (n := 0) (I := 𝓡 i) (M := UnitSphere i)
    (I' := 𝓘(ℝ, Ambient l)) (M' := Ambient l)).continuous
  have h4 : Continuous fun e : TangentBundle (𝓡 i) (UnitSphere i) ↦ (e.proj : Ambient i) :=
    continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)
  have h5 := h3.comp (continuous_fst (Y := V))
  exact ((continuous_sphereTangent.comp h5.fst).add ((h1.comp continuous_snd).smul
    (h4.comp h5.fst))).prodMk ((continuous_vectorTangent.comp h5.snd).prodMk
      (h2.comp continuous_snd))

/-- The framing of `ℝⁱ⁺¹ × Sˡ` by the normal vector of the sphere. -/
theorem isFraming_cocoreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) :
    IsFraming (I := 𝓘(ℝ, Ambient i).prod (𝓡 l)) (V := V)
      fun q : Ambient i × UnitSphere l ↦ cocoreFraming f hf q.2 := by
  have h1 : Continuous f := f.continuous_of_finiteDimensional
  have h2 : Continuous (kerProj f hf) := (kerProj f hf).continuous_of_finiteDimensional
  refine ⟨fun p ↦ bijective_cocoreFraming f hf p.2, ?_⟩
  have h3 := (contMDiff_equivTangentBundleProd (n := 0) (I := 𝓘(ℝ, Ambient i)) (M := Ambient i)
    (I' := 𝓡 l) (M' := UnitSphere l)).continuous
  have h4 : Continuous fun e : TangentBundle (𝓡 l) (UnitSphere l) ↦ (e.proj : Ambient l) :=
    continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)
  have h5 := h3.comp (continuous_fst (Y := V))
  exact (continuous_vectorTangent.comp h5.fst).prodMk
    (((continuous_sphereTangent.comp h5.snd).sub ((h1.comp continuous_snd).smul
      (h4.comp h5.snd))).prodMk (h2.comp continuous_snd))

section Rotation

variable {K : Type} [AddCommGroup K] [Module ℝ K]

/-- The coordinates `⟨x, α⟩` and `⟨y, β⟩` in the plane of the unit vectors `x` and `y`, after a
rotation with cosine `c` and sine `s`. -/
def planeMap (x : UnitSphere i) (y : UnitSphere l) (c s : ℝ) :
    Ambient i × Ambient l × K →ₗ[ℝ] Ambient i × Ambient l × K where
  toFun z :=
    (z.1 + ((c - 1) * ⟪(x : Ambient i), z.1⟫ + s * ⟪(y : Ambient l), z.2.1⟫) • (x : Ambient i),
      z.2.1 + (-s * ⟪(x : Ambient i), z.1⟫ + (c - 1) * ⟪(y : Ambient l), z.2.1⟫) • (y : Ambient l),
      z.2.2)
  map_add' z z' := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      module
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      module
  map_smul' a z := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, RingHom.id_apply]
      module

theorem planeMap_planeMap (x : UnitSphere i) (y : UnitSphere l) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (z : Ambient i × Ambient l × K) : planeMap x y c (-s) (planeMap x y c s z) = z := by
  have h1 : ⟪(x : Ambient i), z.1 + ((c - 1) * ⟪(x : Ambient i), z.1⟫ +
      s * ⟪(y : Ambient l), z.2.1⟫) • (x : Ambient i)⟫ =
      c * ⟪(x : Ambient i), z.1⟫ + s * ⟪(y : Ambient l), z.2.1⟫ := by
    rw [inner_add_right, inner_smul_right, inner_self_unit]
    ring
  have h2 : ⟪(y : Ambient l), z.2.1 + (-s * ⟪(x : Ambient i), z.1⟫ +
      (c - 1) * ⟪(y : Ambient l), z.2.1⟫) • (y : Ambient l)⟫ =
      -s * ⟪(x : Ambient i), z.1⟫ + c * ⟪(y : Ambient l), z.2.1⟫ := by
    rw [inner_add_right, inner_smul_right, inner_self_unit]
    ring
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change z.1 + _ • (x : Ambient i) + ((c - 1) * ⟪(x : Ambient i), z.1 + _ • (x : Ambient i)⟫ +
      -s * ⟪(y : Ambient l), z.2.1 + _ • (y : Ambient l)⟫) • (x : Ambient i) = z.1
    rw [h1, h2, add_assoc, ← add_smul]
    convert add_zero z.1 using 2
    convert zero_smul ℝ (x : Ambient i) using 2
    linear_combination ⟪(x : Ambient i), z.1⟫ * h
  · change z.2.1 + _ • (y : Ambient l) + (- -s * ⟪(x : Ambient i), z.1 + _ • (x : Ambient i)⟫ +
      (c - 1) * ⟪(y : Ambient l), z.2.1 + _ • (y : Ambient l)⟫) • (y : Ambient l) = z.2.1
    rw [h1, h2, add_assoc, ← add_smul]
    convert add_zero z.2.1 using 2
    convert zero_smul ℝ (y : Ambient l) using 2
    linear_combination ⟪(y : Ambient l), z.2.1⟫ * h

/-- **The rotation by the angle** `t` in the plane of the unit vectors `x` of `ℝⁱ⁺¹` and `y` of
`ℝˡ⁺¹`. -/
def planeRotation (x : UnitSphere i) (y : UnitSphere l) (t : ℝ) :
    (Ambient i × Ambient l × K) ≃ₗ[ℝ] Ambient i × Ambient l × K where
  __ := planeMap x y (Real.cos t) (Real.sin t)
  invFun := planeMap x y (Real.cos t) (-Real.sin t)
  left_inv := planeMap_planeMap x y (Real.cos_sq_add_sin_sq t)
  right_inv z := by
    have h1 := planeMap_planeMap (K := K) x y (c := Real.cos t) (s := -Real.sin t)
      (by rw [neg_sq, Real.cos_sq_add_sin_sq]) z
    rwa [neg_neg] at h1

theorem planeRotation_apply (x : UnitSphere i) (y : UnitSphere l) (t : ℝ)
    (z : Ambient i × Ambient l × K) : planeRotation x y t z =
      (z.1 + ((Real.cos t - 1) * ⟪(x : Ambient i), z.1⟫ + Real.sin t * ⟪(y : Ambient l), z.2.1⟫) •
        (x : Ambient i), z.2.1 + (-Real.sin t * ⟪(x : Ambient i), z.1⟫ +
          (Real.cos t - 1) * ⟪(y : Ambient l), z.2.1⟫) • (y : Ambient l), z.2.2) := rfl

theorem planeRotation_zero (x : UnitSphere i) (y : UnitSphere l) :
    planeRotation (K := K) x y 0 = .refl ℝ _ := by
  refine LinearEquiv.ext fun z ↦ ?_
  rw [planeRotation_apply, Real.cos_zero, Real.sin_zero]
  simp

end Rotation

/-- **The rotations in the plane of two unit vectors** `x`, `y` depend continuously on `x`, `y` and
the angle. -/
theorem isContinuousFamily_planeRotation {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] :
    IsContinuousFamily fun p : (UnitSphere i × UnitSphere l) × ℝ ↦
      planeRotation (K := K) p.1.1 p.1.2 p.2 := by
  change Continuous fun q : ((UnitSphere i × UnitSphere l) × ℝ) × (Ambient i × Ambient l × K) ↦
    planeRotation q.1.1.1 q.1.1.2 q.1.2 q.2
  simp only [planeRotation_apply]
  fun_prop

section Transition

theorem hasFDerivAt_norm_unit (y : UnitSphere l) :
    HasFDerivAt (fun b : Ambient l ↦ ‖b‖) (innerSL ℝ (y : Ambient l)) (y : Ambient l) := by
  have h0 : ‖(y : Ambient l)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have h := (hasStrictFDerivAt_norm_sq (y : Ambient l)).hasFDerivAt.sqrt (by rw [h0]; norm_num)
  simp only [Real.sqrt_sq (norm_nonneg _), h0] at h
  convert h using 1
  ext z
  simp

theorem mdifferentiableAt_polarMap (x : UnitSphere i) (y : UnitSphere l) :
    MDifferentiableAt ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l)) (polarMap i l)
      (x, (y : Ambient l)) :=
  (contMDiffAt_polarMap (p := (x, (y : Ambient l)))
    (ne_zero_of_mem_unit_sphere y)).mdifferentiableAt (by simp)

/-- The derivative of a map `b ↦ g(b)` of the second factor. -/
theorem mvfderiv_comp_snd_unit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : UnitSphere i) (b : Ambient l) {g : Ambient l → F} {g' : Ambient l →L[ℝ] F}
    (hg : HasFDerivAt g g' b) (ξ : EuclideanSpace ℝ (Fin i)) (β : Ambient l) :
    mvfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (fun p : UnitSphere i × Ambient l ↦ g p.2) (x, b)
      (ξ, β) = g' β := by
  have h1 := (hg.hasMFDerivAt.comp (x, b) (hasMFDerivAt_snd (I := 𝓡 i) (I' := 𝓘(ℝ, Ambient l))
    (x, b))).mfderiv
  exact DFunLike.congr_fun h1 (ξ, β)

/-- The derivative of `(x, b) ↦ ‖b‖ x` at the points with `‖b‖ = 1`. -/
theorem mfderiv_polarMap_fst (x : UnitSphere i) (y : UnitSphere l)
    (ξ : EuclideanSpace ℝ (Fin i)) (β : Ambient l) :
    ((mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l)) (polarMap i l)
      (x, (y : Ambient l)) (ξ, β) : Ambient i × EuclideanSpace ℝ (Fin l))).1 =
      sphereTangent x ξ + ⟪(y : Ambient l), β⟫ • (x : Ambient i) := by
  have hn := hasFDerivAt_norm_unit y
  have h0 : ‖(y : Ambient l)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have d1 : MDifferentiableAt ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, ℝ)
      (fun p : UnitSphere i × Ambient l ↦ ‖p.2‖) (x, (y : Ambient l)) :=
    MDifferentiableAt.comp (x, (y : Ambient l)) (g := fun b : Ambient l ↦ ‖b‖) (f := Prod.snd)
      hn.differentiableAt.mdifferentiableAt mdifferentiableAt_snd
  have dc : MDifferentiableAt (𝓡 i) 𝓘(ℝ, Ambient i) ((↑) : UnitSphere i → Ambient i) x :=
    (contMDiff_coe_sphere (E := Ambient i) (n := i) (m := 1) x).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, Ambient i)
      (fun p : UnitSphere i × Ambient l ↦ (p.1 : Ambient i)) (x, (y : Ambient l)) :=
    dc.comp (x, (y : Ambient l)) mdifferentiableAt_fst
  have e2 : mvfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l))
      (fun p : UnitSphere i × Ambient l ↦ (p.1 : Ambient i)) (x, (y : Ambient l)) (ξ, β) =
      sphereTangent x ξ :=
    DFunLike.congr_fun (dc.hasMFDerivAt.comp (x, (y : Ambient l))
      (hasMFDerivAt_fst (I := 𝓡 i) (I' := 𝓘(ℝ, Ambient l)) (x, (y : Ambient l)))).mfderiv (ξ, β)
  have h1 := DFunLike.congr_fun (mvfderiv_fun_smul d1 d2) (ξ, β)
  have h2 := DFunLike.congr_fun ((hasMFDerivAt_fst (I := 𝓘(ℝ, Ambient i)) (I' := 𝓡 l)
    (polarMap i l (x, (y : Ambient l)))).comp (x, (y : Ambient l))
      (mdifferentiableAt_polarMap x y).hasMFDerivAt).mfderiv (ξ, β)
  refine h2.symm.trans (h1.trans ?_)
  change ‖(y : Ambient l)‖ • mvfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l))
    (fun p : UnitSphere i × Ambient l ↦ (p.1 : Ambient i)) (x, (y : Ambient l)) (ξ, β) +
      mvfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (fun p : UnitSphere i × Ambient l ↦ ‖p.2‖)
        (x, (y : Ambient l)) (ξ, β) • (x : Ambient i) = _
  rw [e2, h0, one_smul, mvfderiv_comp_snd_unit x (y : Ambient l) hn, innerSL_apply_apply]

/-- The derivative of `(x, b) ↦ b / ‖b‖` at the points with `‖b‖ = 1`. -/
theorem mfderiv_polarMap_snd (x : UnitSphere i) (y : UnitSphere l)
    (ξ : EuclideanSpace ℝ (Fin i)) (β : Ambient l) :
    sphereTangent y ((mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l))
      (polarMap i l) (x, (y : Ambient l)) (ξ, β) : Ambient i × EuclideanSpace ℝ (Fin l))).2 =
      β - ⟪(y : Ambient l), β⟫ • (y : Ambient l) := by
  have hn := hasFDerivAt_norm_unit y
  have h0 : ‖(y : Ambient l)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have hy : (y : Ambient l) ≠ 0 := ne_zero_of_mem_unit_sphere y
  have hq : (polarMap i l (x, (y : Ambient l))).2 = y := by
    have h := polarMap_smul x y one_pos
    rw [one_smul] at h
    rw [h]
  have dc : MDifferentiableAt (𝓡 l) 𝓘(ℝ, Ambient l) ((↑) : UnitSphere l → Ambient l)
      (polarMap i l (x, (y : Ambient l))).2 :=
    (contMDiff_coe_sphere (E := Ambient l) (n := l) (m := 1) _).mdifferentiableAt (by simp)
  have h2 := DFunLike.congr_fun ((dc.hasMFDerivAt.comp (polarMap i l (x, (y : Ambient l)))
    (hasMFDerivAt_snd (I := 𝓘(ℝ, Ambient i)) (I' := 𝓡 l) _)).comp (x, (y : Ambient l))
      (mdifferentiableAt_polarMap x y).hasMFDerivAt).mfderiv (ξ, β)
  have h3 : HasFDerivAt (fun b : Ambient l ↦ ‖b‖⁻¹ • b)
      (.id ℝ (Ambient l) - (innerSL ℝ (y : Ambient l)).smulRight (y : Ambient l))
      (y : Ambient l) := by
    have h := ((hasDerivAt_inv (by rw [h0]; norm_num)).comp_hasFDerivAt (y : Ambient l) hn).smul
      (hasFDerivAt_id (y : Ambient l))
    refine h.congr_fderiv ?_
    ext1 z
    simp [h0, sub_eq_add_neg]
  have h4 : (((↑) : UnitSphere l → Ambient l) ∘ Prod.snd) ∘ polarMap i l =ᶠ[𝓝 (x, (y : Ambient l))]
      fun p : UnitSphere i × Ambient l ↦ ‖p.2‖⁻¹ • p.2 := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hy] with p hp
    exact coe_radialDirection _ hp
  have h5 := (DFunLike.congr_fun h4.mfderiv_eq (ξ, β)).symm.trans h2
  have h6 := mvfderiv_comp_snd_unit x (y : Ambient l) h3 ξ β
  have h7 : ∀ z (η : EuclideanSpace ℝ (Fin l)), z = y → sphereTangent z η = sphereTangent y η := by
    rintro _ _ rfl
    rfl
  refine (h7 _ _ hq).symm.trans (h5.symm.trans (h6.trans ?_))
  simp

omit [FiniteDimensional ℝ V] in
/-- **The transition of the two framings.** At the points `(x, y)` with `‖y‖ = 1` the map
`(x, t y) ↦ (t x, y)` transforms the framing of `ℝⁱ⁺¹ × Sˡ` to the framing of `Sⁱ × ℝˡ⁺¹` followed
by the rotation by a right angle in the plane of `x` and `y`. -/
theorem cocoreFraming_polarMap (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i)
    (y : UnitSphere l) (ζ : EuclideanSpace ℝ (Fin i) × Ambient l) (v : V) :
    cocoreFraming f hf y (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l))
      (polarMap i l) (x, (y : Ambient l)) ζ, v) =
      planeRotation x y (Real.pi / 2) (coreFraming f hf x (ζ, v)) := by
  obtain ⟨ξ, β⟩ := ζ
  rw [planeRotation_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · refine (mfderiv_polarMap_fst x y ξ β).trans ?_
    change _ = sphereTangent x ξ + f v • (x : Ambient i) + ((0 - 1) * ⟪(x : Ambient i),
      sphereTangent x ξ + f v • (x : Ambient i)⟫ + 1 * ⟪(y : Ambient l), β⟫) • (x : Ambient i)
    rw [inner_add_right, inner_sphereTangent, inner_smul_right, inner_self_unit]
    module
  · refine (congrArg (· - f v • (y : Ambient l)) (mfderiv_polarMap_snd x y ξ β)).trans ?_
    change _ = β + (-1 * ⟪(x : Ambient i), sphereTangent x ξ + f v • (x : Ambient i)⟫ +
      (0 - 1) * ⟪(y : Ambient l), β⟫) • (y : Ambient l)
    rw [inner_add_right, inner_sphereTangent, inner_smul_right, inner_self_unit]
    module

end Transition

end TopComb.FramedSurgery
