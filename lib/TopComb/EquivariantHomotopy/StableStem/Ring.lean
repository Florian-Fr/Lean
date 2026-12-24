module

public import TopComb.EquivariantHomotopy.StableStem.SphereMaps

/-!
# The ring of stable self-maps of `S⁰`

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 155–156. The abelian group
`ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)` is a commutative ring with unit. The product of the elements represented by
`f, g : S^V → S^V` is represented by the composite `f ∘ g`, and the product of the elements
represented by `f : S^U → S^U` and `g : S^V → S^V` is represented by the smash product
`f ∧ g : S^{U ⊕ V} → S^{U ⊕ V}`.

* `TopComb.stemClass_comp`, `TopComb.stemClass_smash`: the two descriptions of the product.
* `TopComb.sphereSum`, `TopComb.stemClass_sphereSum`: the sum of two self-maps of `S^{ℂ ⊕ V}`.
* `TopComb.StableStem.instCommRing`: the ring `ω₀ᴳ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] {U V V' W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

/-! ### The product -/

theorem stemClass_id_smash_comp (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f g : SphereSelfMap G V) :
    stemClass ((sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f).comp
      (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) g)) = stemClass (f.comp g) :=
  (congrArg stemClass
    (sphereSmash_comp (φ.restrictScalars ℝ) hφ (.id G ∞) (.id G ∞) f g)).symm.trans
    (stemClass_id_smash φ hφ (f.comp g))

theorem stemClass_smash_id_comp (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f g : SphereSelfMap G U) :
    stemClass ((sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞)).comp
      (sphereSmash (φ.restrictScalars ℝ) hφ g (.id G ∞))) = stemClass (f.comp g) :=
  (congrArg stemClass
    (sphereSmash_comp (φ.restrictScalars ℝ) hφ f g (.id G ∞) (.id G ∞))).symm.trans
    (stemClass_smash_id φ hφ (f.comp g))

theorem stemClass_comp_congr_same {f f' g g' : SphereSelfMap G V}
    (h : stemClass f = stemClass f') (h' : stemClass g = stemClass g') :
    stemClass (f.comp g) = stemClass (f'.comp g') := by
  obtain ⟨U, hU⟩ := stemClass_eq_iff.1 h
  obtain ⟨U', hU'⟩ := stemClass_eq_iff.1 h'
  have h1 := stemClass_id_smash_comp (LinearEquiv.refl ℂ (U.Space × V)) (fun (_ : G) _ ↦ rfl)
  have h2 := stemClass_id_smash_comp (LinearEquiv.refl ℂ (U'.Space × V)) (fun (_ : G) _ ↦ rfl)
  refine (h1 f g).symm.trans (Eq.trans ?_ ((h1 f' g).trans ?_))
  · exact stemClass_eq_of_homotopic (hU.comp (.refl _))
  · refine (h2 f' g).symm.trans (Eq.trans ?_ (h2 f' g'))
    exact stemClass_eq_of_homotopic ((PointedEquivariantHomotopic.refl _).comp hU')

/-- **Composition is well defined on `ω₀ᴳ`**: the class of `f ∘ g` depends only on the classes of
`f` and `g`. -/
theorem stemClass_comp_congr {f g : SphereSelfMap G V} {f' g' : SphereSelfMap G V'}
    (h : stemClass f = stemClass f') (h' : stemClass g = stemClass g') :
    stemClass (f.comp g) = stemClass (f'.comp g') := by
  have hr : ∀ (k : G) p, LinearEquiv.refl ℂ (V' × V) (k • p) =
    k • LinearEquiv.refl ℂ (V' × V) p := fun _ _ ↦ rfl
  refine (stemClass_id_smash_comp _ hr f g).symm.trans
    (Eq.trans ?_ (stemClass_smash_id_comp _ hr f' g'))
  exact stemClass_comp_congr_same
    ((stemClass_id_smash _ hr f).trans (h.trans (stemClass_smash_id _ hr f').symm))
    ((stemClass_id_smash _ hr g).trans (h'.trans (stemClass_smash_id _ hr g').symm))

/-- Two elements of `ω₀ᴳ` are represented by self-maps of the same sphere `S^{ℂ ⊕ V}`. -/
theorem exists_common_stemClass (z w : StableStem G) :
    ∃ (M : ComplexModule G) (f g : SphereSelfMap G (TrivialLine G × M.Space)),
      stemClass f = z ∧ stemClass g = w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := StableClasses.exists_common₂ z w
  obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq c
  obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq d
  have h := stemClass_id_smash (LinearEquiv.refl ℂ (TrivialLine G × M.Space))
    (fun (_ : G) _ ↦ rfl)
  exact ⟨M, _, _, h f, h g⟩

/-- Three elements of `ω₀ᴳ` are represented by self-maps of the same sphere `S^{ℂ ⊕ V}`. -/
theorem exists_common_stemClass₃ (z₁ z₂ z₃ : StableStem G) :
    ∃ (M : ComplexModule G) (f₁ f₂ f₃ : SphereSelfMap G (TrivialLine G × M.Space)),
      stemClass f₁ = z₁ ∧ stemClass f₂ = z₂ ∧ stemClass f₃ = z₃ := by
  obtain ⟨M, c₁, c₂, c₃, rfl, rfl, rfl⟩ := StableClasses.exists_common₃ z₁ z₂ z₃
  obtain ⟨f₁, rfl⟩ := exists_smashZeroClass_eq c₁
  obtain ⟨f₂, rfl⟩ := exists_smashZeroClass_eq c₂
  obtain ⟨f₃, rfl⟩ := exists_smashZeroClass_eq c₃
  have h := stemClass_id_smash (LinearEquiv.refl ℂ (TrivialLine G × M.Space))
    (fun (_ : G) _ ↦ rfl)
  exact ⟨M, _, _, _, h f₁, h f₂, h f₃⟩

namespace StableStem

/-- The product of two elements of `ω₀ᴳ` is represented by the composite of representatives. -/
instance : Mul (StableStem G) where
  mul z w := stemClass ((exists_common_stemClass z w).choose_spec.choose.comp
    (exists_common_stemClass z w).choose_spec.choose_spec.choose)

/-- The unit of `ω₀ᴳ` is represented by the identity. -/
instance : One (StableStem G) := ⟨stemClass (.id G ∞ : SphereSelfMap G (TrivialLine G))⟩

end StableStem

/-- **The product by composition** (tom Dieck, p. 156): for `f, g : S^V → S^V` the map `f ∘ g`
represents the product of the elements represented by `f` and `g`. -/
theorem stemClass_comp (f g : SphereSelfMap G V) :
    stemClass (f.comp g) = stemClass f * stemClass g := by
  have h :=
    (exists_common_stemClass (stemClass f) (stemClass g)).choose_spec.choose_spec.choose_spec
  exact stemClass_comp_congr h.1.symm h.2.symm

/-- **The product by smash products** (tom Dieck, p. 156): for `f : S^U → S^U` and `g : S^V → S^V`
the map `f ∧ g : S^{U ⊕ V} → S^{U ⊕ V}` represents the product of the elements represented by `f`
and `g`. -/
theorem stemClass_smash (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) (g : SphereSelfMap G V) :
    stemClass (sphereSmash (φ.restrictScalars ℝ) hφ f g) = stemClass f * stemClass g := by
  refine (congrArg stemClass
    (sphereSmash_comp (φ.restrictScalars ℝ) hφ f (.id G ∞) (.id G ∞) g)).trans ?_
  rw [stemClass_comp]
  exact congrArg₂ (· * ·) (stemClass_smash_id φ hφ f) (stemClass_id_smash φ hφ g)

/-- The smash product also represents the product in the other order. -/
theorem stemClass_smash' (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) (g : SphereSelfMap G V) :
    stemClass (sphereSmash (φ.restrictScalars ℝ) hφ f g) = stemClass g * stemClass f := by
  refine (congrArg stemClass
    (sphereSmash_comp (φ.restrictScalars ℝ) hφ (.id G ∞) f g (.id G ∞))).trans ?_
  rw [stemClass_comp]
  exact congrArg₂ (· * ·) (stemClass_id_smash φ hφ g) (stemClass_smash_id φ hφ f)

/-- The identity of `S^V` represents the unit, for all `V`. -/
theorem stemClass_id : stemClass (.id G ∞ : SphereSelfMap G V) = 1 := by
  have hr : ∀ (k : G) p, LinearEquiv.refl ℂ (TrivialLine G × V) (k • p) =
    k • LinearEquiv.refl ℂ (TrivialLine G × V) p := fun _ _ ↦ rfl
  exact (stemClass_id_smash _ hr (.id G ∞)).symm.trans (stemClass_smash_id _ hr (.id G ∞))

/-! ### The sum -/

section Sum

omit [SMulCommClass G ℂ V]

/-- **The sum** of two pointed self-maps `f`, `g` of `S^{ℂ ⊕ V}`: the composite of the pinch map in
the direction of the real axis of `ℂ` with the map given by `f` and `g`. -/
def sphereSum (f g : SphereSelfMap G (TrivialLine G × V)) : SphereSelfMap G (TrivialLine G × V) :=
  ofSmashZero (pinchAdd (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base (smashZeroMap f)
    (smashZeroMap g))

theorem sphereSum_of_right (f g : SphereSelfMap G (TrivialLine G × V))
    {z : OnePoint (TrivialLine G × V)} (h : (complexPinch G V).right.1 z = ∞) :
    (sphereSum f g).1 z = f.1 ((complexPinch G V).left.1 z) :=
  congrArg smashZeroOut.1 (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty
    Smash.smul_base (smashZeroMap f) (smashZeroMap g) h (zeroPoint G))

theorem sphereSum_of_left (f g : SphereSelfMap G (TrivialLine G × V))
    {z : OnePoint (TrivialLine G × V)} (h : (complexPinch G V).left.1 z = ∞) :
    (sphereSum f g).1 z = g.1 ((complexPinch G V).right.1 z) :=
  congrArg smashZeroOut.1 (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty
    Smash.smul_base (smashZeroMap f) (smashZeroMap g) h (zeroPoint G))

theorem smashZeroClass_sphereSum (f g : SphereSelfMap G (TrivialLine G × V)) :
    smashZeroClass (sphereSum f g) = smashZeroClass f + smashZeroClass g :=
  congrArg PointedEquivariantHomotopyClasses.mk (smashZeroMap_ofSmashZero _)

/-- Composition from the left is additive. -/
theorem comp_sphereSum (k f g : SphereSelfMap G (TrivialLine G × V)) :
    k.comp (sphereSum f g) = sphereSum (k.comp f) (k.comp g) := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  rcases (complexPinch G V).disj z with h | h
  · exact (congrArg k.1 (sphereSum_of_left f g h)).trans
      (sphereSum_of_left (k.comp f) (k.comp g) h).symm
  · exact (congrArg k.1 (sphereSum_of_right f g h)).trans
      (sphereSum_of_right (k.comp f) (k.comp g) h).symm

end Sum

/-- The sum of two self-maps of `S^{ℂ ⊕ V}` represents the sum in `ω₀ᴳ`. -/
theorem stemClass_sphereSum (f g : SphereSelfMap G (TrivialLine G × V)) :
    stemClass (sphereSum f g) = stemClass f + stemClass g :=
  (congrArg stableClass (smashZeroClass_sphereSum f g)).trans (stableClass_add _ _)

/-- The constant map represents zero. -/
theorem stemClass_const :
    stemClass (.const ∞ onePoint_smul_infty : SphereSelfMap G V) = 0 := by
  have h : smashZeroMap (.const ∞ onePoint_smul_infty : SphereSelfMap G V) =
      .const Smash.base Smash.smul_base := Smash.map_ext fun _ x ↦ Smash.mk_left x
  exact (congrArg (fun F ↦ stableClass (PointedEquivariantHomotopyClasses.mk F)) h).trans
    stableClass_zeroClass

namespace StableStem

/-- The product of `ω₀ᴳ` is commutative: `f ∧ g` represents both products. -/
protected theorem mul_comm (z w : StableStem G) : z * w = w * z := by
  obtain ⟨M, f, g, rfl, rfl⟩ := exists_common_stemClass z w
  have hr : ∀ (k : G) p, LinearEquiv.refl ℂ
    ((TrivialLine G × M.Space) × (TrivialLine G × M.Space)) (k • p) = k • LinearEquiv.refl ℂ
      ((TrivialLine G × M.Space) × (TrivialLine G × M.Space)) p := fun _ _ ↦ rfl
  exact (stemClass_smash _ hr f g).symm.trans (stemClass_smash' _ hr f g)

/-- The product of `ω₀ᴳ` is distributive. -/
protected theorem mul_add (z x y : StableStem G) : z * (x + y) = z * x + z * y := by
  obtain ⟨M, k, f, g, rfl, rfl, rfl⟩ := exists_common_stemClass₃ z x y
  rw [← stemClass_sphereSum, ← stemClass_comp, comp_sphereSum, stemClass_sphereSum,
    stemClass_comp, stemClass_comp]

/-- The class of the identity is a unit of `ω₀ᴳ`. -/
protected theorem one_mul (z : StableStem G) : 1 * z = z := by
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  rw [← stemClass_id (V := M.Space), ← stemClass_comp]
  rfl

/-- The product with the class of the constant map is zero. -/
protected theorem mul_zero (z : StableStem G) : z * 0 = 0 := by
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  rw [← stemClass_const (V := M.Space), ← stemClass_comp]
  exact congrArg stemClass (Subtype.ext (EquivariantMap.ext fun _ ↦ f.2))

/-- **The commutative ring `ω₀ᴳ`** (T. tom Dieck, *Transformation Groups*, pp. 155–156). The
product is given by composition, or equivalently by smash products, of representatives. -/
instance instCommRing : CommRing (StableStem G) where
  __ := (inferInstance : AddCommGroup (StableStem G))
  mul_assoc z₁ z₂ z₃ := by
    obtain ⟨M, f, g, h, rfl, rfl, rfl⟩ := exists_common_stemClass₃ z₁ z₂ z₃
    rw [← stemClass_comp, ← stemClass_comp, ← stemClass_comp, ← stemClass_comp]
    rfl
  mul_comm := StableStem.mul_comm
  one_mul := StableStem.one_mul
  mul_one z := (StableStem.mul_comm z 1).trans (StableStem.one_mul z)
  left_distrib := StableStem.mul_add
  right_distrib x y z := by rw [StableStem.mul_comm, StableStem.mul_add,
    StableStem.mul_comm z, StableStem.mul_comm z]
  mul_zero := StableStem.mul_zero
  zero_mul z := (StableStem.mul_comm 0 z).trans (StableStem.mul_zero z)

end StableStem

end TopComb
