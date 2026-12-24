module

public import TopComb.EquivariantHomotopy.AdmissibleStable.Restriction
public import TopComb.EquivariantHomotopy.StableStem.Ring

/-!
# The commutative ring of stable self-maps of `S⁰` over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the continuous
representations of a compact Lie group. The group

`ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)`

over `𝒜` (`TopComb.StableStemOver`) is a commutative ring with the composition as product (T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 155–156). Its elements are represented by
pointed `G`-maps `f : S^V → S^V`, `V ∈ 𝒜` (`TopComb.stemClassOver`), and two such maps represent the
same element if and only if they become homotopic after suspension in the class `𝒜`
(`TopComb.stemClassOver_eq_iff`).

* `TopComb.stemClassOver_comp`, `TopComb.stemClassOver_smash`: the product is represented by the
  composite and by the smash product.
* `TopComb.StableStemOver.inclusionRingHom`, `TopComb.StableStemOver.toStableStem`: the ring
  homomorphisms to the ring over a larger class and to the ring over all representations; the latter
  is an isomorphism for a discrete group (`TopComb.StableStemOver.discreteRingEquiv`).
* `TopComb.StableStemOver.resRingHom`: the ring homomorphism of a homomorphism of groups.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v v'

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem StableClassesOver

variable {G : Type v} [Group G] {𝒜 ℬ : AdmissibleReps G} {U V V' W : ComplexRep G}

variable (𝒜) in
/-- **The ring `ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)` over a class of representations** (T. tom Dieck, *Transformation
Groups*, p. 155). -/
abbrev StableStemOver : Type _ :=
  StableClassesOver 𝒜 (smul_infty_sphereZero G) (smul_infty_sphereZero G)

/-- **The element of `ω₀ᴳ` represented by** a pointed `G`-map `f : S^V → S^V`, `V ∈ 𝒜`. -/
def stemClassOver (hV : V ∈ 𝒜) (f : SphereSelfMap G V) : StableStemOver 𝒜 :=
  stableClassOver hV (smashZeroClass f)

theorem stemClassOver_eq_of_homotopic (hV : V ∈ 𝒜) {f f' : SphereSelfMap G V}
    (h : PointedEquivariantHomotopic f f') : stemClassOver hV f = stemClassOver hV f' :=
  congrArg (stableClassOver hV) (smashZeroClass_eq_iff.2 h)

/-- Each element of `ω₀ᴳ` is represented by a self-map of some sphere `S^V`, `V ∈ 𝒜`. -/
@[elab_as_elim]
theorem stemClassOver_induction {p : StableStemOver 𝒜 → Prop}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (f : SphereSelfMap G V), p (stemClassOver hV f))
    (z) : p z := by
  induction z using stableClassOver_induction with | _ V hV c
  obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq c
  exact h V hV f

/-- Suspension does not change the class: `id ∧ f : S^W → S^W` and `f : S^V → S^V` represent the
same element for `U ⊕ V ≅ W`. -/
theorem stemClassOver_id_smash (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (f : SphereSelfMap G V) :
    stemClassOver hW (sphereSmash (U := U) (V := V) e.real e.map_smul (.id G ∞) f) =
      stemClassOver (right_mem e hW) f :=
  (congrArg (stableClassOver hW) (stab_smashZeroClass e.toEquiv e.map_smul f)).symm.trans
    (stableClassOver_stab hW e _)

theorem stemClassOver_smash_id (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (f : SphereSelfMap G U) :
    stemClassOver hW (sphereSmash (U := U) (V := V) e.real e.map_smul f (.id G ∞)) =
      stemClassOver (left_mem e hW) f :=
  (congrArg (stemClassOver hW) (sphereSmash_swap (U := U) (V := V) e.real e.map_smul f
    (.id G ∞))).trans (stemClassOver_id_smash hW ((ComplexRep.Iso.swap V U).trans e) f)

/-- **Equality in `ω₀ᴳ`**: two self-maps of `S^V` represent the same element if and only if their
suspensions become homotopic for some representation `W ≅ U ⊕ V` of the class `𝒜`. -/
theorem stemClassOver_eq_iff {hV : V ∈ 𝒜} {f f' : SphereSelfMap G V} :
    stemClassOver hV f = stemClassOver hV f' ↔
      ∃ (U W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W), PointedEquivariantHomotopic
        (sphereSmash (U := U) (V := V) e.real e.map_smul (.id G ∞) f)
        (sphereSmash (U := U) (V := V) e.real e.map_smul (.id G ∞) f') := by
  constructor
  · intro h
    obtain ⟨U, W, hW, e, he⟩ := exists_map_eq_of_clsOver_eq (T := (stableMapSystem
      (smul_infty_sphereZero G) (smul_infty_sphereZero G)).toStableSystem) (hV := hV) h
    exact ⟨U, W, hW, e, smashZeroClass_eq_iff.1 ((stab_smashZeroClass e.toEquiv e.map_smul
      f).symm.trans (Eq.trans he (stab_smashZeroClass e.toEquiv e.map_smul f')))⟩
  · rintro ⟨U, W, hW, e, he⟩
    exact (stemClassOver_id_smash hW e f).symm.trans ((stemClassOver_eq_of_homotopic hW he).trans
      (stemClassOver_id_smash hW e f'))

/-! ### Products -/

/-- **The product by composition**: `f ∘ g` represents the product of the classes of `f` and
`g`. -/
theorem stemClassOver_comp (hV : V ∈ 𝒜) (f g : SphereSelfMap G V) :
    stemClassOver hV (f.comp g) = stemClassOver hV f * stemClassOver hV g :=
  (congrArg (fun F ↦ stableClassOver hV (.mk F)) (smashZeroMap_comp f g)).trans
    (comp_stableClassOver hV (smashZeroClass f) (smashZeroClass g)).symm

/-- The identity of `S^V` represents the unit. -/
theorem stemClassOver_id (hV : V ∈ 𝒜) : stemClassOver hV (.id G ∞) = (1 : StableStemOver 𝒜) :=
  (congrArg (fun F ↦ stableClassOver hV (.mk F)) (Smash.map_ext fun _ _ ↦ rfl)).trans
    (stableClassOver_mk_repSmashMap hV (.id G ∞))

/-- **The product by smash products**: `f ∧ g : S^{U ⊕ V} → S^{U ⊕ V}` represents the product of the
classes of `f : S^U → S^U` and `g : S^V → S^V`. -/
theorem stemClassOver_smash (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (f : SphereSelfMap G U)
    (g : SphereSelfMap G V) :
    stemClassOver hW (sphereSmash (U := U) (V := V) e.real e.map_smul f g) =
      stemClassOver (left_mem e hW) f * stemClassOver (right_mem e hW) g := by
  rw [← stemClassOver_smash_id hW e f, ← stemClassOver_id_smash hW e g, ← stemClassOver_comp]
  exact congrArg (stemClassOver hW)
    (sphereSmash_comp (U := U) (V := V) e.real e.map_smul f (.id G ∞) (.id G ∞) g)

/-- The product in the opposite order is represented by the same smash product. -/
theorem stemClassOver_smash' (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (f : SphereSelfMap G U)
    (g : SphereSelfMap G V) :
    stemClassOver hW (sphereSmash (U := U) (V := V) e.real e.map_smul f g) =
      stemClassOver (right_mem e hW) g * stemClassOver (left_mem e hW) f := by
  rw [← stemClassOver_smash_id hW e f, ← stemClassOver_id_smash hW e g, ← stemClassOver_comp]
  exact congrArg (stemClassOver hW)
    (sphereSmash_comp (U := U) (V := V) e.real e.map_smul (.id G ∞) f g (.id G ∞))

/-- The sum of two self-maps of `S^{ℂ ⊕ V}` represents the sum. -/
theorem stemClassOver_sphereSum (hV : V ∈ 𝒜) (f g : SphereSelfMap G (TrivialLine G × V)) :
    (stemClassOver (V := (line G).prod V) (line_prod_mem hV) (sphereSum f g) : StableStemOver 𝒜) =
      stemClassOver (V := (line G).prod V) (line_prod_mem hV) f +
        stemClassOver (V := (line G).prod V) (line_prod_mem hV) g :=
  (congrArg (stableClassOver (V := (line G).prod V) (line_prod_mem hV))
    (smashZeroClass_sphereSum f g)).trans (stableClassOver_add hV _ _)

/-- The constant map represents zero. -/
theorem stemClassOver_const (hV : V ∈ 𝒜) :
    stemClassOver hV (.const ∞ onePoint_smul_infty) = (0 : StableStemOver 𝒜) :=
  (congrArg (fun F ↦ stableClassOver hV (.mk F)) (Smash.map_ext fun _ x ↦ Smash.mk_left x)).trans
    (stableClassOver_zeroClass hV)

namespace StableStemOver

/-- **The commutative ring `ω₀ᴳ`** over a class of representations (T. tom Dieck, *Transformation
Groups*, pp. 155–156). The product is given by composition. -/
instance instCommRing : CommRing (StableStemOver 𝒜) where
  __ := StableClassesOver.instRing
  mul_comm z w := by
    induction z using stemClassOver_induction with | _ U hU f
    induction w using stemClassOver_induction with | _ V hV g
    have hW : U.prod V ∈ 𝒜 := prod_mem hU hV
    exact (stemClassOver_smash hW (.refl _) f g).symm.trans (stemClassOver_smash' hW (.refl _) f g)

/-- The ring homomorphism for classes `𝒜 ≤ ℬ`. -/
def inclusionRingHom (h : 𝒜 ≤ ℬ) : StableStemOver 𝒜 →+* StableStemOver ℬ where
  __ := StableClassesOver.inclusion h
  map_one' := inclusion_ofMap h _
  map_mul' := inclusion_comp h

theorem toStableClasses_stemClassOver (hV : V ∈ 𝒜) (f : SphereSelfMap G V) :
    toStableClasses 𝒜 _ _ (stemClassOver hV f) = stemClass f := toStableClasses_stableClassOver hV _

variable (𝒜) in
/-- **The ring homomorphism to the ring over all representations.** -/
def toStableStem : StableStemOver 𝒜 →+* StableStem G where
  __ := toStableClasses 𝒜 _ _
  map_one' := (congrArg (toStableClasses 𝒜 _ _) (stemClassOver_id line_mem)).symm.trans
    ((toStableClasses_stemClassOver line_mem _).trans stemClass_id)
  map_mul' z w := by
    obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep z w
    obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq d
    obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq c
    refine (congrArg (toStableClasses 𝒜 _ _) (stemClassOver_comp hV f g)).symm.trans ?_
    refine (toStableClasses_stemClassOver hV _).trans ((stemClass_comp f g).trans ?_)
    exact (congrArg₂ (· * ·) (toStableClasses_stemClassOver hV f)
      (toStableClasses_stemClassOver hV g)).symm

theorem toStableStem_stemClassOver (hV : V ∈ 𝒜) (f : SphereSelfMap G V) :
    toStableStem 𝒜 (stemClassOver hV f) = stemClass f := toStableClasses_stemClassOver hV f

/-- **The comparison for discrete groups**: for a discrete group, in particular for a finite group,
the ring over the continuous representations is `TopComb.StableStem G`. -/
def discreteRingEquiv [TopologicalSpace G] [DiscreteTopology G] :
    StableStemOver (continuous G) ≃+* StableStem G :=
  RingEquiv.ofBijective (toStableStem (continuous G)) bijective_toStableClasses_continuous

section Restriction

variable {H : Type v'} [Group H] (φ : H →* G) {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap φ)

variable (G H) in
/-- The identity of `S⁰`, as a map between the spheres for the groups `H` and `G`. -/
abbrev zeroSource : PointedEquivariantMap H (SphereZero H) (Inflated φ (SphereZero G)) ∞
    (Inflated.of φ ∞) :=
  ⟨⟨⟨fun x ↦ (x : OnePoint (Fin 0 → ℝ)), continuous_id⟩, fun h x ↦ by
    rcases sphereZero_cases x with rfl | rfl <;> rfl⟩, rfl⟩

variable (G H) in
/-- The identity of `S⁰`, as a map between the spheres for the groups `G` and `H`. -/
abbrev zeroTarget : PointedEquivariantMap H (Inflated φ (SphereZero G)) (SphereZero H)
    (Inflated.of φ ∞) ∞ :=
  ⟨⟨⟨fun x ↦ (x : OnePoint (Fin 0 → ℝ)), continuous_id⟩, fun h (x : SphereZero G) ↦ by
    rcases sphereZero_cases x with rfl | rfl <;> rfl⟩, rfl⟩

/-- **The ring homomorphism `ω₀ᴳ → ω₀ᴴ`** of a homomorphism `φ : H → G` with `φ^*V ∈ ℬ` for
`V ∈ 𝒜`. -/
def resRingHom : StableStemOver 𝒜 →+* StableStemOver ℬ where
  __ := changeHom φ h (zeroSource G H φ) (zeroTarget G H φ)
  map_one' := by
    refine (congrArg (mapHom _ _) (inflHom_ofMap φ h (.id G ∞))).trans ?_
    rw [mapHom_eq_comp, ← ofMap_comp, ← ofMap_comp]
    rfl
  map_mul' z w := by
    have hid : ofMap ℬ (smul_infty_sphereZero H) (Inflated.fix (φ := φ) (smul_infty_sphereZero G))
        (zeroSource G H φ) ⊚ₛ ofMap ℬ (Inflated.fix (φ := φ) (smul_infty_sphereZero G))
          (smul_infty_sphereZero H) (zeroTarget G H φ) = one ℬ _ := (ofMap_comp _ _).symm
    refine (congrArg (mapHom _ _) (inflHom_comp φ h z w)).trans ?_
    change mapHom _ _ _ = mapHom _ _ (inflHom φ h z) ⊚ₛ mapHom _ _ (inflHom φ h w)
    rw [mapHom_eq_comp, mapHom_eq_comp, mapHom_eq_comp, comp_assoc, comp_assoc, comp_assoc,
      ← comp_assoc _ (ofMap ℬ _ _ (zeroTarget G H φ)), hid, one_comp]

/-- The ring homomorphism `ω₀ᴳ → ω₀ᴴ` of a continuous homomorphism `φ : H → G`, for the rings over
the continuous representations. -/
def resRingHomContinuous [TopologicalSpace G] [TopologicalSpace H] (hφ : Continuous φ) :
    StableStemOver (continuous G) →+* StableStemOver (continuous H) :=
  resRingHom φ (continuous_le_comap φ hφ)

/-- For a map `f : S^V → S^V` and a representation `W ∈ ℬ` with an isomorphism `e : φ^*V ≅ W` the
image of the class of `f` is the class of an `H`-map `F : S^W → S^W` with `F(e(v)) = e(f(v))`. -/
theorem resRingHom_stemClassOver (hV : V ∈ 𝒜) {W : ComplexRep H} (hW : W ∈ ℬ) (e : V ≃ₗ[ℂ] W)
    (he : ∀ (h : H) (v : V), e (φ h • v) = h • e v) (f : SphereSelfMap G V) (F : SphereSelfMap H W)
    (hF : ∀ v : V, F.1 ((e v : W) : OnePoint W) =
      sphereEquivMap (e.restrictScalars ℝ) (f.1 (v : OnePoint V))) :
    resRingHom φ h (stemClassOver hV f) = stemClassOver hW F := by
  refine changeHom_eq_of_forall h _ _ hV hW e he (smashZeroMap f) (smashZeroMap F) fun v x ↦ ?_
  refine (congrArg (fun w ↦ (Smash.mk w x : RepSuspension H W (smul_infty_sphereZero H)))
    (hF v)).trans rfl

end Restriction

end StableStemOver

end TopComb
