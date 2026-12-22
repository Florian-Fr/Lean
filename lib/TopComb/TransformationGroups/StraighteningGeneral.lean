module

public import TopComb.TransformationGroups.StraighteningLemma

/-!
# The group `S(π)` of a general equivariant map `π : G/H → G/K`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.4
(pp. 241–242). Every equivariant map `π : G/H → G/K` is `R_a : g H ↦ g a⁻¹ K` for some `a` with
`a H a⁻¹ ⊆ K` (Theorem I.4.2, `TopComb.exists_eq_homogeneousMap`). With `K' = a⁻¹ K a ⊇ H`
(`TopComb.conjSubgroup`) and the canonical projection `π' : G/H → G/K'`, `π = R_a ∘ π'`, and
`R_a : G/K' → G/K` is an equivariant homeomorphism; this induces an equivariant homeomorphism
`M_π' ≅ M_π` over `I` (`TopComb.cylinderConjHomeomorph`) and hence an isomorphism
`Homeo_I^G(M_π') ≅ Homeo_I^G(M_π)` (`TopComb.straighteningGroupHomeomorph`). The image `S(π)` of
`[N(H) ∩ N(K')]/H` (`TopComb.straighteningSubgroup`) is a strong deformation retract of
`Homeo_I^G(M_π)` (`TopComb.exists_strongDeformationRetraction_straighteningSubgroup`); an element
`n ∈ N(H) ∩ N(K')`, that is, `a n a⁻¹ ∈ N(K)`, acts by `R_n` on `G/H` and by `R_{a n a⁻¹}` on
`G/K` (`TopComb.straighteningHomOf_apply_mkCyl`, `TopComb.straighteningHomOf_apply_mkBase`).

Right translations `R_b` are `g ↦ g b⁻¹`, as in `TopComb.homogeneousMap`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Function unitInterval TauCeti TauCeti.MappingCylinder
  TopComb.MappingCylinder TopologicalGroup
open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}

/-- The conjugate subgroup `a⁻¹ K a = {k | a k a⁻¹ ∈ K}`. -/
def conjSubgroup (K : Subgroup G) (a : G) : Subgroup G :=
  K.comap (MulAut.conj a).toMonoidHom

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_conjSubgroup {a k : G} : k ∈ conjSubgroup K a ↔ a * k * a⁻¹ ∈ K :=
  Iff.rfl

theorem isClosed_conjSubgroup (hK : IsClosed (K : Set G)) (a : G) :
    IsClosed (conjSubgroup K a : Set G) :=
  hK.preimage ((continuous_const.mul continuous_id).mul continuous_const)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `n` normalizes `a⁻¹ K a` exactly when `a n a⁻¹` normalizes `K`. -/
theorem mem_normalizer_conjSubgroup_iff {a n : G} :
    n ∈ Subgroup.normalizer (conjSubgroup K a : Set G) ↔
      a * n * a⁻¹ ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hn k
    have := hn (a⁻¹ * k * a)
    simp only [mem_conjSubgroup] at this
    convert this using 2 <;> group
  · intro hn k
    have := hn (a * k * a⁻¹)
    simp only [mem_conjSubgroup]
    convert this using 2; group

variable (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include ha in
theorem le_conjSubgroup : H ≤ conjSubgroup K a := fun h hh => ha h hh

set_option quotPrecheck false in
local notation "πa" => (homogeneousMap H K a ha).toContinuousMap
set_option quotPrecheck false in
local notation "π'" => (cosetProjection (le_conjSubgroup a ha)).toContinuousMap

/-- The homeomorphism `R_a : G/K' → G/K`, `K' = a⁻¹ K a`. -/
def conjQuotientMap : EquivariantMap G (G ⧸ conjSubgroup K a) (G ⧸ K) :=
  homogeneousMap (conjSubgroup K a) K a fun _ hk => hk

/-- The inverse `G/K → G/K'` of `R_a`. -/
def conjQuotientMapInv : EquivariantMap G (G ⧸ K) (G ⧸ conjSubgroup K a) :=
  homogeneousMap K (conjSubgroup K a) a⁻¹ fun k hk => by
    rw [mem_conjSubgroup]
    simpa [mul_assoc] using hk

theorem conjQuotientMapInv_apply (y : G ⧸ K) :
    conjQuotientMap a (conjQuotientMapInv a y) = y := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    change ((g * a⁻¹⁻¹ * a⁻¹ : G) : G ⧸ K) = g
    rw [inv_inv, mul_inv_cancel_right]

theorem conjQuotientMap_apply_inv (y : G ⧸ conjSubgroup K a) :
    conjQuotientMapInv a (conjQuotientMap a y) = y := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    change ((g * a⁻¹ * a⁻¹⁻¹ : G) : G ⧸ conjSubgroup K a) = g
    rw [inv_inv, inv_mul_cancel_right]

theorem conjQuotientMap_cosetProjection (x : G ⧸ H) :
    conjQuotientMap a (cosetProjection (le_conjSubgroup a ha) x) = homogeneousMap H K a ha x := by
  induction x using QuotientGroup.induction_on with
  | H g => rfl

/-- The map `M_π' → M_π` over `I` induced by `R_a`. -/
def cylinderConjMap :
    C(TauCeti.MappingCylinder π', TauCeti.MappingCylinder πa) :=
  lift (mkCyl πa) ((mkBase πa).comp (conjQuotientMap a).toContinuousMap) fun x => by
    rw [mkCyl_one]
    change mkBase πa (homogeneousMap H K a ha x) =
      mkBase πa (conjQuotientMap a (cosetProjection (le_conjSubgroup a ha) x))
    rw [conjQuotientMap_cosetProjection]

/-- The map `M_π → M_π'` over `I` induced by `R_a⁻¹`. -/
def cylinderConjMapInv :
    C(TauCeti.MappingCylinder πa, TauCeti.MappingCylinder π') :=
  lift (mkCyl π') ((mkBase π').comp (conjQuotientMapInv a).toContinuousMap) fun x => by
    rw [mkCyl_one]
    change mkBase π' (cosetProjection (le_conjSubgroup a ha) x) =
      mkBase π' (conjQuotientMapInv a (homogeneousMap H K a ha x))
    rw [← conjQuotientMap_cosetProjection a ha, conjQuotientMap_apply_inv]

@[simp]
theorem cylinderConjMap_mkCyl (p : I × G ⧸ H) :
    cylinderConjMap a ha (mkCyl π' p) = mkCyl πa p :=
  lift_mkCyl _ _

@[simp]
theorem cylinderConjMap_mkBase (y : G ⧸ conjSubgroup K a) :
    cylinderConjMap a ha (mkBase π' y) = mkBase πa (conjQuotientMap a y) :=
  lift_mkBase _ _

@[simp]
theorem cylinderConjMapInv_mkCyl (p : I × G ⧸ H) :
    cylinderConjMapInv a ha (mkCyl πa p) = mkCyl π' p :=
  lift_mkCyl _ _

@[simp]
theorem cylinderConjMapInv_mkBase (y : G ⧸ K) :
    cylinderConjMapInv a ha (mkBase πa y) = mkBase π' (conjQuotientMapInv a y) :=
  lift_mkBase _ _

/-- **The equivariant homeomorphism `M_π' ≅ M_π` over `I`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 242) induced by `R_a : G/K' → G/K`, `π = R_a ∘ π'`. -/
def cylinderConjHomeomorph : TauCeti.MappingCylinder π' ≃ₜ TauCeti.MappingCylinder πa where
  toFun := cylinderConjMap a ha
  invFun := cylinderConjMapInv a ha
  left_inv m := by
    induction m using ind with
    | cyl q => rw [cylinderConjMap_mkCyl, cylinderConjMapInv_mkCyl]
    | base y => rw [cylinderConjMap_mkBase, cylinderConjMapInv_mkBase, conjQuotientMap_apply_inv]
  right_inv m := by
    induction m using ind with
    | cyl q => rw [cylinderConjMapInv_mkCyl, cylinderConjMap_mkCyl]
    | base y => rw [cylinderConjMapInv_mkBase, cylinderConjMap_mkBase, conjQuotientMapInv_apply]
  continuous_toFun := (cylinderConjMap a ha).continuous
  continuous_invFun := (cylinderConjMapInv a ha).continuous

theorem cylinderConjHomeomorph_smul (g : G) (m : TauCeti.MappingCylinder π') :
    cylinderConjHomeomorph a ha (g • m) = g • cylinderConjHomeomorph a ha m := by
  change cylinderConjMap a ha (g • m) = g • cylinderConjMap a ha m
  induction m using ind with
  | cyl q =>
    rw [MappingCylinder.smul_mkCyl, cylinderConjMap_mkCyl, cylinderConjMap_mkCyl,
      MappingCylinder.smul_mkCyl]
  | base y =>
    rw [MappingCylinder.smul_mkBase, cylinderConjMap_mkBase, cylinderConjMap_mkBase,
      MappingCylinder.smul_mkBase]
    exact congrArg _ ((conjQuotientMap a).map_smul' g y)

theorem height_cylinderConjHomeomorph (m : TauCeti.MappingCylinder π') :
    height πa (cylinderConjHomeomorph a ha m) = height π' m := by
  change height πa (cylinderConjMap a ha m) = _
  induction m using ind with
  | cyl q => rw [cylinderConjMap_mkCyl, height_mkCyl, height_mkCyl]
  | base y => rw [cylinderConjMap_mkBase, height_mkBase, height_mkBase]

theorem homeomorphConj_mem_iff (φ : TauCeti.MappingCylinder π' ≃ₜ TauCeti.MappingCylinder π') :
    homeomorphConj (cylinderConjHomeomorph a ha) φ ∈ equivariantHomeomorphOver G (height πa) ↔
      φ ∈ straighteningGroup (le_conjSubgroup a ha) := by
  set θ := cylinderConjHomeomorph a ha
  have hθ : ∀ (g : G) m, θ.symm (g • m) = g • θ.symm m := fun g m => by
    rw [θ.symm_apply_eq, cylinderConjHomeomorph_smul, θ.apply_symm_apply]
  have hθh : ∀ m, height π' (θ.symm m) = height πa m := fun m => by
    rw [← height_cylinderConjHomeomorph a ha, θ.apply_symm_apply]
  simp only [mem_equivariantHomeomorphOver, homeomorphConj_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g m => ?_, fun m => ?_⟩
    · have := h1 g (θ m)
      rw [← cylinderConjHomeomorph_smul, θ.symm_apply_apply, θ.symm_apply_apply] at this
      exact θ.injective (this.trans (cylinderConjHomeomorph_smul a ha g _).symm)
    · have := h2 (θ m)
      rw [θ.symm_apply_apply, height_cylinderConjHomeomorph, height_cylinderConjHomeomorph] at this
      exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun g m => ?_, fun m => ?_⟩
    · rw [hθ, h1, cylinderConjHomeomorph_smul]
    · rw [height_cylinderConjHomeomorph, h2, hθh]

/-- **The isomorphism `Homeo_I^G(M_π') ≅ Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 242): conjugation by the homeomorphism `M_π' ≅ M_π` over `I`. -/
def straighteningGroupHomeomorph :
    straighteningGroup (le_conjSubgroup a ha) ≃ₜ equivariantHomeomorphOver G (height πa) where
  toFun φ := ⟨homeomorphConj (cylinderConjHomeomorph a ha) φ.1,
    (homeomorphConj_mem_iff a ha φ.1).2 φ.2⟩
  invFun ψ := ⟨(homeomorphConj (cylinderConjHomeomorph a ha)).symm ψ.1,
    (homeomorphConj_mem_iff a ha _).1 (by rw [Homeomorph.apply_symm_apply]; exact ψ.2)⟩
  left_inv φ := Subtype.ext ((homeomorphConj _).symm_apply_apply φ.1)
  right_inv ψ := Subtype.ext ((homeomorphConj _).apply_symm_apply ψ.1)
  continuous_toFun := ((homeomorphConj _).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((homeomorphConj _).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- **The action of `N(H) ∩ N(K')` on `M_π`**, `K' = a⁻¹ K a`: the action on `M_π'` transported
by the homeomorphism `M_π' ≅ M_π`. -/
def straighteningHomOf :
    ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (conjSubgroup K a : Set G)) →*
      equivariantHomeomorphOver G (height πa) where
  toFun n := straighteningGroupHomeomorph a ha (straighteningHom (le_conjSubgroup a ha) n)
  map_one' := by
    rw [map_one]
    exact Subtype.ext (map_one (homeomorphConjEquiv (cylinderConjHomeomorph a ha)))
  map_mul' n n' := by
    rw [map_mul]
    exact Subtype.ext (map_mul (homeomorphConjEquiv (cylinderConjHomeomorph a ha)) _ _)

theorem straighteningHomOf_apply (n : ↥(Subgroup.normalizer (H : Set G) ⊓
      Subgroup.normalizer (conjSubgroup K a : Set G))) :
    straighteningHomOf a ha n =
      straighteningGroupHomeomorph a ha (straighteningHom (le_conjSubgroup a ha) n) :=
  rfl

@[simp]
theorem straighteningHomOf_apply_mkCyl (n : ↥(Subgroup.normalizer (H : Set G) ⊓
      Subgroup.normalizer (conjSubgroup K a : Set G))) (t : I) (g : G) :
    (straighteningHomOf a ha n).1 (mkCyl πa (t, (g : G ⧸ H))) =
      mkCyl πa (t, ((g * (n : G)⁻¹ : G) : G ⧸ H)) := by
  change cylinderConjMap a ha ((straighteningHom (le_conjSubgroup a ha) n).1
    (cylinderConjMapInv a ha (mkCyl πa (t, (g : G ⧸ H))))) = _
  rw [cylinderConjMapInv_mkCyl, straighteningHom_apply_mkCyl, cylinderConjMap_mkCyl]

@[simp]
theorem straighteningHomOf_apply_mkBase (n : ↥(Subgroup.normalizer (H : Set G) ⊓
      Subgroup.normalizer (conjSubgroup K a : Set G))) (g : G) :
    (straighteningHomOf a ha n).1 (mkBase πa (g : G ⧸ K)) =
      mkBase πa ((g * (a * (n : G) * a⁻¹)⁻¹ : G) : G ⧸ K) := by
  change cylinderConjMap a ha ((straighteningHom (le_conjSubgroup a ha) n).1
    (cylinderConjMapInv a ha (mkBase πa (g : G ⧸ K)))) = _
  rw [cylinderConjMapInv_mkBase]
  change cylinderConjMap a ha ((straighteningHom (le_conjSubgroup a ha) n).1
    (mkBase π' ((g * a⁻¹⁻¹ : G) : G ⧸ conjSubgroup K a))) = _
  rw [straighteningHom_apply_mkBase, cylinderConjMap_mkBase]
  change mkBase πa ((g * a⁻¹⁻¹ * (n : G)⁻¹ * a⁻¹ : G) : G ⧸ K) = _
  congr 2
  group

/-- The kernel of the action of `N(H) ∩ N(K')` on `M_π` is `H`. -/
theorem straighteningHomOf_ker :
    (straighteningHomOf a ha).ker = H.subgroupOf
      (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (conjSubgroup K a : Set G)) := by
  rw [← straighteningHom_ker (le_conjSubgroup a ha)]
  ext n
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, straighteningHomOf_apply,
    ← (straighteningGroupHomeomorph a ha).injective.eq_iff]
  refine Iff.of_eq (congrArg (fun x => _ = x) (Subtype.ext ?_))
  exact (map_one (homeomorphConjEquiv (cylinderConjHomeomorph a ha))).symm

/-- **The subgroup `S(π)` of `Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 242): the image of `[N(H) ∩ N(K')]/H`, `K' = a⁻¹ K a`, acting on `M_π` by `R_n` on
`G/H` and `R_{a n a⁻¹}` on `G/K`. -/
def straighteningSubgroup : Subgroup (equivariantHomeomorphOver G (height πa)) :=
  (straighteningHomOf a ha).range

variable [CompactSpace G]

/-- **`S(π)` is a strong deformation retract of `Homeo_I^G(M_π)`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 242). For a compact Lie group `G`, closed subgroups `H`, `K` and
an equivariant map `π = R_a : G/H → G/K`, the subgroup `S(π)` is a strong deformation retract of
`Homeo_I^G(M_π)`. -/
theorem exists_strongDeformationRetraction_straighteningSubgroup
    (hG : IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    ∃ r : C(equivariantHomeomorphOver G (height πa),
        (straighteningSubgroup a ha : Set (equivariantHomeomorphOver G (height πa)))),
      (∀ x : (straighteningSubgroup a ha : Set (equivariantHomeomorphOver G (height πa))),
        r x = x) ∧
      Nonempty ((ContinuousMap.id (equivariantHomeomorphOver G (height πa))).HomotopyRel
        ((ContinuousMap.subtypeVal _).comp r)
        (straighteningSubgroup a ha : Set (equivariantHomeomorphOver G (height πa)))) := by
  obtain ⟨r, -, ⟨Φ⟩⟩ := exists_strongDeformationRetraction_straighteningGroup
    (le_conjSubgroup a ha) hH (isClosed_conjSubgroup hK a) hG
  set E := straighteningGroupHomeomorph a ha
  have hS : ∀ ψ, ψ ∈ straighteningSubgroup a ha ↔
      E.symm ψ ∈ (straighteningHom (le_conjSubgroup a ha)).range := fun ψ => by
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by rw [straighteningHomOf_apply, E.symm_apply_apply]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [straighteningHomOf_apply, hn, E.apply_symm_apply]⟩
  refine exists_strong_deformation_retraction_of_homotopy
    (F := fun p => E (Φ (p.1, E.symm p.2))) ?_ (fun ψ => ?_) (fun ψ => ?_) (fun t ψ hψ => ?_)
  · exact E.continuous.comp
      (Φ.continuous.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  · change E (Φ (0, E.symm ψ)) = ψ
    rw [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.id_apply, E.apply_symm_apply]
  · change E (Φ (1, E.symm ψ)) ∈ straighteningSubgroup a ha
    rw [hS, E.symm_apply_apply, ContinuousMap.HomotopyWith.apply_one]
    exact (r (E.symm ψ)).2
  · change E (Φ (t, E.symm ψ)) = ψ
    rw [Φ.eq_fst t ((hS ψ).1 hψ), ContinuousMap.id_apply, E.apply_symm_apply]

end General

end TopComb
