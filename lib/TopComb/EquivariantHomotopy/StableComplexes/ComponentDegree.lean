module

public import TopComb.EquivariantHomotopy.StableComplexes.FixedPointsAdd
public import TopComb.EquivariantHomotopy.StableComplexes.Vanishing
public import TopComb.EquivariantHomotopy.StableSplitting.HalfSmash
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemBasis
public import TopComb.AdditiveInvariant.Over.Component

/-!
# Degrees of stable maps `S⁰ → X⁺` at sets of components of fixed point sets

Let `G` be a finite group, `X` a Hausdorff `G`-space, `H` a subgroup of `G` and `C` an open and
closed subset of `X^H`. The composite

`ω₀ᴳ(X⁺) → ω₀ᴴ(X⁺) → ω₀((X^H)⁺) → ω₀(S⁰) = ℤ`

of the restriction, the fixed point map and the map induced by `(X^H)⁺ → S⁰`, which sends `C` to `1`
and the complement of `C` to the base point, is a homomorphism `d_{H,C}`
(`TopComb.componentDegree`). It is natural in `X` and additive in `C`. For the elements `x(f)` of
the `G`-maps `f : G/K → X`, `f(gK) = gx`:

* `TopComb.componentDegree_pointClass_eq_zero`: `d_{H,C}(x(f)) = 0` if there is no `g` such that
  `H ⊆ gKg⁻¹` and `gx ∈ C`;
* `TopComb.componentDegree_pointClass_pos`: `d_{K,C}(x(f)) > 0` if `x ∈ C`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

namespace TopComb

/-! ### The group `ω₀` -/

/-- The group with one element. -/
def OneGroup : Type := Unit

instance : CommGroup OneGroup := inferInstanceAs (CommGroup Unit)

instance : Subsingleton OneGroup := inferInstanceAs (Subsingleton Unit)

/-- The isomorphism `ℤ ≅ ω₀`, `n ↦ n · 1`. -/
def intStemEquiv : ℤ ≃+ StableStem OneGroup :=
  AddEquiv.ofBijective (zmultiplesHom (StableStem OneGroup) 1) bijective_zsmul_one_stableStem

/-- **The degree** `ω₀(S⁰) ≅ ℤ`, for the group with one element. -/
def unitDegree : StableClasses (ZeroSphere.fix.{0} OneGroup) (ZeroSphere.fix.{0} OneGroup) →+ ℤ :=
  intStemEquiv.symm.toAddMonoidHom.comp (zeroStemEquiv OneGroup).toAddMonoidHom

/-- The degree of the identity is `1`. -/
theorem unitDegree_id : unitDegree (StableClasses.classOfMap (ZeroSphere.fix.{0} OneGroup)
    (ZeroSphere.fix.{0} OneGroup) (.id _ _)) = 1 := by
  refine intStemEquiv.symm_apply_eq.2 ((zeroStemEquiv_id OneGroup).trans ?_)
  exact (one_zsmul (1 : StableStem OneGroup)).symm

/-! ### The fixed point set with trivial action -/

section Fixed

variable {G : Type*} [Group G] (H : Subgroup G) (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- The fixed point set `X^H` with the action of the group with one element. -/
def FixedCopy : Type _ := MulAction.fixedPoints H X

instance : TopologicalSpace (FixedCopy H X) :=
  inferInstanceAs (TopologicalSpace (MulAction.fixedPoints H X))

instance : MulAction OneGroup (FixedCopy H X) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable [T2Space X] [ContinuousConstSMul G X]

/-- The space `(X^H)⁺` is the fixed point space of `X⁺`. -/
def fixedCopyModel : FixedModel (1 : H →* OneGroup) (Sum.inr () : AddBasepoint (FixedCopy H X))
    (Sum.inr () : AddBasepoint X) :=
  .addBasepoint ⟨fun x ↦ x.1, continuous_subtype_val⟩ (by
      refine IsClosed.isClosedEmbedding_subtypeVal ?_
      rw [show MulAction.fixedPoints H X = ⋂ h : H, {x | (h : G) • x = x} by
        ext x
        simp [MulAction.mem_fixedPoints, Subgroup.smul_def]]
      exact isClosed_iInter fun h ↦ isClosed_eq (continuous_const_smul _) continuous_id)
    (fun k x ↦ (x.2 k).symm) fun x hx ↦ ⟨⟨x, fun k ↦ hx k rfl⟩, rfl⟩

end Fixed

/-- The space `S⁰` is its own fixed point space. -/
def zeroSphereModel {G : Type*} [Group G] (H : Subgroup G) :
    FixedModel (1 : H →* OneGroup) (Sum.inr () : ZeroSphere.{0}) (Sum.inr () : ZeroSphere.{0}) :=
  .addBasepoint (.id _) .id (fun _ _ ↦ rfl) fun e _ ↦ ⟨e, rfl⟩

/-- The map `Y⁺ → S⁰` which sends `Y` to `1`, for a space `Y` with an action of the group with one
element. -/
def plusToPoint (Y : Type*) [TopologicalSpace Y] [MulAction OneGroup Y] :
    PointedEquivariantMap OneGroup (AddBasepoint Y) ZeroSphere.{0} (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.map (fun _ ↦ PUnit.unit) id, continuous_const.sumMap continuous_id⟩, fun g x ↦ by
    rcases x with x | x <;> rfl⟩, rfl⟩

/-! ### The degree at a set of components -/

section Degree

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] {H : Subgroup G}

theorem oneGroup_surjective : Function.Surjective (1 : H →* OneGroup) :=
  fun _ ↦ ⟨1, Subsingleton.elim _ _⟩

omit [T2Space X] [ContinuousConstSMul G X] [TopologicalSpace X] in
theorem fixedCopy_smul_mem_iff (C : Set (FixedCopy H X)) (g : OneGroup) (y : FixedCopy H X) :
    g • y ∈ C ↔ y ∈ C := Iff.rfl

variable (H X) in
/-- The homomorphism `ω₀ᴳ(X⁺) → ω₀((X^H)⁺)`: restriction to `H` and passage to fixed points. -/
def fixedClass : PlusClasses G X →+ PlusClasses OneGroup (FixedCopy H X) :=
  (StableClasses.fixedPointsHom (ZeroSphere.fix.{0} OneGroup)
    (AddBasepoint.smul_base (G := OneGroup) (Z := FixedCopy H X)) oneGroup_surjective
      (zeroSphereModel H) (fixedCopyModel H X)).comp (StableClasses.resHom H)

/-- **The degree** `d_{H,C} : ω₀ᴳ(X⁺) → ℤ` at an open and closed subset `C` of `X^H`. -/
def componentDegree {C : Set (FixedCopy H X)} (hC : IsClopen C) : PlusClasses G X →+ ℤ :=
  (unitDegree.comp (StableClasses.mapHom (.id _ _) (plusToPoint (FixedCopy H X)))).comp
    ((StableClasses.cutHom hC (fixedCopy_smul_mem_iff C)).comp (fixedClass X H))

/-- The degrees at equal sets agree. -/
theorem componentDegree_congr {C C' : Set (FixedCopy H X)} (hC : IsClopen C) (hC' : IsClopen C')
    (h : C = C') (z : PlusClasses G X) : componentDegree hC z = componentDegree hC' z := by
  subst h
  rfl

/-- The degree at the empty set is zero. -/
theorem componentDegree_empty {C : Set (FixedCopy H X)} (hC : IsClopen C) (h : C = ∅)
    (z : PlusClasses G X) : componentDegree hC z = 0 := by
  change (unitDegree.comp _) (StableClasses.cutHom _ _ (fixedClass X H z)) = 0
  rw [StableClasses.cutHom_empty _ _ h, map_zero]

/-- The degree is additive with respect to disjoint unions. -/
theorem componentDegree_union {C C' : Set (FixedCopy H X)} (hC : IsClopen C) (hC' : IsClopen C')
    (h : Disjoint C C') (z : PlusClasses G X) : componentDegree (hC.union hC') z =
      componentDegree hC z + componentDegree hC' z := by
  change (unitDegree.comp _) (StableClasses.cutHom _ _ (fixedClass X H z)) = _
  rw [StableClasses.cutHom_union hC (fixedCopy_smul_mem_iff C) hC' (fixedCopy_smul_mem_iff C') h,
    map_add]
  rfl

/-- The degree is given by the pointed map `(X^H)⁺ → S⁰` which sends `C` to `1`. -/
theorem componentDegree_eq {C : Set (FixedCopy H X)} (hC : IsClopen C) (z : PlusClasses G X) :
    componentDegree hC z = unitDegree (StableClasses.map (.id _ _)
      ((plusToPoint _).comp (AddBasepoint.cut C hC (fixedCopy_smul_mem_iff C)))
        (StableClasses.fixedPoints (ZeroSphere.fix.{0} OneGroup)
          (AddBasepoint.smul_base (G := OneGroup) (Z := FixedCopy H X)) oneGroup_surjective
            (zeroSphereModel H) (fixedCopyModel H X) (StableClasses.res H z))) := by
  change unitDegree (StableClasses.map _ _ (StableClasses.map _ _ _)) = _
  rw [StableClasses.map_map]
  rfl

section Naturality

variable {X' : Type*} [TopologicalSpace X'] [T2Space X'] [MulAction G X']
  [ContinuousConstSMul G X']

omit [T2Space X] [ContinuousConstSMul G X] [T2Space X'] [ContinuousConstSMul G X'] in
variable (H) in
/-- The map `X^H → X'^H` of a `G`-map `X → X'`. -/
def fixedCopyMap (ψ : EquivariantMap G X X') :
    EquivariantMap OneGroup (FixedCopy H X) (FixedCopy H X') :=
  ⟨⟨fun x ↦ ⟨ψ x.1, fun h ↦ (ψ.map_smul (h : G) x.1).symm.trans (congrArg ψ (x.2 h))⟩,
    (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ ↦ rfl⟩

/-- **The degrees are natural**: `d_{H,C}(ψ_* z) = d_{H,ψ⁻¹(C)}(z)`. -/
theorem componentDegree_plusHom (ψ : EquivariantMap G X X') {C : Set (FixedCopy H X')}
    (hC : IsClopen C) (z : PlusClasses G X) : componentDegree hC (plusHom ψ z) =
      componentDegree (hC.preimage (fixedCopyMap H ψ).continuous) z := by
  rw [componentDegree_eq, componentDegree_eq, plusHom_apply, StableClasses.res_map]
  have h1 := StableClasses.fixedPoints_map (φ := (1 : H →* OneGroup)) oneGroup_surjective
    (ht₀' := ZeroSphere.fix.{0} OneGroup) (ht₁' := ZeroSphere.fix.{0} OneGroup)
    (ht₁ := resFix H (ZeroSphere.fix.{0} G))
    (hy₁ := resFix H (AddBasepoint.smul_base (G := G) (Z := X')))
    (hy₀' := AddBasepoint.smul_base (G := OneGroup) (Z := FixedCopy H X))
    (hy₁' := AddBasepoint.smul_base (G := OneGroup) (Z := FixedCopy H X'))
    (zeroSphereModel H) (fixedCopyModel H X) (zeroSphereModel H) (fixedCopyModel H X')
    ((PointedEquivariantMap.id G _).res H) ((AddBasepoint.map ψ).res H) (.id _ _)
    (AddBasepoint.map (fixedCopyMap H ψ)) (fun _ ↦ rfl) (fun y ↦ by rcases y with y | y <;> rfl)
    (StableClasses.res H z)
  refine congrArg unitDegree ((congrArg (StableClasses.map _ _) h1).trans ?_)
  rw [StableClasses.map_map]
  refine congrArg (fun F ↦ StableClasses.map _ F _) (Subtype.ext (EquivariantMap.ext fun y ↦ ?_))
  change (plusToPoint _).1 ((AddBasepoint.cut C hC _).1 ((AddBasepoint.map _).1 y)) =
    (plusToPoint _).1 ((AddBasepoint.cut _ _ _).1 y)
  rcases y with y | y
  · by_cases h : fixedCopyMap H ψ y ∈ C
    · refine (congrArg (plusToPoint _).1 (AddBasepoint.cut_of_mem hC _ h)).trans ?_
      exact (congrArg (plusToPoint _).1 (AddBasepoint.cut_of_mem
        (hC.preimage (fixedCopyMap H ψ).continuous) (fixedCopy_smul_mem_iff _) h)).symm
    · refine (congrArg (plusToPoint _).1 (AddBasepoint.cut_of_notMem hC _ h)).trans ?_
      exact (congrArg (plusToPoint _).1 (AddBasepoint.cut_of_notMem
        (hC.preimage (fixedCopyMap H ψ).continuous) (fixedCopy_smul_mem_iff _) h)).symm
  · rfl

end Naturality

end Degree

/-! ### The degrees of the classes of orbits -/

section Orbit

attribute [local instance] continuousConstSMul_of_discreteSpace

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

instance {S : Type*} [TopologicalSpace S] [DiscreteTopology S] [MulAction G S] (H : Subgroup G) :
    DiscreteTopology (FixedCopy H S) :=
  inferInstanceAs (DiscreteTopology (MulAction.fixedPoints H S))

/-- The degree of the class of an orbit at a point `s` with isotropy group `H` is `1`. -/
theorem componentDegree_singleton {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [MulAction G S] {H : Subgroup G} {s : S} (hs : IsOrbitPoint H s) (y : FixedCopy H S)
    (hy : y.1 = s) : componentDegree (isClopen_discrete ({y} : Set (FixedCopy H S)))
      (StableClasses.orbitUnit.{0} hs) = 1 := by
  rw [componentDegree_eq]
  have h1 := StableClasses.fixedPoints_map (φ := (1 : H →* OneGroup)) oneGroup_surjective
    (ht₀' := ZeroSphere.fix.{0} OneGroup) (ht₁' := ZeroSphere.fix.{0} OneGroup)
    (ht₁ := resFix H (ZeroSphere.fix.{0} G)) (hy₁ := resFix H (ZeroSphere.fix.{0} G))
    (hy₀' := AddBasepoint.smul_base (G := OneGroup) (Z := FixedCopy H S))
    (hy₁' := ZeroSphere.fix.{0} OneGroup)
    (zeroSphereModel H) (fixedCopyModel H S) (zeroSphereModel H) (zeroSphereModel H)
    (.id H _) (orbitPointProjection hs.smul_eq) (.id _ _)
    ((plusToPoint _).comp (AddBasepoint.cut {y} (isClopen_discrete _)
      (fixedCopy_smul_mem_iff {y}))) (fun _ ↦ rfl) (fun x ↦ by
        rcases x with x | x
        · by_cases h : x = y
          · refine (congrArg (fun z ↦ (zeroSphereModel H).toMap ((plusToPoint _).1 z))
              (AddBasepoint.cut_of_mem _ _ (show x ∈ ({y} : Set _) from h))).trans ?_
            subst h
            change _ = (orbitPointProjection hs.smul_eq).1 (Sum.inl x.1)
            rw [hy, orbitPointProjection_self]
            rfl
          · refine (congrArg (fun z ↦ (zeroSphereModel H).toMap ((plusToPoint _).1 z))
              (AddBasepoint.cut_of_notMem _ _ (show x ∉ ({y} : Set _) from h))).trans ?_
            change _ = (orbitPointProjection hs.smul_eq).1 (Sum.inl x.1)
            rw [orbitPointProjection_of_ne _ fun h' ↦ h (Subtype.ext (h'.trans hy.symm))]
            rfl
        · rfl) (StableClasses.res H (StableClasses.orbitUnit.{0} hs))
  refine (congrArg unitDegree (h1.symm.trans ?_)).trans unitDegree_id
  refine (congrArg _ (StableClasses.orbitProjectionHom_orbitUnit hs)).trans ?_
  exact StableClasses.fixedPoints_classOfMap _ _ _ _ _ fun _ ↦ rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The points of `G/K` which are fixed by `K` have the isotropy group `K`. -/
theorem isOrbitPoint_of_mem_fixedPoints {K : Subgroup G} {s : G ⧸ K} (hs : ∀ k ∈ K, k • s = s) :
    IsOrbitPoint K s := by
  have h1 : MulAction.stabilizer G s = K := by
    refine (Subgroup.eq_of_le_of_card_ge (fun k hk ↦ hs k hk) ?_).symm
    obtain ⟨g, rfl⟩ := (isOrbitPoint_quotient K).exists_smul_eq s
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
    exact (Subgroup.card_map_of_injective (MulEquiv.injective _)).le
  refine ⟨fun g ↦ by rw [← MulAction.mem_stabilizer_iff, h1],
    fun t ↦ MulAction.exists_smul_eq G s t⟩

/-- The degree of the class of the orbit `G/K` at a subset of `(G/K)^K` is the number of points of
the subset. -/
theorem componentDegree_orbitUnit {K : Subgroup G} (C : Set (FixedCopy K (G ⧸ K))) :
    componentDegree (isClopen_discrete C) (StableClasses.orbitUnit.{0} (isOrbitPoint_quotient K)) =
      C.ncard := by
  have : Finite (FixedCopy K (G ⧸ K)) := Subtype.finite
  induction C, C.toFinite using Set.Finite.induction_on with
  | empty => rw [componentDegree_empty _ rfl, ncard_empty, Nat.cast_zero]
  | @insert a C ha _ ih =>
    refine (componentDegree_congr _ ((isClopen_discrete {a}).union (isClopen_discrete C))
      (insert_eq a C) _).trans ?_
    rw [componentDegree_union (isClopen_discrete {a}) (isClopen_discrete C)
      (disjoint_singleton_left.2 ha), ih, ncard_insert_of_notMem ha]
    have h1 := isOrbitPoint_of_mem_fixedPoints (K := K) fun k hk ↦ a.2 ⟨k, hk⟩
    rw [StableClasses.orbitUnit_eq (isOrbitPoint_quotient K) h1, componentDegree_singleton h1 a rfl]
    push_cast
    ring

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The element `x(f)` is the image of the class of the orbit `G/K` under `f`. -/
theorem pointClass_eq_plusHom {K : Subgroup G} {x : X} (hx : ∀ k ∈ K, k • x = x) :
    pointClass.{0} K x hx = plusHom (OrbitComponent.pointMap K hx)
      (StableClasses.orbitUnit.{0} (isOrbitPoint_quotient K)) := by
  refine congrArg (fun F ↦ StableClasses.map (.id G _) F _)
    ((isOrbitPoint_quotient K).ext_map ?_)
  refine ((isOrbitPoint_quotient K).lift_self _ _ _).trans ?_
  exact congrArg Sum.inl (OrbitComponent.pointMap_one K hx).symm

variable [T2Space X]

/-- The degree of `x(f)` vanishes if the image of `(G/K)^H` under `f` does not meet `C`. -/
theorem componentDegree_pointClass_eq_zero {H K : Subgroup G} {x : X} (hx : ∀ k ∈ K, k • x = x)
    {C : Set (FixedCopy H X)} (hC : IsClopen C)
    (h : ∀ g : G, (∀ k ∈ H, g⁻¹ * k * g ∈ K) → ∀ y ∈ C, y.1 ≠ g • x) :
    componentDegree hC (pointClass.{0} K x hx) = 0 := by
  rw [pointClass_eq_plusHom, componentDegree_plusHom]
  refine componentDegree_empty _ (eq_empty_of_forall_notMem fun s hs ↦ ?_) _
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective s.1
  refine h g (fun k hk ↦ ?_) _ hs ?_
  · have h1 : k • (g : G ⧸ K) = g := by
      rw [hg]
      exact s.2 ⟨k, hk⟩
    rw [MulAction.Quotient.smul_coe, smul_eq_mul] at h1
    have h2 := K.inv_mem (QuotientGroup.eq.1 h1)
    convert h2 using 1
    group
  · change OrbitComponent.pointMap K hx s.1 = _
    rw [← hg]
    exact OrbitComponent.pointMap_mk K hx g

/-- The degree of `x(f)`, for `f : G/K → X` with `f(K) = x ∈ C ⊆ X^K`, is positive. -/
theorem componentDegree_pointClass_pos {K : Subgroup G} {x : X} (hx : ∀ k ∈ K, k • x = x)
    {C : Set (FixedCopy K X)} (hC : IsClopen C) (y : FixedCopy K X) (hy : y ∈ C) (hyx : y.1 = x) :
    0 < componentDegree hC (pointClass.{0} K x hx) := by
  have : Finite (FixedCopy K (G ⧸ K)) := Subtype.finite
  rw [pointClass_eq_plusHom, componentDegree_plusHom, componentDegree_orbitUnit]
  refine Nat.cast_pos.2 ((ncard_pos (toFinite _)).2
    ⟨⟨((1 : G) : G ⧸ K), fun k ↦ (isOrbitPoint_quotient K).smul_eq k.1 k.2⟩, ?_⟩)
  have h1 : fixedCopyMap K (OrbitComponent.pointMap K hx) ⟨((1 : G) : G ⧸ K),
      fun k ↦ (isOrbitPoint_quotient K).smul_eq k.1 k.2⟩ = y :=
    Subtype.ext ((OrbitComponent.pointMap_one K hx).trans hyx.symm)
  exact (mem_of_eq_of_mem h1 hy : fixedCopyMap K (OrbitComponent.pointMap K hx) _ ∈ C)

end Orbit

end TopComb
