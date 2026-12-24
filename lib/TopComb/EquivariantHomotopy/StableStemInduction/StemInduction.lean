module

public import TopComb.BurnsideRing.Induction
public import TopComb.EquivariantHomotopy.StableStem.TransferIndex
public import TopComb.EquivariantHomotopy.StableStemInduction.ProductIndex
public import TopComb.EquivariantHomotopy.StableTheory.ChangeOfGroups

/-!
# Induction for stable self-maps of `S⁰`

Let `H` be a subgroup of a finite group `G`. The extension homomorphism `ẽ : ω₀ᴴ → ω₀ᴳ` of T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 244, is the composition of the isomorphism
`ω₀ᴴ ≅ ω₀ᴳ(G/H⁺; S⁰)` of II.(6.9) with the homomorphism induced by the transfer map
`S^W → G/H⁺ ∧ S^W`. In this file it is defined by the transfer isomorphism
`ω₀ᴴ ≅ ω₀ᴳ(S⁰; G₊ ∧_H S⁰)` and the map `G₊ ∧_H S⁰ → S⁰`.

* `TopComb.stemInduction H : ω₀ᴴ →+ ω₀ᴳ`: the extension homomorphism.
* `TopComb.stemInduction_symm_res`: on restrictions it is the product with `I(G/H)`.
* `TopComb.stemInduction_stemClass`: a pointed `H`-map `f : S^V → S^V`, for a representation `V` of
  `G`, is sent to the class of the `G`-map `a ∧ v ↦ g q(g⁻¹a) ∧ g f(g⁻¹v)`, where `q` is the
  collapse onto the ball about `eH` in `ℂ^{G/H}`.
* `TopComb.orbitTransferMap`: the transfer map of the orbit `G/H`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] (H : Subgroup G)

/-! ### The sphere `S⁰` for `G` and for `H` -/

/-- The identity map from the sphere `S⁰` of the group `H` to the sphere `S⁰` of the group `G`. -/
def sphereZeroToGroup : PointedEquivariantMap H (SphereZero H) (SphereZero G) ∞ ∞ :=
  ⟨⟨⟨fun x : OnePoint (Fin 0 → ℝ) ↦ x, continuous_id⟩, fun h x ↦ by cases x <;> rfl⟩, rfl⟩

/-- The identity map from the sphere `S⁰` of the group `G` to the sphere `S⁰` of the group `H`. -/
def sphereZeroToSubgroup : PointedEquivariantMap H (SphereZero G) (SphereZero H) ∞ ∞ :=
  ⟨⟨⟨fun x : OnePoint (Fin 0 → ℝ) ↦ x, continuous_id⟩, fun h x ↦ by cases x <;> rfl⟩, rfl⟩

/-- The identification of `ω₀ᴴ` with the group `ω₀ᴴ(S⁰; S⁰)` in which `S⁰` is considered as the
restriction of a `G`-space. -/
def subgroupStemEquiv : StableStem H ≃+ StableClasses (resFix H (smul_infty_sphereZero G))
    (resFix H (smul_infty_sphereZero G)) :=
  StableClasses.mapAddEquiv (sphereZeroToSubgroup H) (sphereZeroToGroup H) (sphereZeroToGroup H)
    (sphereZeroToSubgroup H) (.refl _) (.refl _) (.refl _) (.refl _)

/-- The class of `f ∧ id : S^V ∧ S⁰ → S^V ∧ S⁰` for an `H`-map `f`, with `S⁰` considered as the
restriction of a `G`-space. -/
def subgroupSmashMap {V : Type} [NormedAddCommGroup V] [DistribMulAction H V]
    (f : SphereSelfMap H V) :
    PointedEquivariantMap H (RepSuspension H V (resFix H (smul_infty_sphereZero G)))
      (RepSuspension H V (resFix H (smul_infty_sphereZero G))) Smash.base Smash.base :=
  smashLeft onePoint_smul_infty onePoint_smul_infty (resFix H (smul_infty_sphereZero G)) f

/-- The isomorphism `subgroupStemEquiv H` sends the class of a pointed `H`-map `f : S^V → S^V` to
the class of `f ∧ id` on `S^V ∧ S⁰`. -/
theorem subgroupStemEquiv_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction H V] [SMulCommClass H ℂ V]
    (f : SphereSelfMap H V) :
    subgroupStemEquiv H (stemClass f) = stableClass (.mk (subgroupSmashMap H f)) := by
  refine (StableClasses.map_stableClass_of _ _ _).trans (congrArg stableClass ?_)
  exact congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun _ _ ↦ rfl)

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-! ### The extension homomorphism -/

/-- **The extension homomorphism** `ẽ : ω₀ᴴ → ω₀ᴳ` (T. tom Dieck, *Transformation Groups*, p. 244),
for a subgroup `H` of a finite group `G`. It is defined by the isomorphism
`ω₀ᴴ ≅ ω₀ᴳ(S⁰; G₊ ∧_H S⁰)` and the map `G₊ ∧_H S⁰ → S⁰`. The book uses the isomorphism
`ω₀ᴴ ≅ ω₀ᴳ(G₊ ∧_H S⁰; S⁰)` of II.(6.9) and the transfer map instead. -/
def stemInduction : StableStem H →+ StableStem G :=
  (stemTransfer H).comp (subgroupStemEquiv H).toAddMonoidHom

/-- On restrictions the extension homomorphism is the product with `I(G/H)`. -/
theorem stemInduction_symm_res (z : StableStem G) :
    stemInduction H ((subgroupStemEquiv H).symm (StableClasses.res H z)) =
      stemIndex G (G ⧸ H) * z :=
  (congrArg (stemTransfer H) ((subgroupStemEquiv H).apply_symm_apply _)).trans
    (stemTransfer_res H z)

section Representative

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- The pointed `G`-map `S^{A ⊕ V} ∧ S⁰ → S^{A ⊕ V} ∧ S⁰`, `A = ℂ^{G/H}`, given by a pointed `H`-map
`F : S^V ∧ S⁰ → S^V ∧ S⁰`: the transfer of `F` followed by the map `G₊ ∧_H S⁰ → S⁰`. -/
def inducedSuspensionMap (F : PointedEquivariantMap H
    (RepSuspension H V (resFix H (smul_infty_sphereZero G)))
    (RepSuspension H V (resFix H (smul_infty_sphereZero G))) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G (OrbitRep H × V) (smul_infty_sphereZero G))
      (RepSuspension G (OrbitRep H × V) (smul_infty_sphereZero G)) Smash.base Smash.base :=
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  (repSmashMap (PointedInduced.smul_base (H := H)) (smul_infty_sphereZero G) (OrbitRep H × V)
    (inducedSphereZeroMap H)).comp
      (transferMap (orbitCollapse H) ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
        (fun _ _ ↦ rfl) F)

/-- The transfer `ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ` on representatives. -/
theorem stemTransfer_stableClass (F : PointedEquivariantMap H
    (RepSuspension H V (resFix H (smul_infty_sphereZero G)))
    (RepSuspension H V (resFix H (smul_infty_sphereZero G))) Smash.base Smash.base) :
    stemTransfer H (stableClass (.mk F)) = stableClass (.mk (inducedSuspensionMap H F)) := by
  have h1 : stemTransfer H (stableClass (.mk F)) = StableClasses.map (.id G ∞)
      (inducedSphereZeroMap H) (StableClasses.wirthmuller H (hx₀ := smul_infty_sphereZero G)
        (stableClass (.mk F))) :=
    congrArg (StableClasses.map (.id G ∞) (inducedSphereZeroMap H))
      (StableClasses.wirthmullerEquiv_apply _)
  rw [h1, StableClasses.wirthmuller_stableClass, StableClasses.map_stableClass_of]
  refine congrArg stableClass (congrArg PointedEquivariantHomotopyClasses.mk ?_)
  refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
  have hI (y) : (repSmashMap (smul_infty_sphereZero G) (smul_infty_sphereZero G) (OrbitRep H × V)
      (.id G ∞)).1 y = y := by rw [repSmashMap_id]; rfl
  exact congrArg (inducedSuspensionMap H F).1 (hI w)

/-- **The value of the induced map** at `a ∧ (v ∧ x)`, if `g⁻¹a` lies in the ball about `eH`: it is
`g q(g⁻¹a) ∧ g F(g⁻¹v ∧ g⁻¹x)`. -/
theorem inducedSuspensionMap_of_mem (F : PointedEquivariantMap H
    (RepSuspension H V (resFix H (smul_infty_sphereZero G)))
    (RepSuspension H V (resFix H (smul_infty_sphereZero G))) Smash.base Smash.base)
    {g : G} {a : OnePoint (OrbitRep H)} (hg : g⁻¹ • a ∈ (orbitCollapse H).support)
    (v : OnePoint V) (x : SphereZero G) (w : OnePoint V) (y : SphereZero G)
    (hF : F.1 (Smash.mk (g⁻¹ • v) (g⁻¹ • x)) = Smash.mk w y) :
    (inducedSuspensionMap H F).1 (Smash.mk
      (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (a, v)) x) =
      Smash.mk (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
        (g • (orbitCollapse H).map.1 (g⁻¹ • a), g • w)) (g • y) := by
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  have hL : (sphereSumInv (smul_infty_sphereZero G) φ hφ).1
      (Smash.mk (sphereAdd φ (a, v)) x) = Smash.mk a (Smash.mk v x) :=
    (congrArg _ (sphereSumHomeomorph_mk (smul_infty_sphereZero G) φ a v x).symm).trans
      (Homeomorph.symm_apply_apply _ _)
  change (repSmashMap _ _ (OrbitRep H × V) (inducedSphereZeroMap H)).1
    ((sphereSumMap _ φ hφ).1 ((transferMap₂ (orbitCollapse H) F).1
      ((sphereSumInv (smul_infty_sphereZero G) φ hφ).1 _))) = _
  rw [hL]
  have h1 : (transferMap₂ (hx₀ := smul_infty_sphereZero G) (orbitCollapse H) F).1
      (Smash.mk a (Smash.mk v x)) = Smash.mk (g • (orbitCollapse H).map.1 (g⁻¹ • a))
        (Smash.mk (g • w) (PointedInduced.mk g y)) := by
    refine (CollapseMap.transfer_mk_of_mem _ _ _ _ _ a (Smash.mk v x) hg).trans ?_
    refine congrArg (Smash.mk _) ?_
    change g • (smashInducedUnit _ V).1 (F.1 (Smash.mk (g⁻¹ • v) (g⁻¹ • x))) = _
    rw [hF]
    change Smash.mk (g • w) (g • PointedInduced.mk (1 : G) y) = _
    rw [PointedInduced.smul_mk, mul_one]
  rw [h1]
  refine (congrArg _ (sphereSumHomeomorph_mk _ φ _ _ _)).trans ?_
  exact congrArg (Smash.mk _) (inducedSphereZeroMap_mk H g y)

/-- The induced map is constant at the points `a ∧ (v ∧ x)` for which `a` lies outside the balls
about the points of `G/H`. -/
theorem inducedSuspensionMap_of_forall_notMem (F : PointedEquivariantMap H
    (RepSuspension H V (resFix H (smul_infty_sphereZero G)))
    (RepSuspension H V (resFix H (smul_infty_sphereZero G))) Smash.base Smash.base)
    {a : OnePoint (OrbitRep H)} (ha : ∀ g : G, g⁻¹ • a ∉ (orbitCollapse H).support)
    (v : OnePoint V) (x : SphereZero G) :
    (inducedSuspensionMap H F).1 (Smash.mk
      (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (a, v)) x) =
      Smash.base := by
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  have hL : (sphereSumInv (smul_infty_sphereZero G) φ hφ).1
      (Smash.mk (sphereAdd φ (a, v)) x) = Smash.mk a (Smash.mk v x) :=
    (congrArg _ (sphereSumHomeomorph_mk (smul_infty_sphereZero G) φ a v x).symm).trans
      (Homeomorph.symm_apply_apply _ _)
  change (repSmashMap _ _ (OrbitRep H × V) (inducedSphereZeroMap H)).1
    ((sphereSumMap _ φ hφ).1 ((transferMap₂ (orbitCollapse H) F).1
      ((sphereSumInv (smul_infty_sphereZero G) φ hφ).1 _))) = _
  rw [hL]
  have h1 : (transferMap₂ (hx₀ := smul_infty_sphereZero G) (orbitCollapse H) F).1
      (Smash.mk a (Smash.mk v x)) = Smash.base :=
    CollapseMap.transfer_mk_of_forall_notMem _ _ _ _ _ a (Smash.mk v x) ha
  rw [h1, (sphereSumMap _ φ hφ).2, (repSmashMap _ _ _ _).2]

/-- **The induced map** `S^{A ⊕ V} → S^{A ⊕ V}`, `A = ℂ^{G/H}`, of a pointed `H`-map `f : S^V →
S^V`, where `V` is a representation of `G`: `a ∧ v ↦ g q(g⁻¹a) ∧ g f(g⁻¹v)` if `a` lies in the ball
about `gH`, and `a ∧ v ↦ ∞` if `a` lies in none of these balls. -/
def inducedSphereMap (f : SphereSelfMap H V) : SphereSelfMap G (OrbitRep H × V) :=
  ofSmashZero (inducedSuspensionMap H (subgroupSmashMap H f))

/-- The induced map at a point `a ∧ v` for which `a` lies in the ball about `gH`: its value is
`g q(g⁻¹a) ∧ g f(g⁻¹v)`. -/
theorem inducedSphereMap_of_mem (f : SphereSelfMap H V) {g : G} {a : OnePoint (OrbitRep H)}
    (hg : g⁻¹ • a ∈ (orbitCollapse H).support) (v : OnePoint V) :
    (inducedSphereMap H f).1
      (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (a, v)) =
      sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
        (g • (orbitCollapse H).map.1 (g⁻¹ • a), g • f.1 (g⁻¹ • v)) :=
  (congrArg smashZeroOut.1 (inducedSuspensionMap_of_mem H (subgroupSmashMap H f) hg v (zeroPoint G)
    (f.1 (g⁻¹ • v)) (g⁻¹ • zeroPoint G) rfl)).trans rfl

/-- The induced map sends `a ∧ v` to the base point `∞` if `a` lies in none of the balls about the
points of `G/H`. -/
theorem inducedSphereMap_of_forall_notMem (f : SphereSelfMap H V) {a : OnePoint (OrbitRep H)}
    (ha : ∀ g : G, g⁻¹ • a ∉ (orbitCollapse H).support) (v : OnePoint V) :
    (inducedSphereMap H f).1
      (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (a, v)) = ∞ :=
  congrArg smashZeroOut.1 (inducedSuspensionMap_of_forall_notMem H (subgroupSmashMap H f) ha v
    (zeroPoint G))

/-- **The extension homomorphism on representatives**: for a representation `V` of `G` and a pointed
`H`-map `f : S^V → S^V`, the element `ẽ[f]` is represented by the induced map
`a ∧ v ↦ g q(g⁻¹a) ∧ g f(g⁻¹v)`. -/
theorem stemInduction_stemClass (f : SphereSelfMap H V) :
    stemInduction H (stemClass f) = stemClass (inducedSphereMap H f) := by
  refine (congrArg (stemTransfer H) (subgroupStemEquiv_stemClass H f)).trans ?_
  refine (stemTransfer_stableClass H _).trans ?_
  exact congrArg (fun F ↦ stableClass (PointedEquivariantHomotopyClasses.mk F))
    (smashZeroMap_ofSmashZero _).symm

/-! ### The description by II.(6.9) and the transfer map -/

/-- **The transfer map** `S^{A ⊕ V} ∧ S⁰ → S^{A ⊕ V} ∧ (G₊ ∧_H S⁰)` of the orbit `G/H`, embedded in
`A = ℂ^{G/H}` (T. tom Dieck, *Transformation Groups*, pp. 157, 244). Here `G₊ ∧_H S⁰` is `G/H⁺`. -/
def orbitTransferMap (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] :
    PointedEquivariantMap G (RepSuspension G (OrbitRep H × V) (smul_infty_sphereZero G))
      (RepSuspension G (OrbitRep H × V) (PointedInduced.smul_base (H := H)
        (x₀ := (∞ : SphereZero G)))) Smash.base Smash.base :=
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  transferMap (hy₀ := resFix H (smul_infty_sphereZero G)) (orbitCollapse H)
    ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (fun _ _ ↦ rfl) (.id H Smash.base)

end Representative

end TopComb
