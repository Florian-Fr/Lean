module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OriginInclusion

/-!
# The transfer of an orbit of a compact Lie group

Let `H` be a closed subgroup of a compact Lie group `G`, and let `X` and `Y` be pointed `G`-spaces.
The transfer of the orbit `G/H` is the homomorphism `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` which is the composite
of the map `S⁰ → S^L` for the tangent representation `L` of `G/H`, the Wirthmüller isomorphism
`ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` and the action map `G₊ ∧_H Y → Y`, `[g, y] ↦ g y`.

* `TopComb.OrbitTube.wirthmullerMap_of_collapse`: the construction (6.13) in terms of the collapse
  map `S^V → G₊ ∧_H S^W` of a tubular neighbourhood.
* `TopComb.OrbitTube.orbitMap`: for an orbit `G/H` in a representation `V` with a tubular
  neighbourhood, the pointed `G`-map `S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ Y)` of a pointed `H`-map
  `f : S^U ∧ X → S^U ∧ Y`; it is `g(v + w) ∧ z ↦ g w^ ∧ g f(g⁻¹ z)`, `w^ = w / (1 - ‖w‖)`, on the
  tube and constant outside of the tube.
* `TopComb.OrbitTube.orbitTransferMap`: **the transfer map**
  `S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ (G₊ ∧_H X))`, `g(v + w) ∧ (u ∧ x) ↦ g w^ ∧ (u ∧ [g, g⁻¹ x])`.
* `TopComb.StableClassesOver.orbitTransferLie`: the transfer `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)`; its value on
  representatives is `TopComb.StableClassesOver.orbitTransferLie_stableClassOver`.
* `TopComb.StableClassesOver.orbitTransferLie_inducedEquivOfIsClosed`: under the isomorphism
  `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
  II.(6.9), the transfer is the composition with the transfer map (p. 244).
* `TopComb.StableClassesOver.discreteEquiv_orbitTransferLie`: the transfer for finite groups.
-/

@[expose] public section

noncomputable section

open Set Topology Manifold Module

open scoped ContDiff Manifold

universe v

namespace TopComb

/-! ### The action map -/

/-- The pointed `G`-map `G₊ ∧_H Y → Y`, `[g, y] ↦ g y`, for a pointed `G`-space `Y`. -/
def PointedInduced.act {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (hy₀ : ∀ g : G, g • y₀ = y₀) :
    PointedEquivariantMap G (PointedInduced (H := H) y₀) Y PointedInduced.base y₀ :=
  PointedInduced.extend hy₀ (.id H y₀)

theorem PointedInduced.act_mk {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (hy₀ : ∀ g : G, g • y₀ = y₀) (g : G) (y : Y) :
    (PointedInduced.act H hy₀).1 (PointedInduced.mk g y) = g • y :=
  PointedInduced.extend_apply hy₀ (.id H y₀) g y

/-- The action map is natural. -/
theorem PointedInduced.act_inducedMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} {Y Y' : Type*} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) [TopologicalSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] {y₀' : Y'} (hy₀' : ∀ g : G, g • y₀' = y₀')
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (g : G) (y : Y) :
    (PointedInduced.act H hy₀').1 ((InducedSpace.inducedMap (G := G) (β.res H)).1
      (PointedInduced.mk g y)) = β.1 ((PointedInduced.act H hy₀).1 (PointedInduced.mk g y)) := by
  have h2 : (InducedSpace.inducedMap (G := G) (β.res H)).1 (PointedInduced.mk g y) =
      PointedInduced.mk g (β.1 y) := by
    refine (PointedInduced.extend_apply _ _ g y).trans ?_
    change g • PointedInduced.mk (1 : G) (β.1 y) = _
    rw [PointedInduced.smul_mk, mul_one]
  exact (congrArg (PointedInduced.act H hy₀').1 h2).trans ((PointedInduced.act_mk hy₀' g _).trans
    ((β.1.map_smul g y).symm.trans (congrArg β.1 (PointedInduced.act_mk hy₀ g y).symm)))

/-! ### Representatives -/

/-- The map of homotopy classes of a pointed `G`-map `β : Y → Y'` is compatible with the
identification `S^V ∧ (S^A ∧ Y) ≅ S^{V ⊕ A} ∧ Y`. -/
theorem repClassesMap_assocClasses {G : Type*} [Group G] {V A : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A] {X Y Y' : Type*}
    [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y]
    [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Y'] [MulAction G Y']
    {y₀' : Y'} {hy₀' : ∀ g : G, g • y₀' = y₀'} (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (F : PointedEquivariantMap G (RepSuspension G V (suspBase A hx₀))
      (RepSuspension G V (suspBase A hy₀)) Smash.base Smash.base) :
    (repClassesMap (V × A) (.id G x₀) β (assocClasses (.mk F)) : RepClasses hx₀ hy₀' (V × A)) =
      assocClasses (.mk ((repSmashMap (suspBase A hy₀) (suspBase A hy₀') V
        (repSmashMap hy₀ hy₀' A β)).comp F)) := by
  have h1 : ∀ z : RepSuspension G V (suspBase A hy₀),
      (repSmashMap hy₀ hy₀' (V × A) β).1 ((assocMap hy₀).1 z) = (assocMap hy₀').1
        ((repSmashMap (suspBase A hy₀) (suspBase A hy₀') V (repSmashMap hy₀ hy₀' A β)).1 z) :=
    fun z ↦ by
      induction z using smash₂_induction with
      | h v u y =>
        refine (congrArg (repSmashMap hy₀ hy₀' (V × A) β).1
          (sphereSumHomeomorph_mk hy₀ (LinearEquiv.refl ℝ (V × A)) v u y)).trans ?_
        exact (sphereSumHomeomorph_mk hy₀' (LinearEquiv.refl ℝ (V × A)) v u (β.1 y)).symm
  refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
    fun z ↦ ?_))
  refine Eq.trans ?_ (h1 (F.1 ((assocInv hx₀).1 z)))
  refine congrArg (fun z ↦ (repSmashMap hy₀ hy₀' (V × A) β).1 ((assocMap hy₀).1 (F.1
    ((assocInv hx₀).1 z)))) ?_
  change (repSmashMap hx₀ hx₀ (V × A) (.id G x₀)).1 z = z
  rw [repSmashMap_id]
  rfl

namespace OrbitTube

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {s : LocalSection H L} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W]
  (T : OrbitTube s V W) [FiniteDimensional ℝ W] [ContinuousSMul G V] [SMulCommClass H ℝ W]

section Collapse

variable {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  (hy₀ : ∀ h : H, h • y₀ = y₀) {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀)

/-- **The construction (6.13) in terms of the collapse map** (T. tom Dieck, *Transformation Groups*,
p. 148): if the collapse map `S^V → G₊ ∧_H S^W` sends `a` to `[g, b]` and if
`f(g⁻¹ z) = l ∧ y ∈ S^L ∧ Y`, then the `G`-map `S^V ∧ Z → S^V ∧ (G₊ ∧_H Y)` of `f` sends `a ∧ z` to
`g(l + b) ∧ [g, y]`. -/
theorem wirthmullerMap_of_collapse
    (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base) {a : OnePoint V} {g : G}
    {b : OnePoint W} (ha : T.collapse.1 a = PointedInduced.mk g b) {z : Z} {l : OnePoint L} {y : Y}
    (h : f.1 (g⁻¹ • z) = Smash.mk l y) :
    (T.wirthmullerMap hy₀ hz₀ f).1 (Smash.mk a z) =
      Smash.mk (g • sphereAdd T.sum (l, b)) (PointedInduced.mk g y) := by
  refine (T.transferMap_of_collapse hz₀ Smash.smul_base _ ha z).trans ?_
  change g • (T.sumUnit hy₀).1 (Smash.mk b (f.1 (g⁻¹ • z))) = _
  rw [h, sumUnit_mk, Smash.smul_mk, PointedInduced.smul_mk, mul_one]

end Collapse

variable [T2Space G] [CompactSpace H] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [ContinuousSMul G U]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

section Source

variable {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  (hy₀ : ∀ h : H, h • y₀ = y₀)

omit [T2Space G] in
/-- The Wirthmüller map of the composite of `f : S^U ∧ X → S^U ∧ Y` with the inclusion of the
origin `Y → S^L ∧ Y`. -/
theorem suspendedMap_originMap_mk (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U hy₀) Smash.base Smash.base) (g : G) {w : W} (hw : ‖w‖ ≤ 1)
    {z : RepSuspension G U hx₀} {u : OnePoint U} {y : Y}
    (h : f.1 ((toRes H hx₀ U).1 (g⁻¹ • z)) = Smash.mk u y) :
    (T.suspendedMap hy₀ hx₀ ((repSmashMap hy₀ (suspBase L hy₀) U (originMap L hy₀)).comp f)).1
        (Smash.mk ((g • T.slice w : V) : OnePoint V) z) =
      Smash.mk (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w))
        (Smash.mk (g • u) (PointedInduced.mk g y)) := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  have h1 : ((exchange hy₀ U L).comp (((repSmashMap hy₀ (suspBase L hy₀) U
      (originMap L hy₀)).comp f).comp (toRes H hx₀ U))).1 (g⁻¹ • z) =
        Smash.mk ((0 : L) : OnePoint L) (Smash.mk u y) := by
    refine (congrArg (fun z ↦ (exchange hy₀ U L).1 ((repSmashMap hy₀ (suspBase L hy₀) U
      (originMap L hy₀)).1 z)) h).trans ?_
    exact exchange_mk hy₀ U L u ((0 : L) : OnePoint L) y
  refine (congrArg (repSmashMap PointedInduced.smul_base (suspBase U PointedInduced.smul_base) V
    (InducedSpace.inducedSmash hy₀ U)).1 (T.wirthmullerMap_mk_of_eq (suspBase U hy₀)
      (suspBase U hx₀) _ g hw h1)).trans ?_
  refine congrArg (Smash.mk _) ((InducedSpace.inducedSmash_mk hy₀ U g _).trans ?_)
  change g • (Smash.mk u (PointedInduced.mk (1 : G) y) :
    RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := y₀))) = _
  rw [Smash.smul_mk, PointedInduced.smul_mk, mul_one]

omit [T2Space G] in
/-- **The construction (6.13) for suspensions in terms of the collapse map** (T. tom Dieck,
*Transformation Groups*, p. 148): if the collapse map `S^V → G₊ ∧_H S^W` sends `a` to `[g, b]` and
if `f(g⁻¹ z) = u ∧ (l ∧ y)` in `S^U ∧ (S^L ∧ Y)`, then the `G`-map
`S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ (G₊ ∧_H Y))` of `f` sends `a ∧ z` to
`g(l + b) ∧ (g u ∧ [g, y])`. -/
theorem suspendedMap_of_collapse (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) {a : OnePoint V} {g : G}
    {b : OnePoint W} (ha : T.collapse.1 a = PointedInduced.mk g b) {z : RepSuspension G U hx₀}
    {u : OnePoint U} {l : OnePoint L} {y : Y}
    (h : f.1 ((toRes H hx₀ U).1 (g⁻¹ • z)) = Smash.mk u (Smash.mk l y)) :
    (T.suspendedMap hy₀ hx₀ f).1 (Smash.mk a z) =
      Smash.mk (g • sphereAdd T.sum (l, b)) (Smash.mk (g • u) (PointedInduced.mk g y)) := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  have h1 : ((exchange hy₀ U L).comp (f.comp (toRes H hx₀ U))).1 (g⁻¹ • z) =
      Smash.mk l (Smash.mk u y) :=
    (congrArg (exchange hy₀ U L).1 h).trans (exchange_mk hy₀ U L u l y)
  refine (congrArg (repSmashMap PointedInduced.smul_base (suspBase U PointedInduced.smul_base) V
    (InducedSpace.inducedSmash hy₀ U)).1 (T.wirthmullerMap_of_collapse (suspBase U hy₀)
      (suspBase U hx₀) _ ha h1)).trans ?_
  refine congrArg (Smash.mk _) ((InducedSpace.inducedSmash_mk hy₀ U g _).trans ?_)
  change g • (Smash.mk u (PointedInduced.mk (1 : G) y) :
    RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := y₀))) = _
  rw [Smash.smul_mk, PointedInduced.smul_mk, mul_one]

omit [T2Space G] in
/-- The Wirthmüller map sends `a ∧ z` to the base point if the collapse map sends `a` to the base
point. -/
theorem suspendedMap_of_collapse_eq_base (f : PointedEquivariantMap H
      (RepSuspension H U (resFix H hx₀)) (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base)
    {a : OnePoint V} (ha : T.collapse.1 a = PointedInduced.base) (z : RepSuspension G U hx₀) :
    (T.suspendedMap hy₀ hx₀ f).1 (Smash.mk a z) = Smash.base := by
  obtain ⟨⟨u, q⟩, h⟩ := Smash.exists_mk_eq (f.1 ((toRes H hx₀ U).1 ((1 : G)⁻¹ • z)))
  obtain ⟨⟨l, y⟩, rfl⟩ := Smash.exists_mk_eq q
  have ha' : T.collapse.1 a = PointedInduced.mk (1 : G) (OnePoint.infty : OnePoint W) :=
    ha.trans (PointedInduced.mk_basepoint _).symm
  rw [T.suspendedMap_of_collapse hx₀ hy₀ f ha' h.symm, sphereAdd_infty_right, onePoint_smul_infty]
  exact Smash.mk_left _

omit [T2Space G] in
/-- The Wirthmüller map is constant outside of the tube. -/
theorem suspendedMap_of_forall_ne (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) {a : OnePoint V}
    (h : ∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V))
    (z : RepSuspension G U hx₀) :
    (T.suspendedMap hy₀ hx₀ f).1 (Smash.mk a z) = Smash.base := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  exact (congrArg (repSmashMap PointedInduced.smul_base (suspBase U PointedInduced.smul_base) V
    (InducedSpace.inducedSmash hy₀ U)).1 (T.wirthmullerMap_of_forall_ne (suspBase U hy₀)
      (suspBase U hx₀) _ h z)).trans (repSmashMap _ _ V _).2

end Source

/-- **The transfer map** `S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ (G₊ ∧_H X))` of an orbit `G/H` in the
representation `V` with a tubular neighbourhood (T. tom Dieck, *Transformation Groups*, pp. 148 and
244): `g(v + w) ∧ (u ∧ x) ↦ g w^ ∧ (u ∧ [g, g⁻¹ x])` on the tube, where `w^ = w / (1 - ‖w‖)`, and
constant outside of the tube. For `X = S⁰` the target is `S^V ∧ (S^U ∧ G/H⁺)`. -/
def orbitTransferMap (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [DistribMulAction G U] [ContinuousSMul G U] :
    PointedEquivariantMap G (RepSuspension G V (suspBase U hx₀)) (RepSuspension G V
      (suspBase U (PointedInduced.smul_base (H := H) (x₀ := x₀)))) Smash.base Smash.base :=
  T.suspendedMap (resFix H hx₀) hx₀ (repSmashMap (resFix H hx₀) (suspBase L (resFix H hx₀)) U
    (originMap L (resFix H hx₀)))

omit [T2Space G] in
theorem orbitTransferMap_mk (g : G) {w : W} (hw : ‖w‖ ≤ 1) (u : OnePoint U) (x : X) :
    (T.orbitTransferMap hx₀ U).1 (Smash.mk ((g • T.slice w : V) : OnePoint V) (Smash.mk u x)) =
      Smash.mk (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w))
        (Smash.mk u (PointedInduced.mk g (g⁻¹ • x))) := by
  refine (T.suspendedMap_originMap_mk hx₀ (resFix H hx₀) (.id H Smash.base) g hw
    (z := Smash.mk u x) (u := g⁻¹ • u) (y := g⁻¹ • x) rfl).trans ?_
  rw [smul_inv_smul]

omit [T2Space G] in
theorem orbitTransferMap_of_forall_ne {a : OnePoint V}
    (h : ∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V))
    (z : RepSuspension G U hx₀) : (T.orbitTransferMap hx₀ U).1 (Smash.mk a z) = Smash.base :=
  T.suspendedMap_of_forall_ne hx₀ (resFix H hx₀) _ h z

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- **The transfer on representatives**: the pointed `G`-map `S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ Y)` of
a pointed `H`-map `f : S^U ∧ X → S^U ∧ Y`, for an orbit `G/H` in the representation `V` with a
tubular neighbourhood; see `TopComb.OrbitTube.orbitMap_mk`. -/
def orbitMap (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G V (suspBase U hx₀)) (RepSuspension G V
      (suspBase U hy₀)) Smash.base Smash.base :=
  (repSmashMap (suspBase U PointedInduced.smul_base) (suspBase U hy₀) V
    (repSmashMap PointedInduced.smul_base hy₀ U (PointedInduced.act H hy₀))).comp
      (T.suspendedMap (resFix H hy₀) hx₀ ((repSmashMap (resFix H hy₀) (suspBase L (resFix H hy₀)) U
        (originMap L (resFix H hy₀))).comp f))

omit [T2Space G] in
/-- `g(v + w) ∧ z ↦ g w^ ∧ g f(g⁻¹ z)` for `‖w‖ ≤ 1`, where `w^ = w / (1 - ‖w‖)`. -/
theorem orbitMap_mk (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base) (g : G) {w : W} (hw : ‖w‖ ≤ 1)
    (z : RepSuspension G U hx₀) :
    (T.orbitMap hx₀ hy₀ f).1 (Smash.mk ((g • T.slice w : V) : OnePoint V) z) =
      Smash.mk (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w))
        (g • (ofRes H hy₀ U).1 (f.1 ((toRes H hx₀ U).1 (g⁻¹ • z)))) := by
  obtain ⟨⟨u, y⟩, h⟩ := Smash.exists_mk_eq (f.1 ((toRes H hx₀ U).1 (g⁻¹ • z)))
  refine (congrArg (repSmashMap (suspBase U PointedInduced.smul_base) (suspBase U hy₀) V
    (repSmashMap PointedInduced.smul_base hy₀ U (PointedInduced.act H hy₀))).1
      (T.suspendedMap_originMap_mk hx₀ (resFix H hy₀) f g hw h.symm)).trans ?_
  rw [← h]
  exact congrArg (fun y ↦ Smash.mk _ (Smash.mk (g • u) y)) (PointedInduced.act_mk hy₀ g y)

omit [T2Space G] in
theorem orbitMap_of_forall_ne (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base) {a : OnePoint V}
    (h : ∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V))
    (z : RepSuspension G U hx₀) : (T.orbitMap hx₀ hy₀ f).1 (Smash.mk a z) = Smash.base :=
  (congrArg (repSmashMap (suspBase U PointedInduced.smul_base) (suspBase U hy₀) V
    (repSmashMap PointedInduced.smul_base hy₀ U (PointedInduced.act H hy₀))).1
      (T.suspendedMap_of_forall_ne hx₀ (resFix H hy₀) _ h z)).trans (repSmashMap _ _ V _).2

omit [T2Space G] in
/-- If `f : S^U ∧ X → S^U ∧ Y` is the restriction of a pointed `G`-map
`F : S^U ∧ (G₊ ∧_H X) → S^U ∧ Y` along `x ↦ [e, x]`, then the `G`-map of `f` is the composite of the
transfer map with `id ∧ F`. -/
theorem orbitMap_restrict (F : PointedEquivariantMap G
      (RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := x₀))) (RepSuspension G U hy₀)
        Smash.base Smash.base) :
    T.orbitMap hx₀ hy₀ ((repSmashMap (resFix H hy₀) (resFix H hy₀) U (.id H y₀)).comp
      ((resMap H F).comp (repSmashMap (resFix H hx₀) (resFix H PointedInduced.smul_base) U
        (InducedSpace.unit x₀)))) =
      (repSmashMap (suspBase U PointedInduced.smul_base) (suspBase U hy₀) V F).comp
        (T.orbitTransferMap hx₀ U) := by
  refine Smash.map_ext fun a z ↦ ?_
  rcases T.tube_cases (B := X) a with ⟨g, w, hw, rfl⟩ | ⟨h, -⟩
  · refine (T.orbitMap_mk hx₀ hy₀ _ g hw.le z).trans ?_
    obtain ⟨⟨u, x⟩, rfl⟩ := Smash.exists_mk_eq z
    refine Eq.trans ?_ (congrArg (repSmashMap (suspBase U PointedInduced.smul_base)
      (suspBase U hy₀) V F).1 (T.orbitTransferMap_mk hx₀ g hw.le u x)).symm
    refine congrArg (Smash.mk _) ?_
    have h1 : ∀ z : RepSuspension G U hy₀, (ofRes H hy₀ U).1 ((repSmashMap (resFix H hy₀)
        (resFix H hy₀) U (.id H y₀)).1 ((toRes H hy₀ U).1 z)) = z := fun z ↦ by
      rw [repSmashMap_id]
      exact ofRes_toRes H hy₀ z
    refine (congrArg (g • ·) (h1 (F.1 (Smash.mk (g⁻¹ • u)
      (PointedInduced.mk (1 : G) (g⁻¹ • x)))))).trans ((F.1.map_smul g _).symm.trans ?_)
    rw [Smash.smul_mk, smul_inv_smul, PointedInduced.smul_mk, mul_one]
  · exact (T.orbitMap_of_forall_ne hx₀ hy₀ _ h z).trans ((congrArg _
      (T.orbitTransferMap_of_forall_ne hx₀ h z)).trans (repSmashMap _ _ V F).2).symm

end OrbitTube

/-! ### The transfer -/

namespace StableClassesOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
  (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

/-- **The transfer** `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of the orbit `G/H` of a compact Lie group `G`, for
pointed `G`-spaces `X` and `Y`: the composite
`ω₀ᴴ(X; Y) → ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴳ(X; Y)` of the homomorphism induced by
`S⁰ ⊂ S^L`, of the Wirthmüller isomorphism and of the homomorphism induced by `[g, y] ↦ g y`. -/
def orbitTransferLie :
    StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀) →+
      StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀ :=
  (mapHom (.id G x₀) (PointedInduced.act H hy₀)).comp
    ((wirthmullerCompactLie (hx₀ := hx₀) hL hθ).toAddMonoidHom.comp
      (mapHom (.id H x₀) (originMap L (resFix H hy₀))))

theorem orbitTransferLie_apply
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
    (orbitTransferLie hL hθ z : StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) =
      mapHom (.id G x₀) (PointedInduced.act H hy₀) (wirthmullerCompactLie hL hθ
        (mapHom (.id H x₀) (originMap L (resFix H hy₀)) z : StableClassesOver
          (AdmissibleReps.continuous H) (resFix H hx₀)
          (suspBase L (resFix H hy₀))) :
            StableClassesOver (AdmissibleReps.continuous G) hx₀
              (PointedInduced.smul_base (H := H) (x₀ := y₀))) := rfl

/-- **The transfer on representatives**: for each continuous representation `V` of `G`, each orbit
`G/H` in `V` and each tubular neighbourhood of this orbit, the class of `f : S^U ∧ X → S^U ∧ Y` is
mapped to the class of `g(v + w) ∧ z ↦ g w^ ∧ g f(g⁻¹ z)`. -/
theorem orbitTransferLie_stableClassOver {s : LocalSection H L} (hs : IsTangentSection I hH θ s)
    {V : ComplexRep G} (hV : V ∈ AdmissibleReps.continuous G) [ContinuousSMul G V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] (T : OrbitTube s V W) {U : ComplexRep G}
    (hU : U ∈ AdmissibleReps.continuous G) [ContinuousSMul G U]
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base) :
    (orbitTransferLie hL hθ (stableClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk f) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
          StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) =
      stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU)
        (assocClasses (.mk (T.orbitMap hx₀ hy₀ f))) := by
  have h1 : (mapHom (.id H x₀) (originMap L (resFix H hy₀)) (stableClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk f)) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
          (suspBase L (resFix H hy₀))) = stableClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU))
        (.mk ((repSmashMap (resFix H hy₀) (suspBase L (resFix H hy₀)) U
          (originMap L (resFix H hy₀))).comp f)) := by
    refine (mapHom_stableClassOver _ _ _ _).trans (congrArg (stableClassOver _) ?_)
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun z ↦ ?_))
    refine congrArg (fun z ↦ (repSmashMap (resFix H hy₀) (suspBase L (resFix H hy₀)) U
      (originMap L (resFix H hy₀))).1 (f.1 z)) ?_
    change (repSmashMap (resFix H hx₀) (resFix H hx₀) U (.id H x₀)).1 z = z
    rw [repSmashMap_id]
    rfl
  refine (congrArg (fun z ↦ mapHom (.id G x₀) (PointedInduced.act H hy₀)
    (wirthmullerCompactLie (hx₀ := hx₀) hL hθ z)) h1).trans ?_
  refine (congrArg (mapHom (.id G x₀) (PointedInduced.act H hy₀))
    (wirthmullerCompactLie_stableClassOver hL hθ hs hV T hU _)).trans ?_
  exact (mapHom_stableClassOver _ _ _ _).trans (congrArg (stableClassOver _)
    (repClassesMap_assocClasses _ _))

/-- **The transfer and II.(6.9)** (T. tom Dieck, *Transformation Groups*, p. 244): if an element of
`ω₀ᴴ(X; Y)` corresponds under the isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` of II.(6.9) to the
class of `F : S^U ∧ (G₊ ∧_H X) → S^U ∧ Y`, then its transfer is the class of the composite
`S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ (G₊ ∧_H X)) → S^V ∧ (S^U ∧ Y)` of the transfer map with `id ∧ F`. -/
theorem orbitTransferLie_inducedEquivOfIsClosed {s : LocalSection H L}
    (hs : IsTangentSection I hH θ s)
    {V : ComplexRep G} (hV : V ∈ AdmissibleReps.continuous G) [ContinuousSMul G V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] (T : OrbitTube s V W) {U : ComplexRep G}
    (hU : U ∈ AdmissibleReps.continuous G) [ContinuousSMul G U]
    (F : PointedEquivariantMap G
      (RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := x₀))) (RepSuspension G U hy₀)
        Smash.base Smash.base) :
    (orbitTransferLie hL hθ (inducedEquivOfIsClosed hH (stableClassOver hU (.mk F)) :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) =
      stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU) (assocClasses
        (.mk ((repSmashMap (suspBase U PointedInduced.smul_base) (suspBase U hy₀) V F).comp
          (T.orbitTransferMap hx₀ U)))) := by
  rw [← T.orbitMap_restrict]
  exact (congrArg (orbitTransferLie hL hθ) (inducedHom_stableClassOver
    (continuous_le_comap_subtype H) hU (.mk F))).trans
      (orbitTransferLie_stableClassOver hL hθ hs hV T hU _)

/-- **The transfer is natural** in the pointed `G`-spaces `X` and `Y`. -/
theorem orbitTransferLie_mapHom {X' : Type*} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {x₀' : X'} {hx₀' : ∀ g : G, g • x₀' = x₀'} {Y' : Type*}
    [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y'] {y₀' : Y'}
    {hy₀' : ∀ g : G, g • y₀' = y₀'} (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
    (orbitTransferLie hL hθ (mapHom (α.res H) (β.res H) z :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀') (resFix H hy₀')) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀' hy₀') =
      mapHom α β (orbitTransferLie hL hθ z :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) := by
  have h1 : (mapHom (.id H x₀') (originMap L (resFix H hy₀')) (mapHom (α.res H) (β.res H) z :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀') (resFix H hy₀')) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀')
          (suspBase L (resFix H hy₀'))) =
      mapHom (α.res H) (repSmashMap (resFix H hy₀) (resFix H hy₀') L (β.res H))
        (mapHom (.id H x₀) (originMap L (resFix H hy₀)) z : StableClassesOver
          (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L (resFix H hy₀))) := by
    rw [mapHom_mapHom, mapHom_mapHom, originMap_comp L (resFix H hy₀) (resFix H hy₀') (β.res H)]
    rfl
  have h3 : (PointedInduced.act H hy₀').comp (InducedSpace.inducedMap (G := G) (β.res H)) =
      β.comp (PointedInduced.act H hy₀) := by
    refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
    obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    exact PointedInduced.act_inducedMap hy₀ hy₀' β g y
  let w : StableClassesOver (AdmissibleReps.continuous G) hx₀
    (PointedInduced.smul_base (H := H) (x₀ := y₀)) := wirthmullerCompactLie hL hθ
      (mapHom (.id H x₀) (originMap L (resFix H hy₀)) z)
  have h4 : (wirthmullerCompactLie hL hθ (mapHom (α.res H) (repSmashMap (resFix H hy₀)
      (resFix H hy₀') L (β.res H)) (mapHom (.id H x₀) (originMap L (resFix H hy₀)) z :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
          (suspBase L (resFix H hy₀))) :
          StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀')
            (suspBase L (resFix H hy₀'))) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀' PointedInduced.smul_base) =
      mapHom α (InducedSpace.inducedMap (β.res H)) w :=
    wirthmullerCompactLie_mapHom hL hθ α (β.res H)
      (mapHom (.id H x₀) (originMap L (resFix H hy₀)) z)
  refine (congrArg (fun z ↦ mapHom (.id G x₀') (PointedInduced.act H hy₀')
    (wirthmullerCompactLie (hx₀ := hx₀') hL hθ z)) h1).trans ?_
  refine (congrArg (mapHom (.id G x₀') (PointedInduced.act H hy₀')) h4).trans ?_
  refine (mapHom_mapHom _ _ _ _ w).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ w).symm)
  rw [h3]
  rfl

section Finite

variable [DiscreteTopology G] [Finite G]

/-- **The transfer for finite groups**: for a finite group `G` the transfer is the composite of the
isomorphism `w : ω₀ᴴ(X; Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` with the homomorphism induced by `[g, y] ↦ g y`. -/
theorem discreteEquiv_orbitTransferLie
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
    discreteEquiv (orbitTransferLie hL hθ z :
      StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) =
        StableClasses.mapHom (.id G x₀) (PointedInduced.act H hy₀)
          (StableClasses.wirthmullerEquiv (discreteEquiv z) :
            StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) :=
  (discreteEquiv_mapHom _ _ _).trans (congrArg (StableClasses.mapHom (.id G x₀)
    (PointedInduced.act H hy₀)) (discreteEquiv_wirthmullerCompactLie hL hθ z))

end Finite

end StableClassesOver

end TopComb
