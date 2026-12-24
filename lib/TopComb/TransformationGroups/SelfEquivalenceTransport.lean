module

public import TopComb.TransformationGroups.SelfEquivalenceTube
public import TopComb.TransformationGroups.SelfEquivalenceCollar

/-!
# Deforming self-equivalences of `M_π ×_S Q` for `S = [N(H) ∩ N(K)]/H ⊆ N(H)/H`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), proof of
Theorem V.7.1 (p. 262). The deformations of `TopComb.exists_fibrewiseHomotopy` and
`TopComb.exists_fibrewiseHomotopy_rel` for the group `S(π) ⊆ Homeo_I^G(M_π)`, transported along
`S ≅ S(π)` (`TopComb.normalizerInfQuotientEquiv`) to a principal `S`-bundle `Q`.

* `TopComb.exists_tubeDeformation`: an equivariant bijection of `M_π ×_S Q` over `B` preserving
  the height is homotopic, through maps `[m, q] ↦ [t m, q']` (`t ∈ Homeo_I^G(M_π)`), to an
  `S`-equivalence `[m, q] ↦ [m, q']`.
* `TopComb.exists_tubeDeformation_rel`: the same for a homotopy of such bijections between
  `S`-equivalences, keeping its ends `S`-equivalences.
* `TopComb.smul_and_height_of_fibrewise`: maps `[m, q] ↦ [t m, q']` are equivariant, preserve
  the height and lie over `B`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder
open scoped unitInterval TopComb.CompactOpenHomeomorph TopComb.SecondClassification

namespace TopComb

open MappingCylinder

universe u

section Range

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  {B : Type*} [TopologicalSpace B]
  {X : Type*} [TopologicalSpace X] [MulAction (straighteningHom hHK).range X] {pX : X → B}
  (hX : HasEquivariantCharts (straighteningHom hHK).range pX)

attribute [local instance] smulCommClass_range_straighteningHom balancedProductSMulLeft

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "S'" => (straighteningHom hHK).range

include hG hH hK hX in
/-- **Deforming an equivariant bijection of `M_π ×_{S(π)} X`** to an `S(π)`-equivalence, through
maps `[m, x] ↦ [t m, x']` with `t ∈ Homeo_I^G(M_π)` (Theorem V.3.3(b) with the Straightening
Lemma V.4.1). -/
theorem exists_rangeDeformation [T2Space B] [ParacompactSpace B]
    (Θ : C(BalancedProduct S' Mπ X, BalancedProduct S' Mπ X))
    (hΘp : ∀ z, balancedProj _ Mπ pX (Θ z) = balancedProj _ Mπ pX z) (hΘb : Bijective Θ)
    (hΘG : ∀ (g : G) z, Θ (g • z) = g • Θ z)
    (hΘh : ∀ m x m' x', Θ (BalancedProduct.mk _ m x) = BalancedProduct.mk _ m' x' →
      height π₀ m' = height π₀ m) :
    ∃ Ψ : C(BalancedProduct S' Mπ X × I, BalancedProduct S' Mπ X), (∀ z, Ψ (z, 0) = Θ z) ∧
      (∀ u x, ∃ t : straighteningGroup hHK, ∃ x', pX x' = pX x ∧
        ∀ m, Ψ (BalancedProduct.mk _ m x, u) = BalancedProduct.mk _ (t • m) x') ∧
      ∀ x, ∃ x', ∀ m, Ψ (BalancedProduct.mk _ m x, 1) = BalancedProduct.mk _ m x' := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  have hT := isEmbedding_actionMap_homeomorphSubgroup (straighteningGroup hHK)
  obtain ⟨eqv, heqv⟩ := exists_homotopyEquiv_range_straighteningHom hHK hG hH hK
  exact exists_fibrewiseHomotopy hX hT eqv heqv ⟨Θ, hΘp⟩
    (isGroupEquivalence_top_of_bijective hHK hH hK hX Θ hΘp hΘb hΘG hΘh)

include hG hH hK hX in
/-- **Deforming a homotopy of equivariant bijections of `M_π ×_{S(π)} X` between
`S(π)`-equivalences**, keeping its ends `S(π)`-equivalences, to a homotopy of
`S(π)`-equivalences (Theorem V.3.3(b) for `(B × I, B × ∂I)` with the Straightening Lemma V.4.1). -/
theorem exists_rangeDeformation_rel [T2Space B] [ParacompactSpace B]
    (Θ : C(BalancedProduct S' Mπ X × I, BalancedProduct S' Mπ X))
    (hΘp : ∀ z t, balancedProj _ Mπ pX (Θ (z, t)) = balancedProj _ Mπ pX z)
    (hΘb : ∀ t, Bijective fun z => Θ (z, t)) (hΘG : ∀ (g : G) z t, Θ (g • z, t) = g • Θ (z, t))
    (hΘh : ∀ m x m' x' t, Θ (BalancedProduct.mk _ m x, t) = BalancedProduct.mk _ m' x' →
      height π₀ m' = height π₀ m)
    (hΘ0 : ∀ x, ∃ x', ∀ m, Θ (BalancedProduct.mk _ m x, 0) = BalancedProduct.mk _ m x')
    (hΘ1 : ∀ x, ∃ x', ∀ m, Θ (BalancedProduct.mk _ m x, 1) = BalancedProduct.mk _ m x') :
    ∃ Ψ : C(BalancedProduct S' Mπ X × (I × I), BalancedProduct S' Mπ X),
      (∀ z t, Ψ (z, (t, 0)) = Θ (z, t)) ∧
      (∀ p x, ∃ t : straighteningGroup hHK, ∃ x', pX x' = pX x ∧
        ∀ m, Ψ (BalancedProduct.mk _ m x, p) = BalancedProduct.mk _ (t • m) x') ∧
      (∀ t x, ∃ x', ∀ m, Ψ (BalancedProduct.mk _ m x, (t, 1)) = BalancedProduct.mk _ m x') ∧
      (∀ r x, ∃ x', ∀ m, Ψ (BalancedProduct.mk _ m x, (0, r)) = BalancedProduct.mk _ m x') ∧
      ∀ r x, ∃ x', ∀ m, Ψ (BalancedProduct.mk _ m x, (1, r)) = BalancedProduct.mk _ m x' := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  have hT := isEmbedding_actionMap_homeomorphSubgroup (straighteningGroup hHK)
  obtain ⟨Φ, hΦ0, hΦ1, hΦS, -⟩ := exists_equivariantDeformation_straighteningGroup hHK hH hK hG
  exact exists_fibrewiseHomotopy_rel hX hT Φ hΦ0 hΦ1 hΦS Θ hΘp (fun t =>
    isGroupEquivalence_top_of_bijective hHK hH hK hX _ (fun z => hΘp z t) (hΘb t)
      (fun g z => hΘG g z t) (fun m x m' x' => hΘh m x m' x' t)) hΘ0 hΘ1

end Range

section Transport

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  {B : Type*} [TopologicalSpace B]
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  (hQ : HasEquivariantCharts (normalizerInfQuotient hHK) pQ)

attribute [local instance] smulCommClass_range_straighteningHom balancedProductSMulLeft

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "S" => normalizerInfQuotient hHK

omit [CompactSpace G] [TopologicalSpace B] [TopologicalSpace Q] in
/-- A map of `M_π ×_S Q` which on each fibre is `[m, q] ↦ [t m, q']` with
`t ∈ Homeo_I^G(M_π)` is equivariant, preserves the height and lies over `B`. -/
theorem smul_and_height_of_fibrewise (Ψ : BalancedProduct S Mπ Q → BalancedProduct S Mπ Q)
    (hΨ : ∀ q, ∃ t : straighteningGroup hHK, ∃ q', pQ q' = pQ q ∧
      ∀ m, Ψ (BalancedProduct.mk _ m q) = BalancedProduct.mk _ (t • m) q') :
    (∀ (g : G) z, Ψ (g • z) = g • Ψ z) ∧
      ∀ m q, ∃ m' q', Ψ (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m' q' ∧
        height π₀ m' = height π₀ m ∧ pQ q' = pQ q := by
  refine ⟨fun g z => ?_, fun m q => ?_⟩
  · induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a, q⟩ := z
    obtain ⟨t, q', -, ht⟩ := hΨ q
    change Ψ (BalancedProduct.mk _ (g • a) q) = g • Ψ (BalancedProduct.mk _ a q)
    rw [ht, ht, smul_balancedProduct_mk]
    congr 1
    exact (mem_equivariantHomeomorphOver.1 t.2).1 g a
  · obtain ⟨t, q', hq', ht⟩ := hΨ q
    exact ⟨t • m, q', ht m, (mem_equivariantHomeomorphOver.1 t.2).2 m, hq'⟩

/-- The action of `S(π)` on a principal `S`-space through `S ≅ S(π)`. -/
abbrev rangeAction : MulAction (straighteningHom hHK).range Q :=
  MulAction.compHom Q (normalizerInfQuotientEquiv hHK).symm.toMonoidHom

attribute [local instance low] rangeAction

include hG hH hK hQ in
/-- A principal `S`-bundle is a principal `S(π)`-bundle through `S ≅ S(π)`. -/
theorem hasEquivariantCharts_rangeAction :
    HasEquivariantCharts (straighteningHom hHK).range pQ :=
  HasEquivariantCharts.transport (normalizerInfQuotientEquiv hHK).symm
    (isHomeomorph_normalizerInfQuotientEquiv_symm hHK hG hH hK) (fun _ _ => rfl) hQ

/-- `M_π ×_S Q = M_π ×_{S(π)} Q`. -/
def transportTube : BalancedProduct S Mπ Q ≃ₜ BalancedProduct (straighteningHom hHK).range Mπ Q :=
  balancedProductTransport (normalizerInfQuotientEquiv hHK) (fun _ _ => rfl) fun k x => by
    show (normalizerInfQuotientEquiv hHK).symm (normalizerInfQuotientEquiv hHK k) • x = k • x
    rw [MulEquiv.symm_apply_apply]

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportTube_mk (m : Mπ) (q : Q) :
    transportTube hHK (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m q :=
  rfl

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportTube_symm_mk (m : Mπ) (q : Q) :
    (transportTube hHK).symm (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m q :=
  (transportTube hHK).symm_apply_eq.2 rfl

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportTube_smul (g : G) (z : BalancedProduct S Mπ Q) :
    transportTube hHK (g • z) = g • transportTube hHK z := by
  induction z using Quotient.inductionOn with
  | h z => rfl

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportTube_symm_smul (g : G) (z : BalancedProduct (straighteningHom hHK).range Mπ Q) :
    (transportTube hHK).symm (g • z) = g • (transportTube hHK).symm z :=
  (transportTube hHK).symm_apply_eq.2 (by rw [transportTube_smul, Homeomorph.apply_symm_apply])

include hG hH hK hQ in
theorem balancedProj_transportTube (z : BalancedProduct S Mπ Q) :
    balancedProj _ Mπ pQ (transportTube hHK z) = balancedProj _ Mπ pQ z := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨m, q⟩ := z
  change balancedProj _ Mπ pQ (transportTube hHK (BalancedProduct.mk _ m q)) = _
  rw [transportTube_mk, (hasEquivariantCharts_rangeAction hHK hG hH hK hQ).proj_balancedProj_mk,
    hQ.proj_balancedProj_mk]

/-- The map `z ↦ β Θ_t β⁻¹ z` of `M_π ×_{S(π)} Q` for `β = transportTube`. -/
def transportFamily {Z : Type*} [TopologicalSpace Z]
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q)) :
    C(BalancedProduct (straighteningHom hHK).range Mπ Q × Z,
      BalancedProduct (straighteningHom hHK).range Mπ Q) :=
  ⟨fun p => transportTube hHK (Θ ((transportTube hHK).symm p.1, p.2)),
    (transportTube hHK).continuous.comp (Θ.continuous.comp
      (((transportTube hHK).symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩

/-- The map `(z, t) ↦ β⁻¹ Ψ(β z, t)` of `M_π ×_S Q` for `β = transportTube`. -/
def transportFamilySymm {Z : Type*} [TopologicalSpace Z]
    (Ψ : C(BalancedProduct (straighteningHom hHK).range Mπ Q × Z,
      BalancedProduct (straighteningHom hHK).range Mπ Q)) :
    C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q) :=
  ⟨fun p => (transportTube hHK).symm (Ψ (transportTube hHK p.1, p.2)),
    (transportTube hHK).symm.continuous.comp (Ψ.continuous.comp
      (((transportTube hHK).continuous.comp continuous_fst).prodMk continuous_snd))⟩

section Props

variable {Z : Type*} [TopologicalSpace Z]



omit [CompactSpace G] [TopologicalSpace B] in
theorem transportFamilySymm_mk {Ψ : C(BalancedProduct (straighteningHom hHK).range Mπ Q × Z,
      BalancedProduct (straighteningHom hHK).range Mπ Q)} {m m' : Mπ} {q q' : Q} {z : Z}
    (h : Ψ (BalancedProduct.mk _ m q, z) = BalancedProduct.mk _ m' q') :
    transportFamilySymm hHK Ψ (BalancedProduct.mk _ m q, z) = BalancedProduct.mk _ m' q' := by
  change (transportTube hHK).symm (Ψ (transportTube hHK (BalancedProduct.mk _ m q), z)) = _
  rw [transportTube_mk, h, transportTube_symm_mk]

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportFamilySymm_transportFamily
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q)) (z : BalancedProduct S Mπ Q)
    (t : Z) :
    transportFamilySymm hHK (transportFamily hHK Θ) (z, t) = Θ (z, t) := by
  change (transportTube hHK).symm (transportTube hHK
    (Θ ((transportTube hHK).symm (transportTube hHK z), t))) = _
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

include hG hH hK hQ in
theorem balancedProj_transportFamily
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q))
    (hΘp : ∀ z t, balancedProj _ Mπ pQ (Θ (z, t)) = balancedProj _ Mπ pQ z) (z) (t : Z) :
    balancedProj _ Mπ pQ (transportFamily hHK Θ (z, t)) = balancedProj _ Mπ pQ z := by
  change balancedProj _ Mπ pQ (transportTube hHK (Θ ((transportTube hHK).symm z, t))) = _
  rw [balancedProj_transportTube hHK hG hH hK hQ, hΘp,
    ← balancedProj_transportTube hHK hG hH hK hQ, Homeomorph.apply_symm_apply]

omit [CompactSpace G] [TopologicalSpace B] in
theorem bijective_transportFamily
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q))
    (hΘb : ∀ t, Bijective fun z => Θ (z, t)) (t : Z) :
    Bijective fun z => transportFamily hHK Θ (z, t) :=
  (transportTube hHK).bijective.comp ((hΘb t).comp (transportTube hHK).symm.bijective)

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportFamily_smul
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q))
    (hΘG : ∀ (g : G) z t, Θ (g • z, t) = g • Θ (z, t)) (g : G) (z) (t : Z) :
    transportFamily hHK Θ (g • z, t) = g • transportFamily hHK Θ (z, t) := by
  change transportTube hHK (Θ ((transportTube hHK).symm (g • z), t)) =
    g • transportTube hHK (Θ ((transportTube hHK).symm z, t))
  rw [transportTube_symm_smul, hΘG, transportTube_smul]

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportFamily_height
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q))
    (hΘh : ∀ m q m' q' t, Θ (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m' q' →
      height π₀ m' = height π₀ m) (m : Mπ) (q : Q) (m' : Mπ) (q' : Q) (t : Z)
    (h : transportFamily hHK Θ (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m' q') :
    height π₀ m' = height π₀ m := by
  refine hΘh m q m' q' t ?_
  have h' := congrArg (transportTube hHK).symm h
  change (transportTube hHK).symm (transportTube hHK
    (Θ ((transportTube hHK).symm (BalancedProduct.mk _ m q), t))) = _ at h'
  rwa [Homeomorph.symm_apply_apply, transportTube_symm_mk, transportTube_symm_mk] at h'

omit [CompactSpace G] [TopologicalSpace B] in
theorem transportFamily_mk
    (Θ : C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q)) {m : Mπ} {q q' : Q} {t : Z}
    (h : Θ (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m q') :
    transportFamily hHK Θ (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m q' := by
  change transportTube hHK (Θ ((transportTube hHK).symm (BalancedProduct.mk _ m q), t)) = _
  rw [transportTube_symm_mk, h, transportTube_mk]

end Props

include hG hH hK hQ in
/-- **Deforming an equivariant bijection of the tube to an `S`-equivalence** (Bredon,
*Introduction to Compact Transformation Groups*, proof of Theorem V.7.1, p. 262). An equivariant
bijection `Θ` of `M_π ×_S Q` over `B` preserving the height is homotopic, through maps
`[m, q] ↦ [t m, q']` with `t ∈ Homeo_I^G(M_π)`, to an `S`-equivalence `[m, q] ↦ [m, q']`. -/
theorem exists_tubeDeformation [T2Space B] [ParacompactSpace B]
    (Θ : C(BalancedProduct S Mπ Q × Unit, BalancedProduct S Mπ Q))
    (hΘp : ∀ z t, balancedProj _ Mπ pQ (Θ (z, t)) = balancedProj _ Mπ pQ z)
    (hΘb : ∀ t, Bijective fun z => Θ (z, t)) (hΘG : ∀ (g : G) z t, Θ (g • z, t) = g • Θ (z, t))
    (hΘh : ∀ m q m' q' t, Θ (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m' q' →
      height π₀ m' = height π₀ m) :
    ∃ Ψ : C(BalancedProduct S Mπ Q × I, BalancedProduct S Mπ Q), (∀ z, Ψ (z, 0) = Θ (z, ())) ∧
      (∀ u q, ∃ t : straighteningGroup hHK, ∃ q', pQ q' = pQ q ∧
        ∀ m, Ψ (BalancedProduct.mk _ m q, u) = BalancedProduct.mk _ (t • m) q') ∧
      ∀ q, ∃ q', ∀ m, Ψ (BalancedProduct.mk _ m q, 1) = BalancedProduct.mk _ m q' := by
  have hQ' := hasEquivariantCharts_rangeAction hHK hG hH hK hQ
  let Θ' := (transportFamily hHK Θ).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ ()))
  have h := exists_rangeDeformation hHK hG hH hK hQ' Θ'
    (fun z => balancedProj_transportFamily hHK hG hH hK hQ Θ hΘp z ())
    (bijective_transportFamily hHK Θ hΘb ()) (fun g z => transportFamily_smul hHK Θ hΘG g z ())
    (fun m q m' q' => transportFamily_height hHK Θ hΘh m q m' q' ())
  obtain ⟨Ψ, hΨ0, hΨt, hΨ1⟩ := h
  refine ⟨transportFamilySymm hHK Ψ, fun z => ?_, fun u q => ?_, fun q => ?_⟩
  · have h1 : transportFamilySymm hHK Ψ (z, 0) =
        transportFamilySymm hHK (transportFamily hHK Θ) (z, ()) :=
      congrArg (transportTube hHK).symm (hΨ0 (transportTube hHK z))
    rw [h1, transportFamilySymm_transportFamily]
  · have h1 := hΨt u q
    obtain ⟨t, h2⟩ := h1
    obtain ⟨q', hq', ht⟩ := h2
    exact ⟨t, q', hq', fun m => transportFamilySymm_mk hHK (ht m)⟩
  · have h1 := hΨ1 q
    obtain ⟨q', hq'⟩ := h1
    exact ⟨q', fun m => transportFamilySymm_mk hHK (hq' m)⟩

include hG hH hK hQ in
/-- **Deforming a homotopy of equivariant bijections of the tube between `S`-equivalences**
(Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem V.7.1, p. 262). A
homotopy `Θ_t` of equivariant bijections of `M_π ×_S Q` over `B` preserving the height, `Θ_0` and
`Θ_1` being `S`-equivalences `[m, q] ↦ [m, q']`, is homotopic to a homotopy of `S`-equivalences
through homotopies of maps `[m, q] ↦ [t m, q']` with `t ∈ Homeo_I^G(M_π)` whose ends are
`S`-equivalences. -/
theorem exists_tubeDeformation_rel [T2Space B] [ParacompactSpace B]
    (Θ : C(BalancedProduct S Mπ Q × I, BalancedProduct S Mπ Q))
    (hΘp : ∀ z t, balancedProj _ Mπ pQ (Θ (z, t)) = balancedProj _ Mπ pQ z)
    (hΘb : ∀ t, Bijective fun z => Θ (z, t)) (hΘG : ∀ (g : G) z t, Θ (g • z, t) = g • Θ (z, t))
    (hΘh : ∀ m q m' q' t, Θ (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m' q' →
      height π₀ m' = height π₀ m)
    (hΘ0 : ∀ q, ∃ q', ∀ m, Θ (BalancedProduct.mk _ m q, 0) = BalancedProduct.mk _ m q')
    (hΘ1 : ∀ q, ∃ q', ∀ m, Θ (BalancedProduct.mk _ m q, 1) = BalancedProduct.mk _ m q') :
    ∃ Ψ : C(BalancedProduct S Mπ Q × (I × I), BalancedProduct S Mπ Q),
      (∀ z t, Ψ (z, (t, 0)) = Θ (z, t)) ∧
      (∀ p q, ∃ t : straighteningGroup hHK, ∃ q', pQ q' = pQ q ∧
        ∀ m, Ψ (BalancedProduct.mk _ m q, p) = BalancedProduct.mk _ (t • m) q') ∧
      (∀ t q, ∃ q', ∀ m, Ψ (BalancedProduct.mk _ m q, (t, 1)) = BalancedProduct.mk _ m q') ∧
      (∀ r q, ∃ q', ∀ m, Ψ (BalancedProduct.mk _ m q, (0, r)) = BalancedProduct.mk _ m q') ∧
      ∀ r q, ∃ q', ∀ m, Ψ (BalancedProduct.mk _ m q, (1, r)) = BalancedProduct.mk _ m q' := by
  have hQ' := hasEquivariantCharts_rangeAction hHK hG hH hK hQ
  have hend : ∀ t, (∀ q, ∃ q', ∀ m, Θ (BalancedProduct.mk _ m q, t) =
      BalancedProduct.mk _ m q') → ∀ q, ∃ q', ∀ m, transportFamily hHK Θ
        (BalancedProduct.mk _ m q, t) = BalancedProduct.mk _ m q' := fun t ht q => by
    have h1 := ht q
    obtain ⟨q', hq'⟩ := h1
    exact ⟨q', fun m => transportFamily_mk hHK Θ (hq' m)⟩
  have h := exists_rangeDeformation_rel hHK hG hH hK hQ' (transportFamily hHK Θ)
    (balancedProj_transportFamily hHK hG hH hK hQ Θ hΘp) (bijective_transportFamily hHK Θ hΘb)
    (transportFamily_smul hHK Θ hΘG) (transportFamily_height hHK Θ hΘh) (hend 0 hΘ0)
    (hend 1 hΘ1)
  obtain ⟨Ψ, hΨ0, hΨt, hΨ1, hΨl, hΨr⟩ := h
  have hS : ∀ p, (∀ q, ∃ q', ∀ m, Ψ (BalancedProduct.mk _ m q, p) =
      BalancedProduct.mk _ m q') → ∀ q, ∃ q', ∀ m, transportFamilySymm hHK Ψ
        (BalancedProduct.mk _ m q, p) = BalancedProduct.mk _ m q' := fun p hp q => by
    have h1 := hp q
    obtain ⟨q', hq'⟩ := h1
    exact ⟨q', fun m => transportFamilySymm_mk hHK (hq' m)⟩
  refine ⟨transportFamilySymm hHK Ψ, fun z t => ?_, fun p q => ?_, fun t => hS _ (hΨ1 t),
    fun r => hS _ (hΨl r), fun r => hS _ (hΨr r)⟩
  · have h1 : transportFamilySymm hHK Ψ (z, (t, 0)) =
        transportFamilySymm hHK (transportFamily hHK Θ) (z, t) :=
      congrArg (transportTube hHK).symm (hΨ0 (transportTube hHK z) t)
    rw [h1, transportFamilySymm_transportFamily]
  · have h1 := hΨt p q
    obtain ⟨t, h2⟩ := h1
    obtain ⟨q', hq', ht⟩ := h2
    exact ⟨t, q', hq', fun m => transportFamilySymm_mk hHK (ht m)⟩

end Transport

end TopComb
