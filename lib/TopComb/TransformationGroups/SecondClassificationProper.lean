module

public import TopComb.TransformationGroups.SecondClassificationBridge
public import TopComb.TransformationGroups.SpaceOverGluingCollar
public import TopComb.TransformationGroups.StructureReductionCosetMaps

/-!
# Proper `G`-spaces over a collar

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(pp. 253–254). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups, `π : G/H → G/K` the
canonical projection, `N = N(H)/H` and `S ⊆ N` the image of `N(H) ∩ N(K)`
(`TopComb.normalizerInfQuotient`), acting on the mapping cylinder `M_π` through
`S ≅ S(π)` (`TopComb.normalizerInfQuotientEquiv`).

A `G`-space `W` over `I × B` with orbit types `G/K` over `0 × B` and `G/H` elsewhere is
**proper** (`TopComb.IsProperTube`) when the Tube Theorem V.4.2 holds for it with the canonical
projection `π`: there are a principal `S`-bundle `Q → B` and an equivariant homeomorphism
`M_π ×_S Q ≅ W` over `I × B`. A `G`-space over a space with a collar `c : B × [0, 2] → X` is
proper (`TopComb.IsProper`) when its part over `c(B × [0, 1])` is.

* `TopComb.isProperTube_of_isPreconnected`: if `(G/K)^H` is connected, every such `W` (`B`
  connected, `I × B` hereditarily paracompact) is proper (Bredon, p. 254).
* `TopComb.isProper_of_isProperTube`: properness of the part over the collar gives properness.

**Proof of `isProperTube_of_isPreconnected`.** The Tube Theorem gives cross sections with isotropy
groups `K` over `0 × B` and `H' = a⁻¹ H a ⊆ K` over `(0, 1] × B`. Both `eK` and `aK` lie in
`(G/K)^H`, and `N(H)` is transitive on this connected set, so `a = n k` with `n ∈ N(H)` and
`k ∈ K`. Then `H = k H' k⁻¹`, and translating the cross sections by `k ∈ N(K)` gives cross
sections with isotropy groups `K` and `H`. The Tube Theorem with these sections and the
identification `S ≅ S(π)` give `M_π ×_S Q ≅ W`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification TopComb.CompactOpenHomeomorph Manifold ContDiff

namespace TopComb

open MappingCylinder

universe u v w uQ

section Tube

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) {B : Type v} {W : Type w} [TopologicalSpace B]
  [TopologicalSpace W] [MulAction G W] {κ : I × B → OrbitType G} (s : SpaceOver κ W)

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- **Proper `G`-spaces over `I × B`** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 253–254). A `G`-space `W` over `I × B` is proper for `H ⊆ K` when the Tube Theorem V.4.2 holds
for it with the canonical projection `π : G/H → G/K`: there are a principal `S`-bundle
`p_Q : Q → B`, `S ⊆ N(H)/H` the image of `N(H) ∩ N(K)`, and an equivariant homeomorphism
`M_π ×_S Q ≅ W` over `I × B`, the point `[m, q]` lying over `(1 - height(m), p_Q(q))`. -/
def IsProperTube : Prop :=
  ∃ (Q : Type uQ) (_ : TopologicalSpace Q) (_ : T2Space Q)
    (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B),
    HasEquivariantCharts (normalizerInfQuotient hHK) pQ ∧
    ∃ e : BalancedProduct (normalizerInfQuotient hHK) Mπ Q ≃ₜ W,
      (∀ (g : G) m q,
        e (BalancedProduct.mk _ (g • m) q) = g • e (BalancedProduct.mk _ m q)) ∧
      ∀ m q, s.proj (e (BalancedProduct.mk _ m q)) =
        (σ (height (cosetProjection hHK).toContinuousMap m), pQ q)

omit [IsTopologicalGroup G] in
include hHK in
/-- **Cross sections with the isotropy groups `K` and `H`.** For closed subgroups `H ⊆ K` of a
compact Lie group `G` with `(G/K)^H` connected, a `G`-space over `I × B` with cross sections of
isotropy groups `K` and `H'` (over `0 × U` and `(0, 1] × U`), `H'` of type `G/H` and `H' ⊆ K`, has
cross sections of isotropy groups `K` and `H` (Bredon, *Introduction to Compact Transformation
Groups*, p. 254). -/
theorem hasCylinderSections_of_isPreconnected [ContinuousConstSMul G W]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K))) {H' : Subgroup G}
    (hH'K : H' ≤ K) (hH'H : OrbitType.mk H' = OrbitType.mk H)
    (hs : HasCylinderSections H' K s) : HasCylinderSections H K s := by
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  have htr := isPretransitive_fixedPointsNormalizer_of_isPreconnected (𝓡 d) hH hK hc
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hH'H.symm
  have hmem : ∀ h ∈ H, a * h * a⁻¹ ∈ K := fun h hh => hH'K (ha ▸ ⟨h, hh, rfl⟩)
  have hF₁ : ((1 : G) : G ⧸ K) ∈ fixedPointsNormalizer H K := fun h hh => by
    change ((h * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K)
    rw [QuotientGroup.eq]
    simpa using hHK hh
  have hFa : ((a⁻¹ : G) : G ⧸ K) ∈ fixedPointsNormalizer H K := fun h hh => by
    change ((h * a⁻¹ : G) : G ⧸ K) = ((a⁻¹ : G) : G ⧸ K)
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using K.inv_mem (hmem h hh)
  obtain ⟨n, hn⟩ := htr.exists_smul_eq ⟨_, hF₁⟩ ⟨_, hFa⟩
  have hn' : ((n : G) : G ⧸ K) = ((a⁻¹ : G) : G ⧸ K) := by
    have h : (n : G) • ((1 : G) : G ⧸ K) = ((a⁻¹ : G) : G ⧸ K) := congrArg Subtype.val hn
    rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h
  obtain ⟨k, hk, hka⟩ : ∃ k ∈ K, a⁻¹ = (n : G) * k :=
    ⟨(n : G)⁻¹ * a⁻¹, QuotientGroup.eq.1 hn', (mul_inv_cancel_left _ _).symm⟩
  have ha' : a = k⁻¹ * (n : G)⁻¹ := by rw [← mul_inv_rev, ← hka, inv_inv]
  have hka' : k * a = (n : G)⁻¹ := by rw [ha', mul_inv_cancel_left]
  -- `H = k H' k⁻¹`.
  have hHk : H'.map (MulAut.conj k).toMonoidHom = H := by
    rw [← ha, Subgroup.map_map]
    have hc : ((MulAut.conj k).toMonoidHom.comp (MulAut.conj a).toMonoidHom) =
        (MulAut.conj ((n : G)⁻¹)).toMonoidHom := by
      ext x
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, ← hka', mul_inv_rev, mul_assoc]
    rw [hc]
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Subgroup.mem_normalizer_iff''.1 n.2 y).1 hy
    · intro hx
      refine ⟨(n : G) * x * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.1 n.2 x).1 hx, ?_⟩
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  intro b
  have hb : HasCylinderSectionsAt s H' K b := hs b
  have := hb.smul s (Subgroup.le_normalizer hk)
  rwa [hHk] at this

variable [ContinuousSMul G W] [T2Space W]

/-- **Connectedness of `(G/K)^H` implies properness** (Bredon, *Introduction to Compact
Transformation Groups*, p. 254). Let `G` be a compact Lie group, `H ⊆ K`
closed subgroups with `(G/K)^H` connected, and `W` a Hausdorff `G`-space over `I × B`, `B`
connected and `I × B` hereditarily paracompact, with orbit types `G/K` over `0 × B` and `G/H`
over `(0, 1] × B`. Then `W` is proper. -/
theorem isProperTube_of_isPreconnected [ConnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hBp : HereditarilyParacompact (I × B))
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
    (hKκ : ∀ u, κ (0, u) = OrbitType.mk K) (hHκ : ∀ z : I × B, z.1 ≠ 0 → κ z = OrbitType.mk H) :
    IsProperTube.{u, v, w, max u v w} hHK s := by
  have := t2Space_of_spaceOver s
  have : ParacompactSpace (I × B) := hBp.paracompactSpace
  have : ParacompactSpace B := IsClosedEmbedding.paracompactSpace
    ⟨isEmbedding_prodMkRight (0 : I), (isClosedMap_prodMk_left (0 : I)).isClosed_range⟩
  obtain ⟨-, H', hH'K, -, hH'H, hs'⟩ :=
    exists_hasCylinderSections (H := H) (K := K) s hG hBp hKκ hHκ
  have hs := hasCylinderSections_of_isPreconnected hHK s hG hH hK hc hH'K hH'H hs'
  obtain ⟨X, _, _, _, pX, hX, ⟨e, he, hep⟩, -⟩ := exists_tubeReduction s hG hHK hH hK hs
  let _ : MulAction (normalizerInfQuotient hHK) X :=
    MulAction.compHom X (normalizerInfQuotientEquiv hHK).toMonoidHom
  have hA : ∀ (k : normalizerInfQuotient hHK) (m : Mπ),
      normalizerInfQuotientEquiv hHK k • m = k • m := fun _ _ => rfl
  have hXa : ∀ (k : normalizerInfQuotient hHK) (x : X),
      normalizerInfQuotientEquiv hHK k • x = k • x := fun _ _ => rfl
  refine ⟨X, inferInstance, inferInstance, inferInstance, pX,
    hX.transport (normalizerInfQuotientEquiv hHK)
      (isHomeomorph_normalizerInfQuotientEquiv hHK hG hH hK) hXa,
    (balancedProductTransport (normalizerInfQuotientEquiv hHK) hA hXa).trans e,
    fun g m q => he g m q, fun m q => hep m q⟩

end Tube

section Collar

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) {B : Type v} {X : Type*} {Y : Type w} [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G Y] (c : BoundaryCollar B X)
  {τ : X → OrbitType G} (s : SpaceOver τ Y)

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- **Proper `G`-spaces over a space with a collar** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 253–254). A `G`-space `Y` over `X`, `c : B × [0, 2] → X` a collar of the
boundary, is proper for `H ⊆ K` when its part `Y|c(B × [0, 1])` over the collar is: there are a
principal `S`-bundle `p_Q : Q → B` and an equivariant homeomorphism
`M_π ×_S Q ≅ Y|c(B × [0, 1])` over `c(B × [0, 1])`, the point `[m, q]` lying over
`c(p_Q(q), 1 - height(m))`. -/
def IsProper : Prop :=
  ∃ (Q : Type uQ) (_ : TopologicalSpace Q) (_ : T2Space Q)
    (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B),
    HasEquivariantCharts (normalizerInfQuotient hHK) pQ ∧
    ∃ e : BalancedProduct (normalizerInfQuotient hHK) Mπ Q ≃ₜ ↥(s.proj ⁻¹' range c.onI),
      (∀ (g : G) m q, (e (BalancedProduct.mk _ (g • m) q) : Y) =
        g • (e (BalancedProduct.mk _ m q) : Y)) ∧
      ∀ m q, s.proj (e (BalancedProduct.mk _ m q)) =
        c.onI (pQ q, σ (height (cosetProjection hHK).toContinuousMap m))

omit [CompactSpace G] in
/-- **Properness from the part over the collar.** Let `W` be a `G`-space over `I × B` with an
equivariant homeomorphism `j : W ≅ Y|c(B × [0, 1])` carrying the fiber over `(t, b)` to the fiber
over `c(b, t)`. If `W` is proper, so is `Y`. -/
theorem isProper_of_isProperTube {W : Type*} [TopologicalSpace W] [MulAction G W]
    {κ : I × B → OrbitType G} (s' : SpaceOver κ W) (j : W ≃ₜ ↥(s.proj ⁻¹' range c.onI))
    (hj : ∀ (g : G) w, (j (g • w) : Y) = g • (j w : Y))
    (hjp : ∀ w, s.proj (j w) = c.onI ((s'.proj w).2, (s'.proj w).1))
    (h : IsProperTube.{u, v, _, uQ} hHK s') : IsProper.{u, v, w, uQ} hHK c s := by
  obtain ⟨Q, _, _, _, pQ, hQ, e, he, hep⟩ := h
  refine ⟨Q, inferInstance, inferInstance, inferInstance, pQ, hQ, e.trans j, fun g m q => ?_,
    fun m q => ?_⟩
  · change (j (e _) : Y) = g • (j (e _) : Y)
    rw [he, hj]
  · change s.proj (j (e _)) = _
    rw [hjp, hep]

end Collar

end TopComb
