module

public import TopComb.EquivariantHomotopy.StableSplitting.SplittingMap
public import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
public import TopComb.EquivariantHomotopy.WirthmullerLie.OriginInclusion

/-!
# The `H`-fixed points of `G₊ ∧_N Q` and of `S^L ∧ Q`

Let `H` be a closed subgroup of a compact Lie group `G`, let `N` be its normalizer and `W = N/H`.
Let `Q` be a pointed `W`-space on which `W` acts freely outside the base point.

* `TopComb.inducedModelLie`: the `H`-fixed points of `G₊ ∧_N Q` are the points `[e, q]`.
* `TopComb.originModel`: if `0` is the only `H`-fixed vector of the `N`-module `L`, then the
  `H`-fixed points of `S^L ∧ Q` are the points `0 ∧ q`. The tangent space `L` of `G/N` at `eN` has
  this property (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Exercise 5 of II.7,
  p. 155).

These facts enter in the proof of II.(7.7) of the book for the maps
`ω_nᴺ(S^L ∧ EW⁺ ∧ X) → ω_nᴳ((G ×_N EW)⁺ ∧ X)`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

namespace TopComb

/-! ### Collapsed subspaces and induced spaces -/

/-- The quotient map `X → X/E` is closed for a closed invariant subspace `E`. -/
theorem Collapse.isClosedMap_mk {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    {E : SubMulAction G X} (hE : IsClosed (E : Set X)) : IsClosedMap (Collapse.mk E) := by
  intro C hC
  refine Collapse.isClosed_iff.2 ?_
  by_cases h : ∃ p ∈ C, p ∈ E
  · obtain ⟨p, hpC, hp⟩ := h
    convert hC.union hE using 1
    ext q
    constructor
    · rintro ⟨p', hp', h1⟩
      by_cases h2 : p' ∈ E
      · exact .inr (Collapse.mk_eq_pt_iff.1 (h1.symm.trans (Collapse.mk_of_mem h2)))
      · exact .inl ((Collapse.mk_eq_mk_iff h2).1 h1 ▸ hp')
    · rintro (hq | hq)
      · exact ⟨q, hq, rfl⟩
      · exact ⟨p, hpC, (Collapse.mk_of_mem hp).trans (Collapse.mk_of_mem hq).symm⟩
  · convert hC using 1
    ext q
    constructor
    · rintro ⟨p', hp', h1⟩
      exact (Collapse.mk_eq_mk_iff fun h2 ↦ h ⟨p', hp', h2⟩).1 h1 ▸ hp'
    · exact fun hq ↦ ⟨q, hq, rfl⟩

/-- The base point of `X/E` is closed for a closed invariant subspace `E`. -/
theorem Collapse.isClosed_pt {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    {E : SubMulAction G X} (hE : IsClosed (E : Set X)) :
    IsClosed ({Collapse.pt E} : Set (Collapse E)) := by
  refine Collapse.isClosed_iff.2 ?_
  convert hE using 1
  ext x
  exact Collapse.mk_eq_pt_iff

namespace PointedInduced

variable {G : Type*} [Group G] {K : Subgroup G} {Q : Type*} [MulAction K Q] {q₀ : Q}

/-- The point `[g, q]` lies in the orbit of the base points if and only if `q` is the base point. -/
theorem mem_basepointOrbit_iff (hq₀ : ∀ k : K, k • q₀ = q₀) {g : G} {q : Q} :
    TwistedProduct.mk g q ∈ basepointOrbit (H := K) q₀ ↔ q = q₀ := by
  constructor
  · rintro ⟨g', h⟩
    obtain ⟨k, -, h1⟩ := TwistedProduct.mk_eq_mk_iff.1 h
    exact h1.trans (hq₀ k)
  · rintro rfl
    exact mk_mem_basepointOrbit _ g

/-- The point `[g, q]` of `G₊ ∧_K Q` is the base point if and only if `q` is the base point. -/
theorem mk_eq_base_iff (hq₀ : ∀ k : K, k • q₀ = q₀) {g : G} {q : Q} :
    (mk g q : PointedInduced (H := K) q₀) = base ↔ q = q₀ :=
  Collapse.mk_eq_pt_iff.trans (mem_basepointOrbit_iff hq₀)

/-- Two points `[g, q]`, `[g', q']` of `G₊ ∧_K Q`, with `q` not the base point, are equal if and
only if `g' = g k` and `q = k q'` for an element `k` of `K`. -/
theorem mk_eq_mk_iff (hq₀ : ∀ k : K, k • q₀ = q₀) {g g' : G} {q q' : Q} (hq : q ≠ q₀) :
    (mk g q : PointedInduced (H := K) q₀) = mk g' q' ↔ ∃ k : K, g' = g * k ∧ q = k • q' :=
  (Collapse.mk_eq_mk_iff fun h ↦ hq ((mem_basepointOrbit_iff hq₀).1 h)).trans
    TwistedProduct.mk_eq_mk_iff

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Q] [ContinuousSMul K Q]

/-- The orbit of the base points is closed in `G ×_K Q` if the base point of `Q` is closed. -/
theorem isClosed_basepointOrbit (hq₀ : ∀ k : K, k • q₀ = q₀) (hq : IsClosed ({q₀} : Set Q)) :
    IsClosed (basepointOrbit (G := G) (H := K) q₀ : Set (TwistedProduct K Q)) := by
  refine (TwistedProduct.isOpenQuotientMap_mk' (H := K) (A := Q)).isQuotientMap.isClosed_preimage.1
    ?_
  convert hq.preimage (continuous_snd : Continuous fun p : G × Q ↦ p.2) using 1
  ext p
  exact mem_basepointOrbit_iff hq₀

/-- **The map `Q → G₊ ∧_K Q`, `q ↦ [e, q]`, is a closed embedding** for a closed subgroup `K` and
a closed base point. -/
theorem isClosedEmbedding_mk_one (hK : IsClosed (K : Set G)) (hq₀ : ∀ k : K, k • q₀ = q₀)
    (hq : IsClosed ({q₀} : Set Q)) :
    IsClosedEmbedding fun q : Q ↦ (mk 1 q : PointedInduced (G := G) (H := K) q₀) := by
  refine .of_continuous_injective_isClosedMap continuous_mk_one (fun q q' h ↦ ?_)
    ((Collapse.isClosedMap_mk (isClosed_basepointOrbit hq₀ hq)).comp
      (TwistedProduct.isClosedEmbedding_mk_one hK).isClosedMap)
  by_cases h1 : q = q₀
  · exact h1.trans ((mk_eq_base_iff hq₀).1 (h.symm.trans ((mk_eq_base_iff hq₀).2 h1))).symm
  · obtain ⟨k, hk, h2⟩ := (mk_eq_mk_iff hq₀ h1).1 h
    rw [one_mul] at hk
    rwa [show k = 1 from Subtype.ext hk.symm, one_smul] at h2

end PointedInduced

/-! ### The models of the fixed point spaces -/

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The projection `NH → NH/H` is an open quotient map. -/
theorem isOpenQuotientMap_weylProj : IsOpenQuotientMap (weylProj H) :=
  QuotientGroup.isOpenQuotientMap_mk

variable {H} {Q : Type*} [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousSMul (NormalizerQuotient H) Q] {q₀ : Q}

/-- The normalizer acts continuously on a space with a continuous action of `W = N/H`. -/
theorem continuousSMul_inflated_weylProj : ContinuousSMul 𝒩 (Inflated (weylProj H) Q) :=
  ⟨(((isOpenQuotientMap_weylProj H).continuous.comp continuous_fst).smul continuous_snd :
    Continuous fun p : 𝒩 × Q ↦ weylProj H p.1 • p.2)⟩

/-- **The `H`-fixed points of `G₊ ∧_N Q`** are the points `[e, q]`, if `W = N/H` acts freely on `Q`
outside the base point. Here `H` is a closed subgroup of the compact Lie group `G` with normalizer
`N`. -/
def inducedModelLie [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀)
    (hq : IsClosed ({q₀} : Set Q))
    (hfree : ∀ (w : NormalizerQuotient H) (q : Q), w • q = q → w = 1 ∨ q = q₀) :
    FixedModel (weylProj H) q₀ (PointedInduced.base :
      PointedInduced (H := 𝒩) (Inflated.of (weylProj H) q₀)) :=
  haveI := continuousSMul_inflated_weylProj (H := H) (Q := Q)
  haveI := hG.t2Space
  { toMap := (InducedSpace.unit (H := 𝒩) (Inflated.of (weylProj H) q₀)).1.toContinuousMap
    map_base := PointedInduced.mk_basepoint 1
    isClosedEmbedding := PointedInduced.isClosedEmbedding_mk_one (Q := Inflated (weylProj H) Q)
      (Subgroup.isClosed_normalizer hH) (Inflated.fix (φ := weylProj H) hq₀) hq
    map_smul := fun k q ↦ (InducedSpace.unit (H := 𝒩) (Inflated.of (weylProj H) q₀)).1.map_smul k q
    exists_eq := fun z hz ↦ by
      have hf := Inflated.fix (φ := weylProj H) hq₀
      induction z using Collapse.induction with
      | hpt => exact ⟨q₀, PointedInduced.mk_basepoint 1⟩
      | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g q =>
        by_cases hq' : q = Inflated.of (weylProj H) q₀
        · exact ⟨q₀, (PointedInduced.mk_basepoint 1).trans
            ((congrArg (PointedInduced.mk g) hq').trans (PointedInduced.mk_basepoint g)).symm⟩
        have h1 : H ≤ conjPreimage g⁻¹ H := fun h hh ↦ by
          have h2 : (PointedInduced.mk g q : PointedInduced (H := 𝒩)
              (Inflated.of (weylProj H) q₀)) = PointedInduced.mk (h * g) q :=
            ((PointedInduced.smul_mk h g q).symm.trans
              (hz ⟨h, Subgroup.le_normalizer hh⟩ (weylProj_eq_one_iff.2 hh))).symm
          obtain ⟨k, hk, h3⟩ := (PointedInduced.mk_eq_mk_iff hf hq').1 h2
          have h4 : (k : G) ∈ H :=
            weylProj_eq_one_iff.1 ((hfree (weylProj H k) q h3.symm).resolve_right hq')
          have h5 : g⁻¹ * h * g = k := by rw [mul_assoc, hk, inv_mul_cancel_left]
          change g⁻¹ * h * g⁻¹⁻¹ ∈ H
          simpa only [inv_inv, h5] using h4
        have h7 : g ∈ 𝒩 := mem_normalizer_of_le_conjPreimage hG hH h1
        exact ⟨((⟨g, h7⟩ : 𝒩) • q : Inflated (weylProj H) Q), (PointedInduced.mk_mul_smul 1
          ⟨g, h7⟩ q).symm.trans (congrArg (PointedInduced.mk · q) (one_mul g))⟩
    isClosed_base := Collapse.isClosed_pt
      (PointedInduced.isClosed_basepointOrbit (Inflated.fix (φ := weylProj H) hq₀) hq) }

/-- **The `H`-fixed points of `S^L ∧ Q`** are the points `0 ∧ q`, if `0` is the only `H`-fixed
vector of the `N`-module `L`. -/
def originModel (hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀) (hq : IsClosed ({q₀} : Set Q))
    {L : Type*} [NormedAddCommGroup L] [DistribMulAction 𝒩 L]
    (hL : ∀ l : L, (∀ n : 𝒩, (n : G) ∈ H → n • l = l) → l = 0) :
    FixedModel (weylProj H) q₀ (Smash.base :
      RepSuspension 𝒩 L (Inflated.fix (φ := weylProj H) hq₀)) where
  toMap := (originMap L (Inflated.fix (φ := weylProj H) hq₀)).1.toContinuousMap
  map_base := (originMap L (Inflated.fix (φ := weylProj H) hq₀)).2
  isClosedEmbedding := by
    have hq' : IsClosed ({Inflated.of (weylProj H) q₀} : Set (Inflated (weylProj H) Q)) := hq
    refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _) (fun q q' h ↦ ?_) ?_
    · have h' : (Smash.mk ((0 : L) : OnePoint L) (Inflated.of (weylProj H) q) :
          RepSuspension 𝒩 L (Inflated.fix (φ := weylProj H) hq₀)) =
            Smash.mk ((0 : L) : OnePoint L) (Inflated.of (weylProj H) q') := h
      by_cases h1 : q = q₀
      · refine h1.trans ?_
        have h2 : (Smash.mk ((0 : L) : OnePoint L) (Inflated.of (weylProj H) q') :
          RepSuspension 𝒩 L (Inflated.fix (φ := weylProj H) hq₀)) = Smash.base := by
          rw [← h', h1]
          exact Smash.mk_right _
        exact ((mem_wedgeSubMulAction.1 (Collapse.mk_eq_pt_iff.1 h2)).resolve_left
          (OnePoint.coe_ne_infty _)).symm
      · exact congrArg Prod.snd ((Collapse.mk_eq_mk_iff fun h2 ↦
          ((mem_wedgeSubMulAction.1 h2).elim (OnePoint.coe_ne_infty _) h1)).1 h')
    · intro C hC
      have hC' : IsClosed (show Set (Inflated (weylProj H) Q) from C) := hC
      have h := Smash.isClosedMap_mk (hs₀ := onePoint_smul_infty (G := 𝒩) (X := L))
        (hy₀ := Inflated.fix (φ := weylProj H) hq₀) OnePoint.isClosed_infty hq' _
        ((isClosed_singleton (x := ((0 : L) : OnePoint L))).prod hC')
      rwa [singleton_prod, image_image] at h
  map_smul k q := (originMap L (Inflated.fix (φ := weylProj H) hq₀)).1.map_smul k q
  exists_eq z hz := by
    rcases Collapse.mk_or_pt z with ⟨⟨s, q⟩, rfl⟩ | rfl
    · by_cases h : (s, q) ∈ wedgeSubMulAction (G := 𝒩) onePoint_smul_infty
          (Inflated.fix (φ := weylProj H) hq₀)
      · exact ⟨q₀, (originMap L (Inflated.fix (φ := weylProj H) hq₀)).2.trans
          (Collapse.mk_of_mem h).symm⟩
      · have h1 : ∀ k : 𝒩, (k : G) ∈ H → k • s = s := fun k hk ↦
          (congrArg Prod.fst ((Collapse.mk_eq_mk_iff h).1
            (hz k (weylProj_eq_one_iff.2 hk)).symm)).symm
        cases s with
        | infty => exact absurd (.inl rfl) h
        | coe l =>
          obtain rfl := hL l fun n hn ↦ OnePoint.coe_injective (h1 n hn)
          exact ⟨q, rfl⟩
    · exact ⟨q₀, (originMap L (Inflated.fix (φ := weylProj H) hq₀)).2⟩
  isClosed_base := by
    have hq' : IsClosed ({Inflated.of (weylProj H) q₀} : Set (Inflated (weylProj H) Q)) := hq
    have h := Smash.isClosedMap_mk (hs₀ := onePoint_smul_infty (G := 𝒩) (X := L))
      (hy₀ := Inflated.fix (φ := weylProj H) hq₀) OnePoint.isClosed_infty hq'
      {(∞, Inflated.of (weylProj H) q₀)} (by
        rw [← singleton_prod_singleton]
        exact OnePoint.isClosed_infty.prod hq')
    rwa [image_singleton, Smash.mk_left] at h

end Model

end TopComb
