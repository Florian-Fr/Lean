module

public import TopComb.TransformationGroups.EquivariantFibration.Numerable
public import TopComb.TransformationGroups.EquivariantFibration.Transport
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.TubeTheoremSectionsLift

/-!
# Equivariant fibrations over spaces with one orbit type

Let `G` be a compact Lie group.

* `TopComb.isEquivariantFibration_of_homogeneousFiber`,
  `TopComb.isEquivariantFibration_iff_homogeneousFiber`:
  let `K` be a closed subgroup and `κ : B → G/K` a `G`-map with fibre `B₀ = κ⁻¹(eK)`. A `G`-map
  `p : E → B` is a `G`-fibration exactly when its restriction `p⁻¹(B₀) → B₀` is a `K`-fibration.
* `TopComb.isEquivariantFibration_iff_fixedSubMulAction`: if all orbits of `B` have type `G/H`, then
  `p` is a `G`-fibration exactly when `p⁻¹(B^H) → B^H` is an `N(H)`-fibration (T. tom Dieck,
  *Transformation Groups*, Exercise I.(7.5).8).
* `TopComb.isEquivariantFibration_orbitMap`: if all orbits of `E` have type `G/H` and `E/G` is
  paracompact, the orbit map `E → E/G` is a `G`-fibration (Exercise I.(7.5).6).

For the first statement, a `G`-homotopy `φ` in `B` is changed by the equivariant transport along
`κ φ` into one with `κ φ(t, x)` independent of `t`; it is lifted over `B₀` as a `K`-homotopy, and
the lift is extended equivariantly.
-/

@[expose] public section

open Set Topology unitInterval Function MulAction

universe w u v

namespace TopComb

/-! ### Fibres over the base point of `G/K` -/

section HomogeneousFiber

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}

/-- The fibre `κ⁻¹(eK)` of a `G`-map `κ : X → G/K`, a `K`-invariant subset of `X`. -/
abbrev homogeneousFiber {X : Type*} [TopologicalSpace X] [MulAction G X]
    (κ : EquivariantMap G X (G ⧸ K)) : SubMulAction K X :=
  TwistedProduct.fiberSubMulAction κ κ.map_smul

/-- Membership in the fibre `κ⁻¹(eK)`. -/
theorem mem_homogeneousFiber {X : Type*} [TopologicalSpace X] [MulAction G X]
    {κ : EquivariantMap G X (G ⧸ K)} {x : X} : x ∈ homogeneousFiber κ ↔ κ x = ((1 : G) : G ⧸ K) :=
  Iff.rfl

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Extension from the fibre over `eK`.** Let `G` be compact, `K` a closed subgroup and
`κ : X → G/K` a `G`-map with fibre `X₀ = κ⁻¹(eK)`. A `K`-equivariant family of maps `X₀ → E`,
parametrized by a space `T`, into a `G`-space `E` extends to a `G`-equivariant family of maps
`X → E`. -/
theorem exists_extension_of_homogeneousFiber (hK : IsClosed (K : Set G)) {X : Type*}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (κ : EquivariantMap G X (G ⧸ K))
    {E : Type*} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    {T : Type*} [TopologicalSpace T] (Ψ : C(T × homogeneousFiber κ, E))
    (hΨ : ∀ (k : K) t x, Ψ (t, k • x) = k • Ψ (t, x)) :
    ∃ Φ : C(T × X, E), (∀ (g : G) t x, Φ (t, g • x) = g • Φ (t, x)) ∧
      ∀ t (x : homogeneousFiber κ), Φ (t, x) = Ψ (t, x) := by
  have : IsClosed (K : Set G) := hK
  have hc : IsClosed (homogeneousFiber κ : Set X) := isClosed_singleton.preimage κ.continuous
  -- the action `G × X₀ → X` is a proper surjection
  let a : G × homogeneousFiber κ → X := fun z => z.1 • (z.2 : X)
  have ha : IsProperMap a := by
    let e : G × X ≃ₜ G × X :=
      { toFun := fun z => (z.1, z.1 • z.2)
        invFun := fun z => (z.1, z.1⁻¹ • z.2)
        left_inv := fun z => Prod.ext rfl (inv_smul_smul z.1 z.2)
        right_inv := fun z => Prod.ext rfl (smul_inv_smul z.1 z.2)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h1 : IsClosedEmbedding (Prod.map id Subtype.val : G × homogeneousFiber κ → G × X) :=
      IsClosedEmbedding.id.prodMap hc.isClosedEmbedding_subtypeVal
    exact isProperMap_snd_of_compactSpace.comp (e.isClosedEmbedding.comp h1).isProperMap
  have has : Surjective a := fun x => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (κ x)
    refine ⟨(g, ⟨g⁻¹ • x, ?_⟩), smul_inv_smul g x⟩
    rw [mem_homogeneousFiber, κ.map_smul, ← hg]
    change ((g⁻¹ * g : G) : G ⧸ K) = _
    rw [inv_mul_cancel]
  let q : T × (G × homogeneousFiber κ) → T × X := Prod.map id a
  have hq : IsQuotientMap q :=
    ((Homeomorph.refl T).isProperMap.prodMap ha).isClosedMap.isQuotientMap
      (continuous_id.prodMap ha.continuous) (surjective_id.prodMap has)
  let F : C(T × (G × homogeneousFiber κ), E) := ⟨fun z => z.2.1 • Ψ (z.1, z.2.2), by fun_prop⟩
  have hF : FactorsThrough F q := by
    rintro ⟨t, g, x⟩ ⟨t', g', x'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    have h2 : g • (x : X) = g' • (x' : X) := congrArg Prod.snd h
    have h3 : (x : X) = (g⁻¹ * g') • (x' : X) := by rw [mul_smul, ← h2, inv_smul_smul]
    have hk : g⁻¹ * g' ∈ K := by
      have h4 : κ x = (g⁻¹ * g') • κ x' := by rw [h3, κ.map_smul]
      rw [mem_homogeneousFiber.1 x.2, mem_homogeneousFiber.1 x'.2] at h4
      have h5 : ((1 : G) : G ⧸ K) = ((g⁻¹ * g' * 1 : G) : G ⧸ K) := h4
      simpa using QuotientGroup.eq.1 h5
    have h6 : x = (⟨g⁻¹ * g', hk⟩ : K) • x' := Subtype.ext h3
    change g • Ψ (t, x) = g' • Ψ (t, x')
    rw [h6, hΨ]
    change g • (g⁻¹ * g') • Ψ (t, x') = _
    rw [smul_smul, mul_inv_cancel_left]
  let Φ : C(T × X, E) := IsQuotientMap.lift (f := ⟨q, hq.continuous⟩) hq F hF
  have hΦ (z : T × (G × homogeneousFiber κ)) : Φ (q z) = F z :=
    ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := ⟨q, hq.continuous⟩) hq F hF) z
  refine ⟨Φ, fun g t x => ?_, fun t x => ?_⟩
  · obtain ⟨⟨g', x'⟩, rfl⟩ := has x
    have h1 := hΦ (t, g * g', x')
    have h2 := hΦ (t, g', x')
    change Φ (t, (g * g') • (x' : X)) = (g * g') • Ψ (t, x') at h1
    change Φ (t, g' • (x' : X)) = g' • Ψ (t, x') at h2
    change Φ (t, g • g' • (x' : X)) = g • Φ (t, g' • (x' : X))
    rw [smul_smul, h1, h2, mul_smul]
  · have h1 := hΦ (t, 1, x)
    change Φ (t, (1 : G) • (x : X)) = (1 : G) • Ψ (t, x) at h1
    rwa [one_smul, one_smul] at h1

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  [MulAction G B] [ContinuousSMul G E] [ContinuousSMul G B]

/-- Let `G` be a compact Lie group, `K` a closed subgroup and `κ : B → G/K` a `G`-map with fibre
`B₀ = κ⁻¹(eK)`. If the restriction `p⁻¹(B₀) → B₀` of a `G`-map `p : E → B` is a `K`-fibration, for
test spaces in a universe `w`, then `p` is a `G`-fibration for test spaces in that universe. -/
theorem isEquivariantFibration_of_homogeneousFiber (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) (κ : EquivariantMap G B (G ⧸ K)) {p : EquivariantMap G E B}
    (hp : IsEquivariantFibration.{w}
      ((p.restrictSubgroup K).restrictPreimage (homogeneousFiber κ))) :
    IsEquivariantFibration.{w} p := by
  intro X _ _ _ f φ hφ h0
  obtain ⟨γ, hγe, hγ0, hγ⟩ := exists_transport_homogeneous hG K hK (κ.toContinuousMap.comp φ)
    fun g t x => (congrArg κ (hφ g t x)).trans (κ.map_smul g _)
  -- the homotopy corrected by the transport
  let ψ : C(I × X, B) := ⟨fun z => (γ z)⁻¹ • φ z, by fun_prop⟩
  have hψe (g : G) (t : I) (x : X) : ψ (t, g • x) = g • ψ (t, x) := by
    change (γ (t, g • x))⁻¹ • φ (t, g • x) = g • (γ (t, x))⁻¹ • φ (t, x)
    rw [hγe, hφ, smul_smul, smul_smul]
    congr 1
    group
  have hψ0 (x : X) : ψ (0, x) = p (f x) := by
    change (γ (0, x))⁻¹ • φ (0, x) = _
    rw [hγ0, inv_one, one_smul, h0]
  let κ' : EquivariantMap G X (G ⧸ K) := κ.comp (p.comp f)
  have hκ' (x : X) : κ' x = κ (φ (0, x)) := congrArg κ (h0 x).symm
  have hψκ (t : I) (x : X) : κ (ψ (t, x)) = κ' x := by
    change κ ((γ (t, x))⁻¹ • φ (t, x)) = _
    rw [κ.map_smul, hκ', inv_smul_eq_iff]
    exact (hγ t x).symm
  -- lift over the fibre
  have : ContinuousSMul K (homogeneousFiber κ') := inferInstance
  obtain ⟨Ψ, hΨe, hΨp, hΨ0⟩ := hp (homogeneousFiber κ')
    ⟨⟨fun x => ⟨f x, x.2⟩, by fun_prop⟩, fun k x => Subtype.ext (f.map_smul (k : G) x)⟩
    ⟨fun z => ⟨ψ (z.1, z.2), (hψκ z.1 z.2).trans z.2.2⟩, by fun_prop⟩
    (fun k t x => Subtype.ext (hψe k t x)) (fun x => Subtype.ext (hψ0 x))
  obtain ⟨Φ, hΦe, hΦ⟩ := exists_extension_of_homogeneousFiber hK κ'
    (⟨fun z => (Ψ z : E), by fun_prop⟩ : C(I × homogeneousFiber κ', E))
    (fun k t x => congrArg Subtype.val (hΨe k t x))
  have hex (x : X) : ∃ (g : G) (x₀ : homogeneousFiber κ'), g • (x₀ : X) = x := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (κ' x)
    refine ⟨g, ⟨g⁻¹ • x, ?_⟩, smul_inv_smul g x⟩
    rw [mem_homogeneousFiber, κ'.map_smul, ← hg]
    change ((g⁻¹ * g : G) : G ⧸ K) = _
    rw [inv_mul_cancel]
  refine ⟨⟨fun z => γ z • Φ z, by fun_prop⟩, fun g t x => ?_, fun ⟨t, x⟩ => ?_, fun x => ?_⟩
  · change γ (t, g • x) • Φ (t, g • x) = g • γ (t, x) • Φ (t, x)
    rw [hγe, hΦe, smul_smul, smul_smul, inv_mul_cancel_right]
  · change p (γ (t, x) • Φ (t, x)) = φ (t, x)
    have h1 : p (Φ (t, x)) = ψ (t, x) := by
      obtain ⟨g, x₀, rfl⟩ := hex x
      rw [hΦe, hΦ, p.map_smul, hψe]
      exact congrArg (g • ·) (congrArg Subtype.val (hΨp (t, x₀)))
    rw [p.map_smul, h1]
    exact smul_inv_smul _ _
  · change γ (0, x) • Φ (0, x) = f x
    rw [hγ0, one_smul]
    obtain ⟨g, x₀, rfl⟩ := hex x
    rw [hΦe, hΦ, f.map_smul]
    exact congrArg (g • ·) (congrArg Subtype.val (hΨ0 x₀))

/-- **Fibrations over a space over `G/K`.** Let `G` be a compact Lie group, `K` a closed subgroup
and `κ : B → G/K` a `G`-map with fibre `B₀ = κ⁻¹(eK)`. A `G`-map `p : E → B` is a `G`-fibration
exactly when its restriction `p⁻¹(B₀) → B₀` is a `K`-fibration. -/
theorem isEquivariantFibration_iff_homogeneousFiber
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) (κ : EquivariantMap G B (G ⧸ K)) (p : EquivariantMap G E B) :
    IsEquivariantFibration.{max u v} p ↔
      IsEquivariantFibration.{max u v}
        ((p.restrictSubgroup K).restrictPreimage (homogeneousFiber κ)) :=
  ⟨fun hp => (hp.restrictSubgroup K).restrictPreimage _,
    isEquivariantFibration_of_homogeneousFiber hG hK κ⟩

end HomogeneousFiber

/-! ### One orbit type in the base -/

section BaseType

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} {B : Type v} [TopologicalSpace B] [T2Space B] [MulAction G B]
  [ContinuousSMul G B]

omit [CompactSpace G] in
/-- The projection `G ×_K A → G/K`, `[g, a] ↦ g K`, of a twisted product. -/
def twistedCosetMap (K : Subgroup G) (A : Type*) [TopologicalSpace A] [MulAction K A] :
    EquivariantMap G (TwistedProduct K A) (G ⧸ K) :=
  ⟨⟨TwistedProduct.lift (fun (g : G) (_ : A) => (QuotientGroup.mk g : G ⧸ K))
      (fun g k _ => QuotientGroup.mk_mul_of_mem g k.2),
    TwistedProduct.continuous_lift (QuotientGroup.continuous_mk.comp continuous_fst)⟩,
    fun g z => by
      have h (g : G) (x : A) : TwistedProduct.lift (H := K)
          (fun (g : G) (_ : A) => (QuotientGroup.mk g : G ⧸ K))
          (fun g k _ => QuotientGroup.mk_mul_of_mem g k.2) (TwistedProduct.mk g x) =
            QuotientGroup.mk g := TwistedProduct.lift_mk _ _ g x
      induction z using TwistedProduct.ind with | hp g' x =>
      rw [TwistedProduct.smul_mk]
      exact (h _ x).trans (congrArg (g • ·) (h g' x)).symm⟩

omit [CompactSpace G] in
/-- The value of `G ×_K A → G/K`. -/
theorem twistedCosetMap_mk (K : Subgroup G) {A : Type*} [TopologicalSpace A] [MulAction K A]
    (g : G) (x : A) : twistedCosetMap K A (TwistedProduct.mk g x) = (g : G ⧸ K) :=
  TwistedProduct.lift_mk (H := K) (fun (g : G) (_ : A) => (QuotientGroup.mk g : G ⧸ K))
    (fun g k _ => QuotientGroup.mk_mul_of_mem g k.2) g x

/-- If all orbits of a Hausdorff `G`-space `B` have type `G/H`, with `G` compact, then
`g b ↦ g N(H)`, for `b ∈ B^H`, is a `G`-map `B → G/N(H)`. -/
noncomputable def orbitTypeCosetMap (hB : ∀ b : B, IsOrbitOfType (orbit G b) H) :
    EquivariantMap G B (G ⧸ Subgroup.normalizer (H : Set G)) :=
  (twistedCosetMap _ (fixedSubMulAction H B)).comp
    ⟨⟨(fixedTwistedHomeomorph hB).symm, (fixedTwistedHomeomorph hB).symm.continuous⟩,
      fixedTwistedHomeomorph_symm_smul hB⟩

/-- The value `g N(H)` of `B → G/N(H)` at `g b`, for `b ∈ B^H`. -/
theorem orbitTypeCosetMap_smul (hB : ∀ b : B, IsOrbitOfType (orbit G b) H) (g : G)
    (b : fixedSubMulAction H B) :
    orbitTypeCosetMap hB (g • (b : B)) = (g : G ⧸ Subgroup.normalizer (H : Set G)) := by
  change twistedCosetMap _ (fixedSubMulAction H B)
    ((fixedTwistedHomeomorph hB).symm (g • (b : B))) = _
  rw [← fixedTwistedHomeomorph_mk hB, Homeomorph.symm_apply_apply, twistedCosetMap_mk]

/-- The fibre of `B → G/N(H)` over `e N(H)` is the fixed point set `B^H`. -/
theorem homogeneousFiber_orbitTypeCosetMap (hB : ∀ b : B, IsOrbitOfType (orbit G b) H) :
    homogeneousFiber (orbitTypeCosetMap hB) = fixedSubMulAction H B := by
  ext b
  constructor
  · intro hb
    obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hB b
    have h1 := orbitTypeCosetMap_smul hB g⁻¹ ⟨g • b, hg⟩
    simp only [inv_smul_smul] at h1
    rw [mem_homogeneousFiber.1 hb, QuotientGroup.eq, inv_one, one_mul] at h1
    have h2 := (fixedSubMulAction H B).smul_mem ⟨g⁻¹, h1⟩ hg
    change g⁻¹ • g • b ∈ _ at h2
    rwa [inv_smul_smul] at h2
  · intro hb
    have h1 := orbitTypeCosetMap_smul hB 1 ⟨b, hb⟩
    rw [mem_homogeneousFiber]
    simpa only [one_smul] using h1

variable {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- If all orbits of `B` have type `G/H` and `p⁻¹(B^H) → B^H` is an `N(H)`-fibration, for test
spaces in a universe `w`, then `p : E → B` is a `G`-fibration for test spaces in that universe. -/
theorem isEquivariantFibration_of_fixedSubMulAction
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hB : ∀ b : B, IsOrbitOfType (orbit G b) H) {p : EquivariantMap G E B}
    (hp : IsEquivariantFibration.{w} ((p.restrictSubgroup
      (Subgroup.normalizer (H : Set G))).restrictPreimage (fixedSubMulAction H B))) :
    IsEquivariantFibration.{w} p := by
  rw [← homogeneousFiber_orbitTypeCosetMap hB] at hp
  exact isEquivariantFibration_of_homogeneousFiber hG (isClosed_normalizer hH) _ hp

/-- **Fibrations over a space with one orbit type** (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).8). Let `G` be a compact Lie group, `H` a closed subgroup and `B` a Hausdorff `G`-space
all of whose orbits have type `G/H`. A `G`-map `p : E → B` is a `G`-fibration exactly when its
restriction `p⁻¹(B^H) → B^H` is an `N(H)`-fibration. -/
theorem isEquivariantFibration_iff_fixedSubMulAction
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hB : ∀ b : B, IsOrbitOfType (orbit G b) H) (p : EquivariantMap G E B) :
    IsEquivariantFibration.{max u v} p ↔
      IsEquivariantFibration.{max u v} ((p.restrictSubgroup
        (Subgroup.normalizer (H : Set G))).restrictPreimage (fixedSubMulAction H B)) :=
  ⟨fun hp => (hp.restrictSubgroup _).restrictPreimage _,
    isEquivariantFibration_of_fixedSubMulAction hG hH hB⟩

end BaseType

/-! ### The orbit map of a space with one orbit type -/

section OrbitMap

attribute [local instance] trivialMulAction

variable (G : Type*) [Group G] (E : Type u) [TopologicalSpace E] [MulAction G E]

/-- The orbit map `E → E/G` as a `G`-map, where `G` acts trivially on `E/G`. -/
def equivariantOrbitMap :
    letI : MulAction G (orbitRel.Quotient G E) := trivialMulAction G _
    EquivariantMap G E (orbitRel.Quotient G E) :=
  letI : MulAction G (orbitRel.Quotient G E) := trivialMulAction G _
  ⟨⟨Quotient.mk _, continuous_quotient_mk'⟩, fun g x => quotient_mk_orbitRel_smul g x⟩

variable {G E} [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G E]

/-- **The orbit map of a space with one orbit type** (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).6). Let `G` be a compact Lie group and `E` a completely regular Hausdorff `G`-space all of
whose orbits have type `G/H`, with `E/G` paracompact. Then `E → E/G` is a `G`-fibration, for the
trivial action on `E/G` and test spaces in every universe. -/
theorem isEquivariantFibration_orbitMap (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace E] [T2Space E] [ParacompactSpace (orbitRel.Quotient G E)]
    {H : Subgroup G} (hE : ∀ x : E, IsOrbitOfType (orbit G x) H) :
    letI : MulAction G (orbitRel.Quotient G E) := trivialMulAction G _
    IsEquivariantFibration.{w} (equivariantOrbitMap G E) := by
  let _ : MulAction G (orbitRel.Quotient G E) := trivialMulAction G _
  have := hG.isTopologicalGroup
  have : ContinuousSMul G (orbitRel.Quotient G E) := ⟨continuous_snd⟩
  have : T2Space (orbitRel.Quotient G E) := t2Space_orbitRel_quotient
  choose A φ hAo hqA hφ hφe using exists_localTrivialization_of_isSlice hE
    (exists_isSlice_of_isFiniteDimRealLieGroup hG)
  let V : orbitRel.Quotient G E → SubMulAction G (orbitRel.Quotient G E) :=
    fun q => ⟨A q, fun _ _ h => h⟩
  refine isEquivariantFibration_of_paracompactSpace V hAo (fun q => ⟨q, hqA q⟩) fun q => ?_
  -- over `A` the orbit map is the projection `A × G/H → A`
  let ψ : (G ⧸ H) × V q ≃ₜ equivariantPreimage (equivariantOrbitMap G E) (V q) := φ q
  have hψ (g : G) (z : (G ⧸ H) × V q) : ψ (g • z.1, z.2) = g • ψ z := Subtype.ext (hφe q g z)
  let a : EquivariantHomeomorph G (equivariantPreimage (equivariantOrbitMap G E) (V q))
      (V q × (G ⧸ H)) :=
    { toHomeomorph := ψ.symm.trans (Homeomorph.prodComm _ _)
      map_smul' := fun g x => by
        obtain ⟨z, rfl⟩ := ψ.surjective x
        change (ψ.symm (g • ψ z)).swap = g • (ψ.symm (ψ z)).swap
        rw [← hψ, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
        rfl }
  refine (isEquivariantFibration_fst G (V q) (G ⧸ H)).congr a
    { toHomeomorph := Homeomorph.refl _, map_smul' := fun _ _ => rfl } fun x => ?_
  obtain ⟨z, rfl⟩ := ψ.surjective x
  refine Subtype.ext ?_
  change ((ψ.symm (ψ z)).2 : orbitRel.Quotient G E) = Quotient.mk _ (φ q z : E)
  rw [Homeomorph.symm_apply_apply, hφ]

end OrbitMap

end TopComb
