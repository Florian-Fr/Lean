module

public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.MaximalRankOrbits

/-!
# Fixed points of a maximal torus for one orbit type

Exercise II.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 112. Let a compact Lie group `G` act on a completely regular Hausdorff space `X` all of
whose orbits have type `G/H`, let `T` be a maximal torus of `H` (`TopComb.IsMaximalTorusOf H T`)
and `N = N(T)` its normalizer in `G`. The fixed set `X^T` is invariant under `N`.

* `subgroupQuotientIncl`: the injection `H/(N ∩ H) → G/N`, `h (N ∩ H) ↦ h N`, a closed embedding
  for closed `H` and `N` (`isClosedEmbedding_subgroupQuotientIncl`);
* `exists_mem_normalizer_smul_eq`: two points of `X^T` in the same `G`-orbit are in the same
  `N`-orbit, by the conjugacy of maximal tori of `H`;
* `exists_local_stabilizer_conj`: near each point `x` there is a continuous `σ` with
  `G_y = σ(y) H σ(y)⁻¹`, from the local products of Theorem II.5.8 and local cross sections of
  `G → G/H`;
* `torusChartHomeomorph`, `exists_bundleChart_twistedSMul_fixedTorus`: the map
  `G ×_N X^T → X`, `[g, x] ↦ g x`, is a bundle with fiber `H/(N ∩ H)`;
* `fixedTorusOrbitHomeomorph`: the inclusion `X^T ⊆ X` induces a homeomorphism
  `X^T / N ≅ X / G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti.Lie

open scoped Manifold ContDiff

namespace TopComb

/-! ### The injection `H/(N ∩ H) → G/N` -/

section Incl

variable {G : Type*} [Group G]

/-- The injection `H/(K ∩ H) → G/K`, `h (K ∩ H) ↦ h K`. -/
def subgroupQuotientIncl (H K : Subgroup G) : H ⧸ K.subgroupOf H → G ⧸ K :=
  Quotient.map' (fun h : H => (h : G)) fun _ _ hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab

@[simp]
theorem subgroupQuotientIncl_mk (H K : Subgroup G) (h : H) :
    subgroupQuotientIncl H K (h : H ⧸ K.subgroupOf H) = ((h : G) : G ⧸ K) :=
  rfl

theorem subgroupQuotientIncl_injective (H K : Subgroup G) :
    Injective (subgroupQuotientIncl H K) := by
  intro q q' hq
  induction q using QuotientGroup.induction_on with | H h =>
  induction q' using QuotientGroup.induction_on with | H h' =>
  rw [subgroupQuotientIncl_mk, subgroupQuotientIncl_mk, QuotientGroup.eq] at hq
  exact QuotientGroup.eq.2 hq

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem continuous_subgroupQuotientIncl (H K : Subgroup G) :
    Continuous (subgroupQuotientIncl H K) :=
  Continuous.quotient_map' continuous_subtype_val _

/-- For a compact subgroup `H` and a closed subgroup `K`, the injection `H/(K ∩ H) → G/K` is a
closed embedding. -/
theorem isClosedEmbedding_subgroupQuotientIncl {H K : Subgroup G} [CompactSpace H]
    (hK : IsClosed (K : Set G)) : IsClosedEmbedding (subgroupQuotientIncl H K) := by
  have : IsClosed (K : Set G) := hK
  exact (continuous_subgroupQuotientIncl H K).isClosedEmbedding
    (subgroupQuotientIncl_injective H K)

end Incl

/-! ### Conjugacy of maximal tori and the fixed set `X^T` -/

section Fixed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [MulAction G X] {H T : Subgroup G}

omit [IsTopologicalGroup G] in
/-- Let `T` be a maximal torus of the closed subgroup `H` of the compact Lie group `G`, and let
`x` be fixed by `T` with `G_x = c H c⁻¹`. Then `c k` normalizes `T` for some `k ∈ H`. -/
theorem exists_mem_mul_mem_normalizer_of_fixed
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hT : IsMaximalTorusOf H T) {c : G} {x : X}
    (hc : ∀ g : G, g ∈ stabilizer G x ↔ c⁻¹ * g * c ∈ H) (hx : ∀ t ∈ T, t • x = x) :
    ∃ k ∈ H, c * k ∈ Subgroup.normalizer (T : Set G) := by
  refine hT.exists_mem_mul_mem_normalizer hG hH ?_
  rintro _ ⟨t, ht, rfl⟩
  have := (hc t).1 (hx t ht)
  simpa [MulAut.conj_apply] using this

variable [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-- **Points of `X^T` in one `G`-orbit lie in one `N(T)`-orbit.** If all orbits have type `G/H`
and `T` is a maximal torus of `H`, two points of `X^T` with `g b = a` satisfy `n b = a` for some
`n ∈ N(T)`. -/
theorem exists_mem_normalizer_smul_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hT : IsMaximalTorusOf H T) {a b : X}
    (ha : ∀ t ∈ T, t • a = a) (hb : ∀ t ∈ T, t • b = b) {g : G} (hgb : g • b = a) :
    ∃ n ∈ Subgroup.normalizer (T : Set G), n • b = a := by
  have hH := isClosed_of_isOrbitOfType hX b
  obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hX b
  have hca : ∀ g' : G, g' ∈ stabilizer G a ↔ (g * c)⁻¹ * g' * (g * c) ∈ H := fun g' => by
    have e1 : (g * c)⁻¹ * g' * (g * c) = c⁻¹ * (g⁻¹ * g' * g) * c := by group
    rw [e1, ← hc, mem_stabilizer_iff, mem_stabilizer_iff, ← hgb, mul_smul, mul_smul,
      inv_smul_eq_iff]
  obtain ⟨k, hk, hck⟩ := exists_mem_mul_mem_normalizer_of_fixed hG hH hT hc hb
  obtain ⟨k', hk', hck'⟩ := exists_mem_mul_mem_normalizer_of_fixed hG hH hT hca ha
  refine ⟨(g * c * k') * (c * k)⁻¹, Subgroup.mul_mem _ hck' (Subgroup.inv_mem _ hck), ?_⟩
  have hs : c * k' * k⁻¹ * c⁻¹ ∈ stabilizer G b := (hc _).2 (by
    have : c⁻¹ * (c * k' * k⁻¹ * c⁻¹) * c = k' * k⁻¹ := by group
    rw [this]
    exact H.mul_mem hk' (H.inv_mem hk))
  rw [mem_stabilizer_iff] at hs
  calc ((g * c * k') * (c * k)⁻¹) • b = g • (c * k' * k⁻¹ * c⁻¹) • b := by
        rw [smul_smul]; congr 1; group
    _ = a := by rw [hs, hgb]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X] in
/-- If all orbits have type `G/H` and `T ≤ H`, every orbit meets `X^T`. -/
theorem exists_smul_mem_fixedTorus (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hTH : T ≤ H)
    (x : X) : ∃ g : G, g • x ∈ fixedSubMulAction T X := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hX x
  exact ⟨g, fun t ht => hg t (hTH ht)⟩

end Fixed

/-! ### Local conjugations of the isotropy groups -/

section Local

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G}

/-- **Local conjugations of the isotropy groups.** If a compact Lie group `G` acts on a completely
regular Hausdorff space `X` with all orbits of type `G/H`, every point `x` has an open
neighborhood `V` with a continuous map `σ : V → G` such that `G_y = σ(y) H σ(y)⁻¹` for `y ∈ V`. -/
theorem exists_local_stabilizer_conj (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace X] [T2Space X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ σ : V → G, Continuous σ ∧
      ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H := by
  have hH := isClosed_of_isOrbitOfType hX x
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨A, φ, hA, hxA, -, hφg⟩ :=
    exists_localTrivialization_of_lieGroup (𝓡 d) hX (Quotient.mk (orbitRel G X) x)
  let W : Set X := Quotient.mk (orbitRel G X) ⁻¹' A
  have hW : IsOpen W := hA.preimage continuous_quotient_mk'
  let p : W → G ⧸ H := fun w => (φ.symm w).1
  have hp : Continuous p := continuous_fst.comp φ.symm.continuous
  obtain ⟨U, hU, hpU, s, hs, hsq⟩ := exists_localSection_of_lieGroup (𝓡 d) H hH (p ⟨x, hxA⟩)
  let V : Set X := {y | ∃ h : y ∈ W, p ⟨y, h⟩ ∈ U}
  have hVeq : V = Subtype.val '' (p ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨h, hu⟩
      exact ⟨⟨y, h⟩, hu, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
  have hpV : Continuous fun v : V => p ⟨v, v.2.fst⟩ :=
    hp.comp (continuous_subtype_val.subtype_mk _)
  refine ⟨V, hVeq ▸ hW.isOpenMap_subtype_val _ (hU.preimage hp), ⟨hxA, hpU⟩,
    fun v => s ⟨p ⟨v, v.2.fst⟩, v.2.snd⟩, hs.comp (hpV.subtype_mk _), fun v g => ?_⟩
  have key : ∀ (y : W) (hy : p y ∈ U),
      (g • (y : X) = y ↔ (s ⟨p y, hy⟩)⁻¹ * g * s ⟨p y, hy⟩ ∈ H) := by
    intro y hy
    have hw : (φ (φ.symm y) : X) = y := by rw [Homeomorph.apply_symm_apply]
    rw [← hw, ← hφg, Subtype.coe_inj, φ.injective.eq_iff, Prod.ext_iff]
    simp only [and_true]
    change g • p y = p y ↔ _
    have hq : ((s ⟨p y, hy⟩ : G) : G ⧸ H) = p y := hsq _
    conv_lhs => rw [← hq]
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]
  rw [mem_stabilizer_iff]
  exact key ⟨v, v.2.fst⟩ v.2.snd

end Local

/-! ### The bundle `G ×_N X^T → X` -/

section Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {H T : Subgroup G}
  {V : Set X}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- With `G_v = σ(v) H σ(v)⁻¹` and `T ≤ H`, the point `(σ(v) h)⁻¹ v` is fixed by `T` for every
`h ∈ H`. -/
theorem inv_smul_mem_fixedTorus (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H)
    (v : V) (h : H) : (σ v * h)⁻¹ • (v : X) ∈ fixedSubMulAction T X := by
  intro t ht
  have hs : (σ v * h) * t * (σ v * h)⁻¹ ∈ stabilizer G (v : X) := (hσ v _).2 (by
    have : (σ v)⁻¹ * ((σ v * h) * t * (σ v * h)⁻¹) * σ v = (h : G) * t * (h : G)⁻¹ := by group
    rw [this]
    exact H.mul_mem (H.mul_mem h.2 (hTH ht)) (H.inv_mem h.2))
  rw [mem_stabilizer_iff] at hs
  calc t • (σ v * h)⁻¹ • (v : X) = (σ v * h)⁻¹ • ((σ v * h) * t * (σ v * h)⁻¹) • (v : X) := by
        rw [smul_smul, smul_smul]; congr 1; group
    _ = (σ v * h)⁻¹ • (v : X) := by rw [hs]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- The chart map `H/(N ∩ H) × V → G ×_N X^T`, `(h (N ∩ H), v) ↦ [σ(v) h, (σ(v) h)⁻¹ v]`, with
`N = N(T)`. -/
def torusChartFun (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H)
    (z : (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H) × V) :
    TwistedProduct (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X) :=
  Quotient.liftOn' z.1
    (fun h => TwistedProduct.mk (σ z.2 * h) ⟨_, inv_smul_mem_fixedTorus σ hσ hTH z.2 h⟩)
    fun h₁ h₂ hh => by
      rw [QuotientGroup.leftRel_apply] at hh
      rw [TwistedProduct.mk_eq_mk_iff]
      refine ⟨⟨_, hh⟩, by simp [mul_assoc], Subtype.ext ?_⟩
      change (σ z.2 * h₁)⁻¹ • (z.2 : X) = ((h₁⁻¹ * h₂ : H) : G) • (σ z.2 * h₂)⁻¹ • (z.2 : X)
      rw [smul_smul]
      congr 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
@[simp]
theorem torusChartFun_mk (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H)
    (h : H) (v : V) :
    torusChartFun σ hσ hTH ((h : H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H), v) =
      TwistedProduct.mk (σ v * h) ⟨_, inv_smul_mem_fixedTorus σ hσ hTH v h⟩ :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem twistedSMul_torusChartFun (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H)
    (z : (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H) × V) :
    TwistedProduct.twistedSMul (fixedSubMulAction T X) (torusChartFun σ hσ hTH z) = z.2 := by
  obtain ⟨q, v⟩ := z
  induction q using QuotientGroup.induction_on with | H h =>
  rw [torusChartFun_mk, TwistedProduct.twistedSMul_mk]
  exact smul_inv_smul _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem torusChartFun_mem (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H)
    (z : (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H) × V) :
    torusChartFun σ hσ hTH z ∈ TwistedProduct.twistedSMul (fixedSubMulAction T X) ⁻¹' V := by
  rw [mem_preimage, twistedSMul_torusChartFun]
  exact z.2.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem twistedProj_torusChartFun (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H)
    (z : (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H) × V) :
    twistedProj _ _ (torusChartFun σ hσ hTH z) =
      σ z.2 • subgroupQuotientIncl H (Subgroup.normalizer (T : Set G)) z.1 := by
  obtain ⟨q, v⟩ := z
  induction q using QuotientGroup.induction_on with | H h =>
  rw [torusChartFun_mk, twistedProj_mk, subgroupQuotientIncl_mk, MulAction.Quotient.smul_coe,
    smul_eq_mul]

theorem continuous_torusChartFun (σ : V → G) (hσc : Continuous σ)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) (hTH : T ≤ H) :
    Continuous (torusChartFun σ hσ hTH) := by
  have hq : IsOpenQuotientMap (Prod.map
      (QuotientGroup.mk : H → H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H) (id : V → V)) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  rw [hq.isQuotientMap.continuous_iff]
  have hg : Continuous fun p : H × V => σ p.2 * (p.1 : G) :=
    (hσc.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  exact TwistedProduct.continuous_mk'.comp (hg.prodMk
    ((hg.inv.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))

omit [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- A point `[g, a]` of `G ×_N X^T` over `v ∈ V` has `σ(v)⁻¹ g N` in the image of `H/(N ∩ H)`. -/
theorem exists_subgroupQuotientIncl_eq [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hT : IsMaximalTorusOf H T) (σ : V → G)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H)
    (z : TwistedProduct (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X))
    (hz : TwistedProduct.twistedSMul (fixedSubMulAction T X) z ∈ V) :
    ∃ q, subgroupQuotientIncl H (Subgroup.normalizer (T : Set G)) q =
      (σ ⟨_, hz⟩)⁻¹ • twistedProj _ _ z := by
  revert hz
  induction z using TwistedProduct.ind with | hp g a =>
  intro hz
  set v : V := ⟨_, hz⟩
  have hv : (v : X) = g • (a : X) := TwistedProduct.twistedSMul_mk _ g a
  set k := (σ v)⁻¹ * g
  have hle : T.map (MulAut.conj k⁻¹⁻¹).toMonoidHom ≤ H := by
    rintro _ ⟨t, ht, rfl⟩
    have hs : g * t * g⁻¹ ∈ stabilizer G (v : X) := by
      rw [mem_stabilizer_iff, hv, smul_smul, inv_mul_cancel_right, mul_smul, a.2 t ht]
    have := (hσ v _).1 hs
    simp only [inv_inv, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, k]
    convert this using 1
    group
  obtain ⟨h, hh, hkh⟩ := hT.exists_mem_mul_mem_normalizer hG hH hle
  refine ⟨((⟨h, hh⟩ : H) : H ⧸ _), ?_⟩
  rw [subgroupQuotientIncl_mk, twistedProj_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
    QuotientGroup.eq]
  have := Subgroup.inv_mem _ hkh
  simpa [k, mul_assoc] using this

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- Two points of `G ×_N A` with the same image in `G/N` and in `X` are equal. -/
theorem eq_of_twistedProj_eq_of_twistedSMul_eq {N : Subgroup G} {S : SubMulAction N X}
    {z z' : TwistedProduct N S} (h1 : twistedProj N S z = twistedProj N S z')
    (h2 : TwistedProduct.twistedSMul S z = TwistedProduct.twistedSMul S z') : z = z' := by
  obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
  obtain ⟨g', a', rfl⟩ := TwistedProduct.mk_surjective z'
  rw [twistedProj_mk, twistedProj_mk, QuotientGroup.eq] at h1
  rw [TwistedProduct.twistedSMul_mk, TwistedProduct.twistedSMul_mk] at h2
  rw [TwistedProduct.mk_eq_mk_iff]
  refine ⟨⟨_, h1⟩, by simp, Subtype.ext ?_⟩
  change (a : X) = (g⁻¹ * g') • (a' : X)
  rw [mul_smul, ← h2, inv_smul_smul]

variable [CompactSpace G]

/-- **The chart of `G ×_N X^T → X` over `V`**: the homeomorphism
`H/(N ∩ H) × V ≅ φ⁻¹(V)`, `(h (N ∩ H), v) ↦ [σ(v) h, (σ(v) h)⁻¹ v]`, for `φ([g, a]) = g a`. -/
def torusChartHomeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T) (σ : V → G) (hσc : Continuous σ)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) :
    (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H) × V ≃ₜ
      TwistedProduct.twistedSMul (fixedSubMulAction T X) ⁻¹' V :=
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hι := (isClosedEmbedding_subgroupQuotientIncl (H := H)
    (Subgroup.isClosed_normalizer (hT.isClosed hG))).isEmbedding
  let ρ : TwistedProduct.twistedSMul (fixedSubMulAction T X) ⁻¹' V → G ⧸ _ := fun z =>
    (σ ⟨_, z.2⟩)⁻¹ •
      twistedProj (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X) z.1
  have hρ : ∀ z, ρ z ∈ range (subgroupQuotientIncl H (Subgroup.normalizer (T : Set G))) :=
    fun z => exists_subgroupQuotientIncl_eq hG hH hT σ hσ z.1 z.2
  { toFun z := ⟨torusChartFun σ hσ hT.le z, torusChartFun_mem σ hσ hT.le z⟩
    invFun z := (hι.toHomeomorph.symm ⟨ρ z, hρ z⟩, ⟨_, z.2⟩)
    left_inv z := by
      have h2 : (⟨_, torusChartFun_mem σ hσ hT.le z⟩ : V) = z.2 :=
        Subtype.ext (twistedSMul_torusChartFun σ hσ hT.le z)
      refine Prod.ext ?_ h2
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      simp only [ρ, IsEmbedding.toHomeomorph_apply_coe, twistedProj_torusChartFun]
      rw [h2, inv_smul_smul]
    right_inv z := by
      apply Subtype.ext
      apply eq_of_twistedProj_eq_of_twistedSMul_eq
      · rw [twistedProj_torusChartFun]
        have := congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨ρ z, hρ z⟩)
        rw [IsEmbedding.toHomeomorph_apply_coe] at this
        simp only [this, ρ, smul_inv_smul]
      · exact twistedSMul_torusChartFun σ hσ hT.le _
    continuous_toFun := (continuous_torusChartFun σ hσc hσ hT.le).subtype_mk _
    continuous_invFun := by
      have hφ : Continuous fun z : TwistedProduct.twistedSMul (fixedSubMulAction T X) ⁻¹' V =>
          (⟨_, z.2⟩ : V) :=
        ((TwistedProduct.continuous_twistedSMul _).comp continuous_subtype_val).subtype_mk _
      have hρc : Continuous ρ := ((hσc.comp hφ).inv).smul
        ((continuous_twistedProj _).comp continuous_subtype_val)
      exact (hι.toHomeomorph.symm.continuous.comp (hρc.subtype_mk _)).prodMk hφ }

/-- **The bundle chart of `G ×_N X^T → X` over `V`** with fiber `H/(N ∩ H)`. -/
def torusBundleChart (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T) (hV : IsOpen V) (σ : V → G)
    (hσc : Continuous σ)
    (hσ : ∀ (v : V) (g : G), g ∈ stabilizer G (v : X) ↔ (σ v)⁻¹ * g * σ v ∈ H) :
    BundleChart (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H)
      (TwistedProduct.twistedSMul (fixedSubMulAction T X)) where
  base := V
  isOpen_base := hV
  toHomeomorph := torusChartHomeomorph hG hH hT σ hσc hσ
  proj_toHomeomorph z := twistedSMul_torusChartFun σ hσ hT.le z

/-- **Exercise II.4, first part** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise II.4 (p. 112)). Let a compact Lie group `G` act on a completely regular Hausdorff space
`X` with all orbits of type `G/H`, let `T` be a maximal torus of `H` and `N = N(T)`. Then
`G ×_N X^T → X`, `[g, x] ↦ g x`, is a bundle with fiber `H/(N ∩ H)`: every point of `X` lies in
the domain of a chart `H/(N ∩ H) × V ≅ φ⁻¹(V)`. -/
theorem exists_bundleChart_twistedSMul_fixedTorus
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompletelyRegularSpace X] [T2Space X]
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hT : IsMaximalTorusOf H T) (x : X) :
    ∃ φ : BundleChart (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H)
      (TwistedProduct.twistedSMul (fixedSubMulAction T X)), x ∈ φ.base := by
  obtain ⟨V, hV, hxV, σ, hσc, hσ⟩ := exists_local_stabilizer_conj hG hX x
  exact ⟨torusBundleChart hG (isClosed_of_isOrbitOfType hX x) hT hV σ hσc hσ, hxV⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]
  [CompactSpace G] in
/-- The map `G ×_N X^T → X`, `[g, x] ↦ g x`, is onto when all orbits have type `G/H` and
`T ≤ H`. -/
theorem surjective_twistedSMul_fixedTorus (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    (hTH : T ≤ H) : Surjective (TwistedProduct.twistedSMul (fixedSubMulAction T X)) := fun x => by
  obtain ⟨g, hg⟩ := exists_smul_mem_fixedTorus hX hTH x
  exact ⟨TwistedProduct.mk g⁻¹ ⟨_, hg⟩, by simp⟩

end Chart

/-! ### The homeomorphism `X^T / N ≅ X / G` -/

section OrbitSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {H T : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [ContinuousSMul G X] in
/-- The map `X^T / N → X / G` induced by the inclusion `X^T ⊆ X`, with `N = N(T)`. -/
def fixedTorusOrbitMap (T : Subgroup G) :
    orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X) →
      orbitRel.Quotient G X :=
  Quotient.map' (fun a => (a : X)) fun _ _ ⟨n, hn⟩ => ⟨(n : G), congrArg Subtype.val hn⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [ContinuousSMul G X] in
@[simp]
theorem fixedTorusOrbitMap_mk (T : Subgroup G) (a : fixedSubMulAction T X) :
    fixedTorusOrbitMap T (Quotient.mk _ a) = Quotient.mk (orbitRel G X) (a : X) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
theorem continuous_fixedTorusOrbitMap (T : Subgroup G) :
    Continuous (fixedTorusOrbitMap (X := X) T) :=
  Continuous.quotient_map' continuous_subtype_val _

theorem isClosedMap_fixedTorusOrbitMap [T2Space X] (T : Subgroup G) :
    IsClosedMap (fixedTorusOrbitMap (X := X) T) := by
  intro C hC
  have hC' : IsClosed (Quotient.mk _ ⁻¹' C :
      Set (fixedSubMulAction T X)) := hC.preimage continuous_quotient_mk'
  have hS : IsClosed ((fun a : fixedSubMulAction T X => (a : X)) '' (Quotient.mk _ ⁻¹' C)) :=
    isClosed_fixedSubMulAction.isClosedEmbedding_subtypeVal.isClosedMap _ hC'
  have : fixedTorusOrbitMap T '' C = Quotient.mk (orbitRel G X) ''
      ((fun a : fixedSubMulAction T X => (a : X)) '' (Quotient.mk _ ⁻¹' C)) := by
    rw [← image_comp]
    conv_lhs => rw [← image_preimage_eq C Quotient.mk''_surjective, ← image_comp]
    rfl
  rw [this]
  exact isClosedMap_orbitRel_mk _ hS

/-- **Exercise II.4, second part** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise II.4 (p. 112)). Let a compact Lie group `G` act on a Hausdorff space `X` with all orbits
of type `G/H`, let `T` be a maximal torus of `H` and `N = N(T)`. The inclusion `X^T ⊆ X` induces a
homeomorphism `X^T / N ≅ X / G`. -/
theorem isHomeomorph_fixedTorusOrbitMap (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [T2Space X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hT : IsMaximalTorusOf H T) :
    IsHomeomorph (fixedTorusOrbitMap (X := X) T) := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨continuous_fixedTorusOrbitMap T, isClosedMap_fixedTorusOrbitMap T, ?_, ?_⟩
  · intro q q' hq
    induction q using Quotient.inductionOn' with | h a =>
    induction q' using Quotient.inductionOn' with | h b =>
    obtain ⟨g, hg⟩ := Quotient.exact hq
    obtain ⟨n, hn, hnb⟩ := exists_mem_normalizer_smul_eq hG hX hT a.2 b.2 hg
    exact Quotient.sound ⟨⟨n, hn⟩, Subtype.ext hnb⟩
  · intro q
    induction q using Quotient.inductionOn' with | h x =>
    obtain ⟨g, hg⟩ := exists_smul_mem_fixedTorus hX hT.le x
    exact ⟨Quotient.mk _ ⟨_, hg⟩, Quotient.sound ⟨g, rfl⟩⟩

/-- The homeomorphism `X^T / N ≅ X / G` of Exercise II.4 of Bredon, *Introduction to Compact
Transformation Groups* (p. 112). -/
def fixedTorusOrbitHomeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [T2Space X]
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hT : IsMaximalTorusOf H T) :
    orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X) ≃ₜ
      orbitRel.Quotient G X :=
  (isHomeomorph_fixedTorusOrbitMap hG hX hT).homeomorph

@[simp]
theorem fixedTorusOrbitHomeomorph_mk (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [T2Space X]
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hT : IsMaximalTorusOf H T)
    (a : fixedSubMulAction T X) :
    fixedTorusOrbitHomeomorph hG hX hT (Quotient.mk _ a) = Quotient.mk (orbitRel G X) (a : X) :=
  rfl

end OrbitSpace

end TopComb
