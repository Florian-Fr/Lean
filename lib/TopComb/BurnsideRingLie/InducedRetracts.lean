module

public import TopComb.BurnsideRingLie.RetractMarks
public import TopComb.TransformationGroups.TwistedProduct

/-!
# Quotients and induction of `G`-ENRs

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 243. Let `Γ` and `G` be compact Lie
groups.

* `IsGENR.of_quotientMap`: let `φ : Γ → G` be a continuous surjective homomorphism with kernel `N`.
  If `X` is a `Γ`-ENR, then `X/N` is a `G`-ENR.
* `IsGENR.twistedProduct`: for a closed subgroup `H` of `G` and an `H`-ENR `X` the space `G ×_H X`
  is a `G`-ENR (proof of Proposition IV.(2.14)). It is the quotient of the `(G × H)`-ENR `G × X`.
* `IsGENR.fixedPoints_weyl`: for a closed subgroup `H` of `G` and a `G`-ENR `X` the space `X^H` is a
  `WH`-ENR (display IV.(2.13)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace unitInterval

namespace TopComb

/-! ### Quotients -/

section Quotient

variable {Γ G X Z : Type*} [Group Γ] [Group G] [MulAction Γ X] [MulAction G Z]
  {φ : Γ →* G} {q : X → Z}

/-- The isotropy group of the image of `x` in `X/N` is the image of the isotropy group of `x`. -/
theorem stabilizer_eq_map_of_quotient (hφs : Function.Surjective φ)
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    (x : X) : stabilizer G (q x) = (stabilizer Γ x).map φ := by
  ext g
  constructor
  · intro hg
    obtain ⟨γ, rfl⟩ := hφs g
    obtain ⟨n, hn, hnx⟩ := hker (γ • x) x ((hqφ γ x).trans hg)
    exact ⟨n * γ, (mul_smul n γ x).trans hnx, by rw [_root_.map_mul, hn, one_mul]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact (hqφ γ x).symm.trans (congrArg q hγ)

/-- `X/N` has only finitely many orbit types if `X` has only finitely many orbit types. -/
theorem finite_range_orbitTypeOf_quotient (hφs : Function.Surjective φ)
    (hqs : Function.Surjective q) (hqφ : ∀ γ x, q (γ • x) = φ γ • q x)
    (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    (hfin : (range (orbitTypeOf Γ : X → OrbitType Γ)).Finite) :
    (range (orbitTypeOf G : Z → OrbitType G)).Finite := by
  refine (hfin.image fun o => OrbitType.mk (o.out.map φ)).subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := hqs z
  refine ⟨_, mem_range_self x, ?_⟩
  obtain ⟨γ, hγ⟩ := orbitType_mk_eq_mk_iff.1 (OrbitType.mk_out (orbitTypeOf Γ x))
  refine orbitType_mk_eq_mk_iff.2 ⟨φ γ, ?_⟩
  rw [stabilizer_eq_map_of_quotient hφs hqφ hker, ← hγ, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext δ
  simp

variable [TopologicalSpace X] [TopologicalSpace Z]

/-- Contractions to orbits of `X` induce contractions to orbits of `X/N`. -/
theorem IsLocallyOrbitContractible.of_quotient (hX : IsLocallyOrbitContractible Γ X)
    (hφs : Function.Surjective φ) (hq : IsOpenQuotientMap q)
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y) :
    IsLocallyOrbitContractible G Z := by
  intro z O hO hOG hz
  obtain ⟨x, rfl⟩ := hq.surjective z
  obtain ⟨W, h, hW, hWΓ, hxW, hhc, hhO, hh0, hh1, hhx, hhΓ⟩ := hX x (q ⁻¹' O)
    (hO.preimage hq.continuous) (fun γ y hy => by
      rw [mem_preimage, hqφ]
      exact hOG _ _ hy) hz
  let s : Z → X := Function.surjInv hq.surjective
  have hs : ∀ z, q (s z) = z := Function.surjInv_eq hq.surjective
  have hWs : ∀ y, q y ∈ q '' W ↔ y ∈ W := fun y => by
    refine ⟨?_, mem_image_of_mem q⟩
    rintro ⟨w, hw, hwy⟩
    obtain ⟨γ, -, rfl⟩ := hker w y hwy
    exact hWΓ γ w hw
  have hsW : ∀ z ∈ q '' W, s z ∈ W := fun z hz => (hWs _).1 ((hs z).symm ▸ hz)
  have hqh : ∀ y ∈ W, ∀ t, q (h (s (q y), t)) = q (h (y, t)) := fun y hy t => by
    obtain ⟨γ, hγ, hγy⟩ := hker y (s (q y)) (hs _).symm
    rw [← hγy, hhΓ γ y hy, hqφ, hγ, one_smul]
  have hso : ∀ z ∈ orbit G (q x), s z ∈ orbit Γ x := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨γ, rfl⟩ := hφs g
    obtain ⟨n, -, hn⟩ := hker (γ • x) (s (φ γ • q x)) (by rw [hs, hqφ])
    exact ⟨n * γ, (mul_smul n γ x).trans hn⟩
  refine ⟨q '' W, fun p => q (h (s p.1, p.2)), hq.isOpenMap _ hW, ?_, mem_image_of_mem q hxW, ?_,
    fun z hz t => hhO _ (hsW z hz) t, fun z hz => ?_, fun z hz => ?_, fun z hz t => ?_,
    fun g z hz t => ?_⟩
  · rintro g _ ⟨w, hw, rfl⟩
    obtain ⟨γ, rfl⟩ := hφs g
    exact ⟨γ • w, hWΓ γ w hw, hqφ γ w⟩
  · rintro ⟨z, t⟩ ⟨⟨y, hy, hyz⟩, -⟩
    change q y = z at hyz
    subst hyz
    refine ContinuousAt.continuousWithinAt ?_
    refine ((hq.prodMap (IsOpenQuotientMap.id (X := I))).continuousAt_comp_iff (x := (y, t))).1 ?_
    have hWo : W ×ˢ (univ : Set I) ∈ 𝓝 (y, t) := (hW.prod isOpen_univ).mem_nhds ⟨hy, mem_univ t⟩
    refine (hq.continuous.continuousAt.comp (hhc.continuousAt hWo)).congr ?_
    exact Filter.eventually_of_mem hWo fun p hp => (hqh p.1 hp.1 p.2).symm
  · change q (h (s z, 0)) = z
    rw [hh0 _ (hsW z hz), hs]
  · obtain ⟨γ, hγ⟩ := hh1 _ (hsW z hz)
    refine ⟨φ γ, ?_⟩
    change φ γ • q x = q (h (s z, 1))
    rw [← hqφ]
    exact congrArg q hγ
  · change q (h (s z, t)) = z
    rw [hhx _ (hso z hz) t, hs]
  · obtain ⟨γ, rfl⟩ := hφs g
    change q (h (s (φ γ • z), t)) = φ γ • q (h (s z, t))
    have := hqh (γ • s z) (hWΓ γ _ (hsW z hz)) t
    rw [hqφ, hs] at this
    rw [this, hhΓ γ _ (hsW z hz), hqφ]

/-- **Quotients of `G`-ENRs**: let `φ : Γ → G` be a continuous surjective homomorphism of compact
Lie groups with kernel `N`, let `X` be a `Γ`-ENR and `q : X → Z` a quotient map onto a `G`-space
with `q(γ x) = φ(γ) q(x)` whose fibres are the `N`-orbits. Then `Z = X/N` is a `G`-ENR. -/
theorem IsGENR.of_quotientMap [TopologicalSpace Γ] [CompactSpace Γ]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR Γ X) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) (hq : IsQuotientMap q)
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y) :
    IsGENR G Z := by
  have := hΓ.isTopologicalGroup
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := h.continuousSMul
  have hNc : IsClosed (φ.ker : Set Γ) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hφ
  have : CompactSpace φ.ker := isCompact_iff_compactSpace.1 hNc.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ _ hNc
  have hE := (h.of_monoidHom φ.ker.subtype continuous_subtype_val
    fun _ _ => rfl).isENR_orbitSpace hNL
  let f : orbitRel.Quotient φ.ker X → Z := Quotient.lift q (by
    rintro _ y ⟨n, rfl⟩
    change q ((n : Γ) • y) = q y
    rw [hqφ, MonoidHom.mem_ker.1 n.2, one_smul])
  have hf : IsQuotientMap f := .of_comp continuous_quotient_mk' (hq.continuous.quotient_lift _) hq
  have hfi : Function.Injective f := by
    intro a b hab
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    obtain ⟨γ, hγ, hγx⟩ := hker y x hab.symm
    exact Quotient.sound ⟨⟨γ, hγ⟩, hγx⟩
  let e : orbitRel.Quotient φ.ker X ≃ₜ Z :=
    (Equiv.ofBijective f ⟨hfi, hf.surjective⟩).toHomeomorph fun s => hf.isOpen_preimage
  have hZ : IsENR Z := hE.of_homeomorph e
  have hqo : IsOpenQuotientMap q := by
    have h₁ : IsOpenQuotientMap (Quotient.mk (orbitRel φ.ker X)) :=
      MulAction.isOpenQuotientMap_quotientMk
    exact (e.isOpenQuotientMap.comp h₁ : IsOpenQuotientMap (e ∘ Quotient.mk _))
  have hφo : IsOpenQuotientMap φ :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap (hφ.isClosedMap.isQuotientMap hφ hφs)
  have : ContinuousSMul G Z := by
    refine ⟨((hφo.prodMap hqo).isQuotientMap.continuous_iff).2 ?_⟩
    refine (hq.continuous.comp continuous_smul).congr fun p => ?_
    exact hqφ p.1 p.2
  have := hZ.metrizableSpace
  have := hZ.separableSpace
  have := hZ.locallyCompactSpace
  obtain ⟨n, hn⟩ := hZ.exists_hasCoveringDimLE
  exact isGENR_of_isLocallyOrbitContractible hG hn
    (finite_range_orbitTypeOf_quotient hφs hq.surjective hqφ hker (h.finite_range_orbitTypeOf hΓ))
    ((h.isLocallyOrbitContractible hΓ).of_quotient hφs hqo hqφ hker)

end Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-! ### Twisted products -/

section TwistedProduct

/-- The action `(g, h) • a = g a h⁻¹` of `G × H` on `G`. -/
@[implicit_reducible]
def leftRightAction {G : Type*} [Group G] (H : Subgroup G) : MulAction (G × H) G where
  smul p a := p.1 * a * (p.2 : G)⁻¹
  one_smul a := by
    change 1 * a * ((1 : H) : G)⁻¹ = a
    simp
  mul_smul p p' a := by
    change p.1 * p'.1 * a * ((p.2 * p'.2 : H) : G)⁻¹ = p.1 * (p'.1 * a * (p'.2 : G)⁻¹) * (p.2 : G)⁻¹
    simp [mul_assoc]

/-- **Induction of `H`-ENRs** (tom Dieck, *Transformation Groups*, proof of Proposition IV.(2.14)
(p. 243)): for a closed subgroup `H` of a compact Lie group `G` and an `H`-ENR `X`, the space
`G ×_H X` is a `G`-ENR. -/
theorem IsGENR.twistedProduct (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {X : Type*} [TopologicalSpace X] [MulAction H X]
    (h : IsGENR H X) : IsGENR G (TwistedProduct H X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := h.continuousSMul
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hHL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have hΓ := isFiniteDimRealLieGroup_prod hG hHL
  let _ : MulAction (G × H) G := leftRightAction H
  let _ : MulAction (G × H) X := MulAction.compHom X (MonoidHom.snd G H)
  have : ContinuousSMul (G × H) G := by
    refine ⟨?_⟩
    change Continuous fun p : (G × H) × G => p.1.1 * p.2 * (p.1.2 : G)⁻¹
    fun_prop
  have : IsPretransitive (G × H) G := ⟨fun a b => ⟨(b * a⁻¹, 1), by
    change b * a⁻¹ * a * ((1 : H) : G)⁻¹ = b
    simp⟩⟩
  have h₁ : IsGENR (G × H) G := isGENR_of_isPretransitive hΓ
  have h₂ : IsGENR (G × H) X := h.of_monoidHom (MonoidHom.snd G H) continuous_snd fun _ _ => rfl
  refine (h₁.prod hΓ h₂).of_quotientMap (φ := MonoidHom.fst G H) (q := TwistedProduct.mk') hΓ hG
    continuous_fst Prod.fst_surjective TwistedProduct.isOpenQuotientMap_mk'.isQuotientMap ?_ ?_
  · rintro ⟨g, k⟩ ⟨a, x⟩
    change (TwistedProduct.mk (g * a * (k : G)⁻¹) (k • x) : TwistedProduct H X) =
      g • TwistedProduct.mk a x
    rw [TwistedProduct.smul_mk, ← TwistedProduct.mk_mul_smul, inv_mul_cancel_right]
  · rintro ⟨a, x⟩ ⟨a', x'⟩ hxx
    obtain ⟨k, hk, hx⟩ : ∃ k : H, a' = a * k ∧ x = k • x' := TwistedProduct.mk_eq_mk_iff.1 hxx
    refine ⟨(1, k⁻¹), rfl, Prod.ext ?_ ?_⟩
    · change 1 * a * ((k⁻¹ : H) : G)⁻¹ = a'
      simp [hk]
    · change k⁻¹ • x = x'
      rw [hx, inv_smul_smul]

/-- `G ×_H X` is compact if `G` and `X` are compact. -/
instance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {H : Subgroup G} {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction H X] :
    CompactSpace (TwistedProduct H X) :=
  ⟨by
    rw [← (range_eq_univ.2 fun z => by
      obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
      exact ⟨(g, a), rfl⟩ : range (TwistedProduct.mk' : G × X → TwistedProduct H X) = univ)]
    exact isCompact_range TwistedProduct.continuous_mk'⟩

end TwistedProduct

/-! ### Fixed point sets -/

/-- **The `WH`-space `X^H`** (tom Dieck, *Transformation Groups*, display IV.(2.13) (p. 243)): for a
closed subgroup `H` of a compact Lie group `G` and a `G`-ENR `X` the fixed point set `X^H` is a
`WH`-ENR for `WH = NH/H`. -/
theorem IsGENR.fixedPoints_weyl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {X : Type*} [TopologicalSpace X] [MulAction G X]
    (h : IsGENR G X) : IsGENR (NormalizerQuotient H) (fixedSubMulAction H X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  exact (h.fixedPoints H).of_quotientMap (φ := QuotientGroup.mk' _) (q := id) hNL
    (isFiniteDimRealLieGroup_quotient hNL (hH.preimage continuous_subtype_val))
    continuous_quotient_mk' (QuotientGroup.mk'_surjective _) IsQuotientMap.id (fun _ _ => rfl)
    fun x y hxy => ⟨1, map_one _, (one_smul _ x).trans hxy⟩

end TopComb
