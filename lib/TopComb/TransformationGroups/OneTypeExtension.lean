module

public import TopComb.Dimension.SectionExtension
public import TopComb.TransformationGroups.SliceTheorem
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# Extending equivariant maps on spaces with one orbit type

`TopComb.paracompactSpace_orbitRel_quotient`: for a compact group `G` acting on a paracompact space
`X`, the orbit space `X/G` is paracompact.

`TopComb.exists_equivariant_extension_of_isOrbitOfType`: let a compact Lie group `G` act on a
completely regular Hausdorff space `X` all of whose orbits have type `G/H`, with `X/G` paracompact
and `dim X/G ≤ n`, and let `Y` be a `G`-space whose fixed point set `Y^H` is homeomorphic to an
`(n - 1)`-connected compact polyhedron, or more generally is a compact `(n - 1)`-connected
Euclidean neighborhood retract
(`TopComb.exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract`). Then
every equivariant map `A → Y` on a closed invariant `A ⊆ X` extends to an equivariant map
`X → Y`. This is the extension step of Theorem II.9.3 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (p. 105). Over an open set `U` of
`X/G` with an equivariant local product `(G/H) × U ≅ π⁻¹(U)` (Theorem II.5.8,
`TopComb.exists_localTrivialization_of_lieGroup`), an equivariant map is `[g, u] ↦ g s(u)` for a
map `s : U → Y^H`, and Lemma II.9.1
(`TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`) extends `s`;
these local extensions are assembled along a locally finite closed cover of `X/G`
(`TopComb.exists_extension_of_locallyFinite`), as in the proof of Lemma II.9.2.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

open scoped ContDiff

namespace TopComb

section Paracompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Orbit spaces of paracompact spaces.** For a compact group `G` acting on a paracompact space
`X`, the orbit space `X/G` is paracompact. -/
theorem paracompactSpace_orbitRel_quotient [ParacompactSpace X] :
    ParacompactSpace (orbitRel.Quotient G X) := by
  refine ⟨fun α s hso hsc => ?_⟩
  let π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  have hπo : IsOpenMap π := isOpenMap_quotient_mk'_mul
  have hπc : Continuous π := continuous_quotient_mk'
  obtain ⟨v, hvo, hvc, hvl, hvs⟩ := precise_refinement (fun a => π ⁻¹' s a)
    (fun a => (hso a).preimage hπc) (by rw [← preimage_iUnion, hsc, preimage_univ])
  refine ⟨α, fun a => π '' v a, fun a => hπo _ (hvo a), ?_, ?_, fun a => ⟨a, ?_⟩⟩
  · rw [← image_iUnion, hvc, image_univ_of_surjective Quotient.mk_surjective]
  · intro q
    induction q using Quotient.inductionOn with | h x =>
    -- an open neighborhood of the orbit of `x` meeting finitely many `v a`
    choose t ht hfin using hvl
    have hK : IsCompact (range fun g : G => g • x) := isCompact_range (by fun_prop)
    obtain ⟨fs, -, hfs⟩ := hK.elim_nhds_subcover (fun y => interior (t y))
      fun y _ => interior_mem_nhds.2 (ht y)
    let W := ⋃ y ∈ fs, interior (t y)
    have hWo : IsOpen W := isOpen_biUnion fun _ _ => isOpen_interior
    let V := (π '' Wᶜ)ᶜ
    have hVo : IsOpen V := (isClosedMap_orbitRel_mk _ hWo.isClosed_compl).isOpen_compl
    have hxV : π x ∈ V := by
      rintro ⟨y, hy, hyx⟩
      obtain ⟨g, hg⟩ : y ∈ orbit G x := Quotient.exact hyx
      exact hy (hfs ⟨g, hg⟩)
    refine ⟨V, hVo.mem_nhds hxV, (fs.finite_toSet.biUnion fun y _ => hfin y).subset ?_⟩
    rintro a ⟨_, ⟨u, hu, rfl⟩, hV⟩
    have huW : u ∈ W := by
      by_contra h
      exact hV ⟨u, h, rfl⟩
    simp only [W, mem_iUnion, exists_prop] at huW
    obtain ⟨y, hy, huy⟩ := huW
    exact mem_biUnion hy ⟨u, hu, interior_subset huy⟩
  · exact (image_mono (hvs a)).trans (image_preimage_subset _ _)

end Paracompact

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompletelyRegularSpace X] [T2Space X] {H : Subgroup G}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

include I

/-- **Equivariant extension for one orbit type, Euclidean neighborhood retract form.** Let a
compact Lie group `G` act on a completely regular Hausdorff space `X` all of whose orbits have type
`G/H`, with `X/G` paracompact and `dim X/G ≤ n`. Let `Y` be a `G`-space whose fixed point set
`Y^H` is a compact, `(n - 1)`-connected Euclidean neighborhood retract. Then every function `f`
continuous and equivariant on a closed invariant `A ⊆ X` agrees on `A` with an equivariant map
`X → Y`. -/
theorem exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) [ParacompactSpace (orbitRel.Quotient G X)]
    (hdim : HasCoveringDimLE (orbitRel.Quotient G X) n) [CompactSpace (fixedSubMulAction H Y)]
    (hYr : IsEuclideanNeighborhoodRetract (fixedSubMulAction H Y))
    (hY : TopologicalSpace.IsConnBelow n (fixedSubMulAction H Y)) {A : Set X} (hA : IsClosed A)
    (hAG : ∀ (g : G), ∀ a ∈ A, g • a ∈ A) (f : X → Y) (hfc : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ a ∈ A, f (g • a) = g • f a) :
    ∃ F : C(X, Y), (∀ (g : G) (x : X), F (g • x) = g • F x) ∧ EqOn F f A := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  let π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  have hπc : Continuous π := continuous_quotient_mk'
  have hπg : ∀ (g : G) (x : X), π (g • x) = π x := fun g x => Quotient.sound ⟨g, rfl⟩
  choose U φ hUo hqU hφπ hφG using exists_localTrivialization_of_lieGroup I hX
  obtain ⟨C, hCc, hCl, hCu, hCU⟩ := exists_locallyFinite_isClosed_cover U hUo hqU
  have hAsat : π ⁻¹' (π '' A) = A := by
    ext x
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨a, ha, hax⟩
    obtain ⟨g, hg⟩ : a ∈ orbit G x := Quotient.exact hax
    have := hAG g⁻¹ a ha
    rwa [← hg, inv_smul_smul] at this
  -- the condition of equivariance over a point of `X/G`
  let R : orbitRel.Quotient G X → (X → Y) → Prop :=
    fun q τ => ∀ x, π x = q → ∀ g : G, τ (g • x) = g • τ x
  have hR : ∀ q τ τ', EqOn τ τ' (π ⁻¹' {q}) → R q τ → R q τ' := by
    intro q τ τ' h hτ x hx g
    have h₁ : x ∈ π ⁻¹' {q} := hx
    have h₂ : g • x ∈ π ⁻¹' {q} := by
      show π (g • x) = q
      rw [hπg, hx]
    rw [← h h₁, ← h h₂]
    exact hτ x hx g
  -- the chart inverse
  have hsymm : ∀ q (x : X) (hx : π x ∈ U q), (((φ q).symm ⟨x, hx⟩).2 : orbitRel.Quotient G X)
      = π x := fun q x hx => by
    have := hφπ q ((φ q).symm ⟨x, hx⟩)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have hsymmG : ∀ q (g : G) (x : X) (hx : π x ∈ U q) (hgx : π (g • x) ∈ U q),
      (φ q).symm ⟨g • x, hgx⟩ = (g • ((φ q).symm ⟨x, hx⟩).1, ((φ q).symm ⟨x, hx⟩).2) := by
    intro q g x hx hgx
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hφG, Homeomorph.apply_symm_apply]
  have hext : ∀ i (K : Set (orbitRel.Quotient G X)), IsClosed K → K ⊆ C i →
      ∀ τ : X → Y, ContinuousOn τ (π ⁻¹' K) → (∀ q ∈ K, R q τ) →
      ∃ t : X → Y, ContinuousOn t (π ⁻¹' C i) ∧ (∀ q ∈ C i, R q t) ∧ EqOn t τ (π ⁻¹' K) := by
    intro i K hK hKC τ hτc hτR
    -- the base points `φ(H, u)`, fixed by `H`
    let b₀ : U i → X := fun u => φ i (((1 : G) : G ⧸ H), u)
    have hb₀c : Continuous b₀ :=
      continuous_subtype_val.comp ((φ i).continuous.comp (continuous_const.prodMk continuous_id))
    have hb₀π : ∀ u, π (b₀ u) = u := fun u => hφπ i _
    have hb₀H : ∀ u, ∀ h ∈ H, h • b₀ u = b₀ u := fun u h hh => by
      simp only [b₀]
      rw [← hφG]
      congr 3
      show ((h * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [QuotientGroup.eq]
      simpa using H.inv_mem hh
    have hfix : ∀ u : U i, (u : orbitRel.Quotient G X) ∈ K → τ (b₀ u) ∈ fixedSubMulAction H Y :=
      fun u hu h hh => by
        rw [← hτR _ hu (b₀ u) (hb₀π u) h, hb₀H u h hh]
    have hCi : IsClosed (C i) := hCc i
    have : ParacompactSpace (C i) := hCi.isClosedEmbedding_subtypeVal.paracompactSpace
    have hdimC : HasCoveringDimLE (C i) n := hCi.hasCoveringDimLE hdim
    let K' : Set (C i) := Subtype.val ⁻¹' K
    have hK' : IsClosed K' := hK.preimage continuous_subtype_val
    let ι : C i → U i := fun y => ⟨y.1, hCU i y.2⟩
    have hιc : Continuous ι := (continuous_subtype_val).subtype_mk _
    let s : C(K', fixedSubMulAction H Y) := ⟨fun y => ⟨τ (b₀ (ι y.1)), hfix _ y.2⟩, by
      refine Continuous.subtype_mk ?_ _
      refine hτc.comp_continuous (hb₀c.comp (hιc.comp continuous_subtype_val)) fun y => ?_
      show π (b₀ (ι y.1)) ∈ K
      rw [hb₀π]
      exact y.2⟩
    obtain ⟨σ, hσ⟩ :=
      exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hdimC hYr hY hK' s
    -- the equivariant map `[g, u] ↦ g σ(u)` on `(G/H) × C i`
    have hwd : ∀ (y : C i) (a b : G), (QuotientGroup.leftRel H) a b →
        a • (σ y : Y) = b • (σ y : Y) := fun y a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      have := (σ y).2 _ hab
      rw [show b = a * (a⁻¹ * b) by group, mul_smul]
      exact congrArg (a • ·) this.symm
    let Ψ : (G ⧸ H) × C i → Y := fun z =>
      Quotient.liftOn' z.1 (fun a => a • (σ z.2 : Y)) fun a b hab => hwd z.2 a b hab
    have hΨ : ∀ (a : G) (y : C i), Ψ ((a : G ⧸ H), y) = a • (σ y : Y) := fun _ _ => rfl
    have hΨc : Continuous Ψ := by
      have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H) (id : C i → C i)) :=
        QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
      rw [hq.isQuotientMap.continuous_iff]
      show Continuous fun z : G × C i => z.1 • (σ z.2 : Y)
      exact continuous_fst.smul (continuous_subtype_val.comp (σ.continuous.comp continuous_snd))
    have hΨG : ∀ (g : G) (z : G ⧸ H) (y : C i), Ψ (g • z, y) = g • Ψ (z, y) := by
      intro g z y
      induction z using QuotientGroup.induction_on with | H a =>
      rw [show g • (a : G ⧸ H) = ((g * a : G) : G ⧸ H) from rfl, hΨ, hΨ, mul_smul]
    let t : X → Y := fun x =>
      if hx : π x ∈ C i then Ψ (((φ i).symm ⟨x, hCU i hx⟩).1, ⟨π x, hx⟩) else τ x
    have ht : ∀ x (hx : π x ∈ C i), t x = Ψ (((φ i).symm ⟨x, hCU i hx⟩).1, ⟨π x, hx⟩) :=
      fun x hx => by simp only [t, hx, ↓reduceDIte]
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (π ⁻¹' C i).domRestrict t = fun x : π ⁻¹' C i =>
          Ψ (((φ i).symm ⟨x.1, hCU i x.2⟩).1, ⟨π x.1, x.2⟩) := by
        funext x
        exact ht x.1 x.2
      rw [this]
      refine hΨc.comp (Continuous.prodMk ?_ ?_)
      · refine continuous_fst.comp ((φ i).symm.continuous.comp ?_)
        exact continuous_subtype_val.subtype_mk _
      · exact (hπc.comp continuous_subtype_val).subtype_mk _
    · intro q hq x hx g
      have hxC : π x ∈ C i := hx ▸ hq
      have hgxC : π (g • x) ∈ C i := by rw [hπg]; exact hxC
      rw [ht x hxC, ht (g • x) hgxC, hsymmG i g x (hCU i hxC) (hCU i hgxC), ← hΨG]
      congr 2
      exact Subtype.ext (hπg g x)
    · intro x hxK
      have hxC : π x ∈ C i := hKC hxK
      rw [ht x hxC]
      set z := (φ i).symm ⟨x, hCU i hxC⟩ with hz
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.1
      have hz2 : z.2 = ι ⟨π x, hxC⟩ := Subtype.ext (hsymm i x (hCU i hxC))
      have hzeq : z = ((a : G ⧸ H), ι ⟨π x, hxC⟩) := Prod.ext ha.symm hz2
      have h1 : (φ i z : X) = x := by rw [hz, Homeomorph.apply_symm_apply]
      have h2 : (φ i ((a : G ⧸ H), ι ⟨π x, hxC⟩) : X) = a • b₀ (ι ⟨π x, hxC⟩) := by
        simp only [b₀]
        rw [← hφG]
        congr 3
        show ((a : G) : G ⧸ H) = ((a * 1 : G) : G ⧸ H)
        rw [mul_one]
      have hx' : x = a • b₀ (ι ⟨π x, hxC⟩) := by
        calc x = φ i z := h1.symm
          _ = φ i ((a : G ⧸ H), ι ⟨π x, hxC⟩) := by rw [hzeq]
          _ = a • b₀ (ι ⟨π x, hxC⟩) := h2
      rw [← ha, hΨ]
      have hσK := hσ ⟨⟨π x, hxC⟩, hxK⟩
      have hσK' : (σ ⟨π x, hxC⟩ : Y) = τ (b₀ (ι ⟨π x, hxC⟩)) := congrArg Subtype.val hσK
      rw [hσK', ← hτR (π x) hxK _ (hb₀π _) a, ← hx']
  obtain ⟨F, hFR, hFA⟩ := exists_extension_of_locallyFinite hπc hCc hCl hCu R hR hext
    (isClosedMap_orbitRel_mk _ hA) f (by rwa [hAsat]) fun q hq x hx g => by
      have hxA : x ∈ A := by
        rw [← hAsat]
        show π x ∈ π '' A
        rw [hx]
        exact hq
      exact hfG g x hxA
  refine ⟨F, fun g x => hFR (π x) x rfl g, ?_⟩
  rwa [hAsat] at hFA

/-- **Equivariant extension for one orbit type.** Let a compact Lie group `G` act on a completely
regular Hausdorff space `X` all of whose orbits have type `G/H`, with `X/G` paracompact and
`dim X/G ≤ n`. Let `Y` be a `G`-space whose fixed point set `Y^H` is homeomorphic to the
realization of a simplicial complex on a finite vertex type and is `(n - 1)`-connected. Then every
function `f` continuous and equivariant on a closed invariant `A ⊆ X` agrees on `A` with an
equivariant map `X → Y`. -/
theorem exists_equivariant_extension_of_isOrbitOfType (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    [ParacompactSpace (orbitRel.Quotient G X)] (hdim : HasCoveringDimLE (orbitRel.Quotient G X) n)
    {V : Type*} [Finite V] (L : AbstractSimplicialComplex V)
    (e : L.Realization ≃ₜ fixedSubMulAction H Y)
    (hY : TopologicalSpace.IsConnBelow n (fixedSubMulAction H Y)) {A : Set X} (hA : IsClosed A)
    (hAG : ∀ (g : G), ∀ a ∈ A, g • a ∈ A) (f : X → Y) (hfc : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ a ∈ A, f (g • a) = g • f a) :
    ∃ F : C(X, Y), (∀ (g : G) (x : X), F (g • x) = g • F x) ∧ EqOn F f A := by
  have : CompactSpace (fixedSubMulAction H Y) := e.compactSpace
  have : Nonempty (fixedSubMulAction H Y) := hY.1
  exact exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract I hX hdim
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization L e) hY hA hAG f hfc hfG

end LieGroup

/-! ### The fixed point set of an associated bundle -/

section Associated

attribute [local instance] balancedProductSMulLeft

variable {G : Type*} [Group G] {H : Subgroup G}
  {E : Type*} [MulAction (NormalizerQuotient H) E]

/-- The map `e ↦ [eH, e]` of a `K`-space `E`, `K = N(H)/H`, into `(G/H) ×_K E`. -/
def associatedFixedMap (e : E) : BalancedProduct (NormalizerQuotient H) (G ⧸ H) E :=
  BalancedProduct.mk _ ((1 : G) : G ⧸ H) e

omit [MulAction (NormalizerQuotient H) E] in
theorem smul_one_coe_eq_iff (g : G) : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
  rw [← mem_stabilizer_iff, MulAction.stabilizer_quotient]

/-- `[eH, e]` is fixed by `H`. -/
theorem associatedFixedMap_mem (e : E) :
    associatedFixedMap (G := G) e ∈
      fixedSubMulAction H (BalancedProduct (NormalizerQuotient H) (G ⧸ H) E) := fun h hh => by
  rw [associatedFixedMap, smul_balancedProduct_mk, (smul_one_coe_eq_iff h).2 hh]

/-- `e ↦ [eH, e]` is injective: `N(H)/H` acts freely on `G/H`. -/
theorem associatedFixedMap_injective :
    Injective (associatedFixedMap (G := G) (H := H) (E := E)) := by
  intro e e' h
  obtain ⟨k, hk1, hk2⟩ := BalancedProduct.mk_eq_mk_iff.1 h
  induction k using QuotientGroup.induction_on with | H n =>
  rw [normalizerQuotient_smul_mk, one_mul, QuotientGroup.eq] at hk1
  have hn : (n : NormalizerQuotient H) = 1 := by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    simpa using hk1
  rw [hn, one_smul] at hk2
  exact hk2.symm

/-- With a free action of `N(H)/H` on `E`, the stabilizer of `[gH, e]` in `G` is `g H g⁻¹`. -/
theorem stabilizer_balancedProduct_mk
    (hfree : ∀ (k : NormalizerQuotient H) (e : E), k • e = e → k = 1) (g : G) (e : E) :
    stabilizer G (BalancedProduct.mk (NormalizerQuotient H) (g : G ⧸ H) e) =
      H.map (MulAut.conj g).toMonoidHom := by
  ext g'
  rw [mem_stabilizer_iff, smul_balancedProduct_mk, mem_map_conj_iff]
  constructor
  · intro h
    obtain ⟨k, hk1, hk2⟩ := BalancedProduct.mk_eq_mk_iff.1 h
    rw [hfree k e hk2, one_smul, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
      at hk1
    simpa [mul_assoc] using hk1
  · intro h
    congr 1
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
    simpa [mul_assoc] using H.inv_mem h

/-- With a free action of `N(H)/H` on `E`, all orbits of `(G/H) ×_K E` have type `G/H`. -/
theorem isOrbitOfType_balancedProduct
    (hfree : ∀ (k : NormalizerQuotient H) (e : E), k • e = e → k = 1)
    (y : BalancedProduct (NormalizerQuotient H) (G ⧸ H) E) : IsOrbitOfType (orbit G y) H := by
  induction y using Quotient.inductionOn with | h p =>
  obtain ⟨q, e⟩ := p
  induction q using QuotientGroup.induction_on with | H g =>
  exact ⟨_, rfl, g, stabilizer_balancedProduct_mk hfree g e⟩

omit [MulAction (NormalizerQuotient H) E] in
theorem isOrbitOfType_coset (x : G ⧸ H) : IsOrbitOfType (orbit G x) H := by
  induction x using QuotientGroup.induction_on with | H g =>
  refine ⟨_, rfl, g, ?_⟩
  ext g'
  rw [mem_stabilizer_iff, mem_map_conj_iff, MulAction.Quotient.smul_coe, smul_eq_mul,
    QuotientGroup.eq]
  constructor
  · intro h
    simpa [mul_assoc] using H.inv_mem h
  · intro h
    simpa [mul_assoc] using H.inv_mem h

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- With a free action of `N(H)/H` on `E`, every point of `(G/H) ×_K E` fixed by `H` is of the
form `[eH, e]` (for `G` compact and `H` closed). -/
theorem exists_associatedFixedMap_eq [CompactSpace G] (hH : IsClosed (H : Set G))
    (hfree : ∀ (k : NormalizerQuotient H) (e : E), k • e = e → k = 1)
    {y : BalancedProduct (NormalizerQuotient H) (G ⧸ H) E}
    (hy : y ∈ fixedSubMulAction H (BalancedProduct (NormalizerQuotient H) (G ⧸ H) E)) :
    ∃ e, associatedFixedMap e = y := by
  have : IsClosed (H : Set G) := hH
  induction y using Quotient.inductionOn with | h p =>
  obtain ⟨q, e⟩ := p
  induction q using QuotientGroup.induction_on with | H g =>
  have hq : (g : G ⧸ H) ∈ fixedSubMulAction H (G ⧸ H) := fun h hh => by
    have := hy h hh
    rw [smul_balancedProduct_mk] at this
    obtain ⟨k, hk1, hk2⟩ := BalancedProduct.mk_eq_mk_iff.1 this
    rw [hfree k e hk2, one_smul] at hk1
    exact hk1.symm
  have h1 : ((1 : G) : G ⧸ H) ∈ fixedSubMulAction H (G ⧸ H) := fun h hh =>
    (smul_one_coe_eq_iff h).2 hh
  have hgN : g ∈ Subgroup.normalizer (H : Set G) :=
    mem_normalizer_of_smul_mem isOrbitOfType_coset h1 (by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact hq)
  let n : Subgroup.normalizer (H : Set G) := ⟨g, hgN⟩
  refine ⟨(n : NormalizerQuotient H) • e, BalancedProduct.mk_eq_mk_iff.2 ⟨n, ?_, rfl⟩⟩
  rw [normalizerQuotient_smul_mk]
  simp [n]

section Topology

variable [TopologicalSpace E] [ContinuousSMul (NormalizerQuotient H) E]

/-- `G` acts continuously on `(G/H) ×_K E`. -/
theorem continuousSMul_balancedProduct :
    ContinuousSMul G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) E) := by
  refine ⟨?_⟩
  have hq : IsOpenQuotientMap (Prod.map (id : G → G)
      (Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × E)))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_balancedProduct_mk
  rw [hq.isQuotientMap.continuous_iff]
  show Continuous fun p : G × ((G ⧸ H) × E) =>
    (Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × E)) (p.1 • p.2.1, p.2.2))
  exact continuous_quotient_mk'.comp
    ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

/-- For compact `G`, closed `H` and Hausdorff `E`, `(G/H) ×_K E` is Hausdorff. -/
theorem t2Space_balancedProduct [CompactSpace G] (hH : IsClosed (H : Set G)) [T2Space E] :
    T2Space (BalancedProduct (NormalizerQuotient H) (G ⧸ H) E) := by
  have : IsClosed (H : Set G) := hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  exact t2Space_orbitRel_quotient

omit [IsTopologicalGroup G] [ContinuousSMul (NormalizerQuotient H) E] in
theorem continuous_associatedFixedMap :
    Continuous (associatedFixedMap (G := G) (H := H) (E := E)) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- **The fixed point set of an associated bundle.** For compact `G`, closed `H`, and a compact
Hausdorff space `E` with a free action of `K = N(H)/H`, the map `e ↦ [eH, e]` is a homeomorphism of
`E` onto the fixed point set of `H` in `(G/H) ×_K E`. -/
def associatedFixedHomeomorph [CompactSpace G] (hH : IsClosed (H : Set G)) [CompactSpace E]
    [T2Space E] (hfree : ∀ (k : NormalizerQuotient H) (e : E), k • e = e → k = 1) :
    E ≃ₜ fixedSubMulAction H (BalancedProduct (NormalizerQuotient H) (G ⧸ H) E) :=
  haveI := t2Space_balancedProduct (E := E) hH
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun e => ⟨associatedFixedMap e, associatedFixedMap_mem e⟩)
      ⟨fun _ _ h => associatedFixedMap_injective (congrArg Subtype.val h), fun y =>
        let ⟨e, he⟩ := exists_associatedFixedMap_eq hH hfree y.2
        ⟨e, Subtype.ext he⟩⟩)
    (continuous_associatedFixedMap.subtype_mk _)

theorem associatedFixedHomeomorph_apply [CompactSpace G] (hH : IsClosed (H : Set G))
    [CompactSpace E] [T2Space E] (hfree : ∀ (k : NormalizerQuotient H) (e : E), k • e = e → k = 1)
    (e : E) : (associatedFixedHomeomorph hH hfree e : BalancedProduct _ (G ⧸ H) E) =
      associatedFixedMap e :=
  rfl

end Topology

end Associated

section LieGroupAssociated

attribute [local instance] balancedProductSMulLeft

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompletelyRegularSpace X] [T2Space X] {H : Subgroup G} {n : ℕ}
  {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [MulAction (NormalizerQuotient H) P] [ContinuousSMul (NormalizerQuotient H) P]

include I

/-- **Equivariant extension into `(G/H) ×_K P`, Euclidean neighborhood retract form.** Let `G` be
a compact Lie group, `H` a closed subgroup, `K = N(H)/H`, and `P` a compact Hausdorff space with a
free action of `K` which is an `(n - 1)`-connected Euclidean neighborhood retract. Let `X` be a
completely regular Hausdorff `G`-space all of whose orbits have type `G/H`, with `X/G` paracompact
and `dim X/G ≤ n`. Then every function continuous and equivariant on a closed invariant `A ⊆ X`
agrees on `A` with an equivariant map `X → (G/H) ×_K P`. -/
theorem exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract
    (hH : IsClosed (H : Set G)) (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1)
    (hPr : IsEuclideanNeighborhoodRetract P)
    (hP : TopologicalSpace.IsConnBelow n P) (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    [ParacompactSpace (orbitRel.Quotient G X)] (hdim : HasCoveringDimLE (orbitRel.Quotient G X) n)
    {A : Set X} (hA : IsClosed A) (hAG : ∀ (g : G), ∀ a ∈ A, g • a ∈ A)
    (f : X → BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) (hfc : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ a ∈ A, f (g • a) = g • f a) :
    ∃ F : C(X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) P),
      (∀ (g : G) (x : X), F (g • x) = g • F x) ∧ EqOn F f A := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := continuousSMul_balancedProduct (G := G) (H := H) (E := P)
  let e' := associatedFixedHomeomorph hH hfree (E := P)
  have : CompactSpace (fixedSubMulAction H (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)) :=
    e'.compactSpace
  exact exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract I hX hdim
    (hPr.of_homeomorph e') ((TopologicalSpace.IsConnBelow.homeomorph_iff e' n).1 hP)
    hA hAG f hfc hfG

/-- **Equivariant extension into `(G/H) ×_K P`.** Let `G` be a compact Lie group, `H` a closed
subgroup, `K = N(H)/H`, and `P` a compact Hausdorff space with a free action of `K`, homeomorphic
to the realization of a simplicial complex on a finite vertex type and `(n - 1)`-connected. Let
`X` be a completely regular Hausdorff `G`-space all of whose orbits have type `G/H`, with `X/G`
paracompact and `dim X/G ≤ n`. Then every function continuous and equivariant on a closed
invariant `A ⊆ X` agrees on `A` with an equivariant map `X → (G/H) ×_K P`. -/
theorem exists_equivariant_extension_balancedProduct (hH : IsClosed (H : Set G))
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1) {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ P)
    (hP : TopologicalSpace.IsConnBelow n P) (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    [ParacompactSpace (orbitRel.Quotient G X)] (hdim : HasCoveringDimLE (orbitRel.Quotient G X) n)
    {A : Set X} (hA : IsClosed A) (hAG : ∀ (g : G), ∀ a ∈ A, g • a ∈ A)
    (f : X → BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) (hfc : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ a ∈ A, f (g • a) = g • f a) :
    ∃ F : C(X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) P),
      (∀ (g : G) (x : X), F (g • x) = g • F x) ∧ EqOn F f A :=
  have : Nonempty P := hP.1
  exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract I hH hfree
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization L e) hP hX hdim hA hAG f hfc hfG

/-- **Theorem II.9.3 for equivariant maps on paracompact spaces, Euclidean neighborhood retract
form.** The form of
`TopComb.exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract` for a
paracompact Hausdorff `G`-space `X` and an equivariant map on a closed invariant subspace. -/
theorem exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract
    (hH : IsClosed (H : Set G)) (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1)
    (hPr : IsEuclideanNeighborhoodRetract P)
    (hP : TopologicalSpace.IsConnBelow n P) {X' : Type*} [TopologicalSpace X'] [ParacompactSpace X']
    [T2Space X'] [MulAction G X'] [ContinuousSMul G X'] (hX : ∀ x : X', IsOrbitOfType (orbit G x) H)
    (hdim : HasCoveringDimLE (orbitRel.Quotient G X') n) (A : SubMulAction G X')
    (hA : IsClosed (A : Set X'))
    (φ : EquivariantMap G A (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)) :
    ∃ ψ : EquivariantMap G X' (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P),
      ∀ a : A, ψ a = φ a := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ParacompactSpace (orbitRel.Quotient G X') := paracompactSpace_orbitRel_quotient
  obtain ⟨p₀⟩ := hP.1
  let f : X' → BalancedProduct (NormalizerQuotient H) (G ⧸ H) P := fun x =>
    if h : x ∈ A then φ ⟨x, h⟩ else associatedFixedMap p₀
  have hf : ∀ a : A, f a = φ a := fun a => by simp only [f, a.2, ↓reduceDIte]
  have hfc : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (A : Set X').domRestrict f = φ := funext hf
    rw [this]
    exact φ.continuous
  obtain ⟨F, hFG, hFA⟩ :=
    exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract I hH hfree hPr
      hP hX hdim hA (fun g a ha => A.smul_mem g ha) f hfc fun g a ha => by
        rw [hf ⟨g • a, A.smul_mem g ha⟩, hf ⟨a, ha⟩]
        exact φ.map_smul' g ⟨a, ha⟩
  exact ⟨⟨F, hFG⟩, fun a => (hFA a.2).trans (hf a)⟩

/-- **Theorem II.9.3 for equivariant maps on paracompact spaces.** The form of
`TopComb.exists_equivariant_extension_balancedProduct` for a paracompact Hausdorff `G`-space `X`
and an equivariant map on a closed invariant subspace. -/
theorem exists_equivariantMap_extension_balancedProduct (hH : IsClosed (H : Set G))
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1) {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ P)
    (hP : TopologicalSpace.IsConnBelow n P) {X' : Type*} [TopologicalSpace X'] [ParacompactSpace X']
    [T2Space X'] [MulAction G X'] [ContinuousSMul G X'] (hX : ∀ x : X', IsOrbitOfType (orbit G x) H)
    (hdim : HasCoveringDimLE (orbitRel.Quotient G X') n) (A : SubMulAction G X')
    (hA : IsClosed (A : Set X'))
    (φ : EquivariantMap G A (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)) :
    ∃ ψ : EquivariantMap G X' (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P),
      ∀ a : A, ψ a = φ a :=
  have : Nonempty P := hP.1
  exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract I hH hfree
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization L e) hP hX hdim A hA φ

end LieGroupAssociated

end TopComb
