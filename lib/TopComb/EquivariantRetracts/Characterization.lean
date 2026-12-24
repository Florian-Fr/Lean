module

public import TopComb.EquivariantRetracts.Extension
public import TopComb.TransformationGroups.OrbitTypeSets
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Jaworowski's characterization of `G`-ENRs, and orbit spaces of `G`-ENRs

T. tom Dieck, *Transformation Groups*, Section II.8, p. 159. Let `G` be a compact Lie group.

* `TopComb.isGENR_iff`: **Jaworowski's theorem**: a separable metrizable finite-dimensional
  `G`-space `X` is a `G`-ENR if and only if it is locally compact, has finitely many orbit types,
  and `X^H` is a Euclidean neighborhood retract for every isotropy group `H`. The proof goes
  through equivariant contractions to orbits: `TopComb.isGENR_of_isLocallyOrbitContractible`.
* `TopComb.IsGENR.isENR_orbitSpace`: the orbit space of a `G`-ENR is a Euclidean neighborhood
  retract.
* `TopComb.IsGENR.pointsOfType`: the subspace `X_(H)` of points of orbit type `G/H` of a `G`-ENR is
  a `G`-ENR; `TopComb.IsGENR.of_isClosed_of_forall_le`: so is a closed invariant subspace which
  contains, with a point `x`, every point `y` with `G_x ≤ G_y`.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace unitInterval

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]

section Contractible

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- The points of a contracting neighbourhood `W` whose path stays in an open set `V` contain a
neighbourhood of every point of the orbit in `V`. -/
private theorem exists_isOpen_path_subset {y : Y} {W V : Set Y} {h : Y × I → Y} (hW : IsOpen W)
    (hy : y ∈ W) (hc : ContinuousOn h (W ×ˢ univ)) (hV : IsOpen V) (hyV : y ∈ V)
    (hh : ∀ t, h (y, t) = y) :
    ∃ W', IsOpen W' ∧ y ∈ W' ∧ W' ⊆ W ∧ ∀ w ∈ W', ∀ t, h (w, t) ∈ V := by
  have hO : IsOpen ((W ×ˢ univ) ∩ h ⁻¹' V) := hc.isOpen_inter_preimage (hW.prod isOpen_univ) hV
  have h1 : ∀ᶠ w in 𝓝 y, ∀ t ∈ (univ : Set I), (w, t) ∈ (W ×ˢ univ) ∩ h ⁻¹' V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦
      hO.mem_nhds ⟨⟨hy, mem_univ t⟩, by rw [mem_preimage, hh]; exact hyV⟩
  obtain ⟨W', hW', hWo, hyW⟩ := mem_nhds_iff.1 h1
  exact ⟨W', hWo, hyW, fun w hw ↦ (hW' hw 0 (mem_univ _)).1.1,
    fun w hw t ↦ (hW' hw t (mem_univ t)).2⟩

/-- **Fixed point sets are locally contractible.** Let the compact Lie group `G` act on the
Hausdorff space `Y`, which contracts locally to its orbits. Then `Y^K` is locally contractible for
every subgroup `K` of `G`. -/
theorem IsLocallyOrbitContractible.locallyContractibleSpace_fixedPoints [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [T2Space Y] [ContinuousSMul G Y]
    (hY : IsLocallyOrbitContractible G Y) (K : Subgroup G) :
    LocallyContractibleSpace (fixedSubMulAction K Y) := by
  have := hG.isTopologicalGroup
  intro y V hV
  obtain ⟨V₀, hV₀, hV₀V⟩ := mem_nhds_subtype _ _ _ |>.1 hV
  obtain ⟨V₁, hV₁V, hV₁, hyV₁⟩ := mem_nhds_iff.1 hV₀
  obtain ⟨W, h, hW, -, hyW, hc, -, h0, h1, hfix, hhG⟩ := hY y univ isOpen_univ
    (fun _ _ _ ↦ mem_univ _) (mem_univ _)
  -- the fixed point set of the orbit is locally contractible
  have : ContinuousSMul G (orbit G (y : Y)) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have : Nonempty (orbit G (y : Y)) := ⟨⟨y, mem_orbit_self _⟩⟩
  have hOrb : IsGENR G (orbit G (y : Y)) :=
    Or.inr (isOrthogonalNeighborhoodRetract_of_isPretransitive hG)
  have hL := (hOrb.fixedPoints K).isENR.locallyContractibleSpace
  let y' : fixedSubMulAction K (orbit G (y : Y)) :=
    ⟨⟨y, mem_orbit_self _⟩, fun k hk ↦ Subtype.ext (y.2 k hk)⟩
  let j : fixedSubMulAction K (orbit G (y : Y)) → Y := fun z ↦ z.1.1
  have hj : Continuous j := by fun_prop
  obtain ⟨Z, hZV, hZ, hZn⟩ := hL y' (j ⁻¹' V₁) (hj.continuousAt.preimage_mem_nhds
    (hV₁.mem_nhds hyV₁))
  have hje : IsInducing j := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  obtain ⟨V₂, hV₂, hV₂Z⟩ : ∃ V₂ ∈ 𝓝 (y : Y), j ⁻¹' V₂ ⊆ Z := by
    rw [hje.nhds_eq_comap] at hZ
    exact Filter.mem_comap.1 hZ
  obtain ⟨V₃, hV₃V, hV₃, hyV₃⟩ := mem_nhds_iff.1 (Filter.inter_mem hV₂ (hV₁.mem_nhds hyV₁))
  obtain ⟨W', hW', hyW', hW'W, hW'V⟩ := exists_isOpen_path_subset hW hyW hc hV₃ hyV₃
    (hfix y (mem_orbit_self _))
  have hKf : ∀ w ∈ W', (∀ k ∈ K, k • w = w) → ∀ t, h (w, t) ∈ fixedSubMulAction K Y :=
    fun w hw hwK t k hk ↦ by rw [← hhG k w (hW'W hw) t, hwK k hk]
  have hmem : ∀ w : (Subtype.val ⁻¹' W' : Set (fixedSubMulAction K Y)), ∀ t,
      ∃ hz : h (w.1.1, t) ∈ fixedSubMulAction K Y, (⟨_, hz⟩ : fixedSubMulAction K Y) ∈ V :=
    fun w t ↦ ⟨hKf _ w.2 w.1.2 t, hV₀V (hV₁V (hV₃V (hW'V _ w.2 t)).2)⟩
  have hhc : Continuous fun p : (Subtype.val ⁻¹' W' : Set (fixedSubMulAction K Y)) × I ↦
      h (p.1.1.1, p.2) :=
    hc.comp_continuous (by fun_prop) fun p ↦ ⟨hW'W p.1.2, mem_univ _⟩
  have hsub : (Subtype.val ⁻¹' W' : Set (fixedSubMulAction K Y)) ⊆ V := fun w hw ↦ by
    obtain ⟨h2, h3⟩ := hmem ⟨w, hw⟩ 0
    convert h3
    exact (h0 _ (hW'W hw)).symm
  refine ⟨Subtype.val ⁻¹' W', hsub, (hW'.preimage continuous_subtype_val).mem_nhds hyW', ?_⟩
  -- the end of the contraction factors through `Z`
  have hend : ∀ w : (Subtype.val ⁻¹' W' : Set (fixedSubMulAction K Y)),
      ∃ hz : h (w.1.1, 1) ∈ orbit G (y : Y),
        (⟨⟨_, hz⟩, fun k hk ↦ Subtype.ext ((hmem w 1).choose k hk)⟩ :
          fixedSubMulAction K (orbit G (y : Y))) ∈ Z :=
    fun w ↦ ⟨h1 _ (hW'W w.2), hV₂Z (hV₃V (hW'V _ w.2 1)).1⟩
  let a : C((Subtype.val ⁻¹' W' : Set (fixedSubMulAction K Y)), Z) :=
    ⟨fun w ↦ ⟨⟨⟨_, (hend w).choose⟩, _⟩, (hend w).choose_spec⟩,
      (((hhc.comp (Continuous.prodMk continuous_id continuous_const)).subtype_mk _).subtype_mk
        _).subtype_mk _⟩
  let b : C(j ⁻¹' V₁, V) :=
    ⟨fun z ↦ ⟨⟨j z, fun k hk ↦ congrArg Subtype.val (z.1.2 k hk)⟩, hV₀V (hV₁V z.2)⟩,
      ((hj.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hn := (hZn.comp_left a).comp_right b
  obtain ⟨c, hc'⟩ := hn
  refine ⟨c, ContinuousMap.Homotopic.trans ⟨⟨⟨fun p ↦ ⟨⟨h (p.2.1.1, p.1), (hmem p.2 p.1).choose⟩,
    (hmem p.2 p.1).choose_spec⟩, ?_⟩, fun w ↦ ?_, fun w ↦ ?_⟩⟩ hc'⟩
  · exact ((hhc.comp continuous_swap).subtype_mk _).subtype_mk _
  · exact Subtype.ext (Subtype.ext (h0 _ (hW'W w.2)))
  · rfl

/-- **The orbit space is locally contractible** if `Y` contracts locally to its orbits. -/
theorem IsLocallyOrbitContractible.locallyContractibleSpace_orbitSpace [ContinuousSMul G Y]
    (hY : IsLocallyOrbitContractible G Y) :
    LocallyContractibleSpace (orbitRel.Quotient G Y) := by
  intro q V hV
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G Y)) :=
    MulAction.isOpenQuotientMap_quotientMk
  obtain ⟨V₁, hV₁V, hV₁, hyV₁⟩ := mem_nhds_iff.1 hV
  obtain ⟨W, h, hW, hWG, hyW, hc, hO, h0, h1, -, hhG⟩ := hY y (Quotient.mk (orbitRel G Y) ⁻¹' V₁)
    (hV₁.preimage hq.continuous)
    (fun g z hz ↦ by rwa [mem_preimage, quotient_mk_orbitRel_smul]) hyV₁
  have hsat : Quotient.mk (orbitRel G Y) ⁻¹' (Quotient.mk (orbitRel G Y) '' W) = W := by
    refine Subset.antisymm (fun z hz ↦ ?_) (subset_preimage_image _ _)
    obtain ⟨w, hw, hwz⟩ := hz
    obtain ⟨g, hg⟩ : ∃ g : G, g • z = w := Quotient.exact hwz
    simpa [← hg] using hWG g⁻¹ _ hw
  let W' : Set (orbitRel.Quotient G Y) := Quotient.mk (orbitRel G Y) '' W
  have hW' : IsOpen W' := hq.isOpenMap _ hW
  have hWV : W' ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    have := hO w hw 0
    rw [h0 w hw] at this
    exact hV₁V this
  -- the induced homotopy
  let φ : C((Quotient.mk (orbitRel G Y) ⁻¹' W') × I, W' × I) :=
    ⟨fun p ↦ ((⟨Quotient.mk (orbitRel G Y) p.1, p.1.2⟩ : W'), p.2),
      ((hq.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd⟩
  have hq' : IsOpenQuotientMap φ :=
    IsOpenQuotientMap.prodMap (g := (id : I → I))
      ⟨fun ⟨q, hq''⟩ ↦ by
        obtain ⟨w, hw, rfl⟩ := hq''
        exact ⟨⟨w, w, hw, rfl⟩, rfl⟩, hq.continuous.restrictPreimage,
        hq.isOpenMap.restrictPreimage W'⟩ .id
  have hmW : ∀ w : (Quotient.mk (orbitRel G Y) ⁻¹' W'), (w : Y) ∈ W := fun w ↦ hsat ▸ w.2
  let H₀ : (Quotient.mk (orbitRel G Y) ⁻¹' W') × I → V :=
    fun p ↦ ⟨Quotient.mk (orbitRel G Y) (h (p.1, p.2)), hV₁V (hO _ (hmW p.1) p.2)⟩
  have hH₀ : Continuous H₀ := (hq.continuous.comp (hc.comp_continuous (by fun_prop)
    fun p ↦ ⟨hmW p.1, mem_univ _⟩)).subtype_mk _
  have hH₀f : ∀ p p' : (Quotient.mk (orbitRel G Y) ⁻¹' W') × I,
      (((⟨Quotient.mk (orbitRel G Y) p.1, p.1.2⟩ : W'), p.2) =
        ((⟨Quotient.mk (orbitRel G Y) p'.1, p'.1.2⟩ : W'), p'.2)) → H₀ p = H₀ p' := by
    rintro ⟨w, t⟩ ⟨w', t'⟩ hww
    obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 hww
    obtain ⟨g, hg⟩ : ∃ g : G, g • (w' : Y) = w := Quotient.exact (congrArg Subtype.val h2)
    refine Subtype.ext ?_
    change Quotient.mk (orbitRel G Y) (h (w, t)) = Quotient.mk (orbitRel G Y) (h (w', t))
    rw [← hg, hhG g _ (hmW w') t, quotient_mk_orbitRel_smul]
  let H : C(W' × I, V) := hq'.isQuotientMap.lift ⟨H₀, hH₀⟩ fun p p' hpp ↦ hH₀f p p' hpp
  have hH : ∀ (w : Y) (hw : w ∈ W) (t : I), H (⟨_, w, hw, rfl⟩, t) =
      ⟨Quotient.mk (orbitRel G Y) (h (w, t)), hV₁V (hO _ hw t)⟩ := fun w hw t ↦
    DFunLike.congr_fun (hq'.isQuotientMap.lift_comp ⟨H₀, hH₀⟩ fun p p' hpp ↦ hH₀f p p' hpp)
      ((⟨w, w, hw, rfl⟩ : (Quotient.mk (orbitRel G Y) ⁻¹' W')), t)
  refine ⟨W', hWV, hW'.mem_nhds ⟨y, hyW, rfl⟩, ⟨_, hWV ⟨y, hyW, rfl⟩⟩,
    ⟨⟨H.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩⟩⟩
  · rintro ⟨_, w, hw, rfl⟩
    refine (hH w hw 0).trans (Subtype.ext ?_)
    exact congrArg (Quotient.mk (orbitRel G Y)) (h0 w hw)
  · rintro ⟨_, w, hw, rfl⟩
    refine (hH w hw 1).trans (Subtype.ext ?_)
    exact Quotient.sound (h1 w hw)

end Contractible

section Lie

variable [CompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- **`G`-ENRs and contractions to orbits.** Let `G` be a compact Lie group. A `G`-space is a
`G`-ENR if it is separable, metrizable, locally compact and finite-dimensional, has finitely many
orbit types, and contracts locally to its orbits. For the converse see
`TopComb.IsGENR.isLocallyOrbitContractible`. -/
theorem isGENR_of_isLocallyOrbitContractible (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MetrizableSpace X] [SeparableSpace X] [LocallyCompactSpace X] [ContinuousSMul G X] {n : ℕ}
    (hdim : HasCoveringDimLE X n) (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hX : IsLocallyOrbitContractible G X) : IsGENR G X := by
  classical
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact Or.inl hE
  have := hG.isTopologicalGroup
  obtain ⟨m, ρ, e, hρ, he, heG⟩ : ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (e : X → EuclideanSpace ℝ (Fin m)), Continuous ρ ∧ IsClosedEmbedding e ∧
        ∀ (g : G) (x : X), e (g • x) = orthogonalOp ρ g (e x) := by
    obtain ⟨-, d, cs, hlie⟩ := hG
    have : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (⊤ : ℕ∞) G := hlie
    exact exists_isClosedEmbedding_orthogonal_of_lieGroup
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) hdim hfin
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hAi : ∀ g : G, ∀ v ∈ range e, g • v ∈ range e := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, heG g x⟩
  let E : X ≃ₜ range e := he.isEmbedding.toHomeomorph
  have hE : ∀ x, ((E x : range e) : EuclideanSpace ℝ (Fin m)) = e x := fun x ↦ rfl
  have hfix : ∀ K : Subgroup G, IsENR (fixedSubMulAction K X) := fun K ↦ by
    have hcl : IsClosed (fixedSubMulAction K X : Set X) := by
      have : (fixedSubMulAction K X : Set X) = ⋂ k ∈ K, {x | k • x = x} := by
        ext x
        simp [mem_fixedSubMulAction]
      rw [this]
      exact isClosed_biInter fun k _ ↦ isClosed_eq (continuous_const_smul k) continuous_id
    have : SecondCountableTopology X := by
      let _ := metrizableSpaceMetric X
      exact UniformSpace.secondCountable_of_separable X
    have : SeparableSpace (fixedSubMulAction K X) :=
      (inferInstance : SeparableSpace (fixedSubMulAction K X : Set X))
    exact isENR_iff.2 ⟨IsEmbedding.subtypeVal.metrizableSpace, this,
      hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace,
      ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hdim⟩,
      hX.locallyContractibleSpace_fixedPoints hG K⟩
  obtain ⟨U, hU, hAU, hUG, F, hFG, hFA⟩ := exists_equivariant_extension_near hG
    (hasCoveringDimLE_euclideanSpace m) (finite_range_orbitTypeOf_orthogonalMulAction ρ hG hρ)
    he.isClosed_range hAi (fun v _ ↦ hfix _) (E.symm : C(range e, X)) (fun g a ↦ by
      refine E.injective (Subtype.ext ?_)
      change ((E (E.symm _) : range e) : EuclideanSpace ℝ (Fin m)) = e (g • E.symm a)
      rw [E.apply_symm_apply, heG, ← hE, E.apply_symm_apply]
      rfl)
  have hF : ∀ v (hv : v ∈ U), (if hv : v ∈ U then F ⟨v, hv⟩ else x₀) = F ⟨v, hv⟩ :=
    fun v hv ↦ dite_eq_left hv
  refine Or.inr ⟨m, ρ, e, U, fun v ↦ if hv : v ∈ U then F ⟨v, hv⟩ else x₀, hρ, he.isEmbedding, heG,
    hU, hAU, hUG, ?_, fun x ↦ ?_, fun g v hv ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    exact funext fun v ↦ hF v v.2
  · refine (hF _ (hAU (mem_range_self x))).trans ((hFA ⟨e x, mem_range_self x⟩).trans ?_)
    exact E.symm_apply_apply x
  · exact (hF _ (hUG g v hv)).trans ((hFG g ⟨v, hv⟩).trans (congrArg (g • ·) (hF v hv).symm))

/-- **Jaworowski's theorem** (T. tom Dieck, *Transformation Groups*, II (8.10), p. 159). Let `G` be
a compact Lie group. A `G`-space `X` is a `G`-ENR if and only if it is separable, metrizable,
finite-dimensional and locally compact, has finitely many orbit types, and the fixed point set
`X^H` is a Euclidean neighborhood retract for every isotropy group `H` of `X`. -/
theorem isGENR_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ContinuousSMul G X] :
    IsGENR G X ↔ MetrizableSpace X ∧ SeparableSpace X ∧ (∃ n, HasCoveringDimLE X n) ∧
      LocallyCompactSpace X ∧ (range (orbitTypeOf G : X → OrbitType G)).Finite ∧
      ∀ x : X, IsENR (fixedSubMulAction (stabilizer G x) X) := by
  refine ⟨fun h ↦ ⟨h.isENR.metrizableSpace, h.isENR.separableSpace, h.isENR.exists_hasCoveringDimLE,
    h.isENR.locallyCompactSpace, h.finite_range_orbitTypeOf hG, fun x ↦ (h.fixedPoints _).isENR⟩,
    ?_⟩
  rintro ⟨_, _, ⟨n, hn⟩, _, hfin, hX⟩
  exact isGENR_of_isLocallyOrbitContractible hG hn hfin
    (isLocallyOrbitContractible_of_fixedPoints hG hn hfin hX)

namespace IsGENR

/-- A `G`-ENR contracts locally to its orbits. -/
theorem isLocallyOrbitContractible (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) : IsLocallyOrbitContractible G X := by
  have := h.continuousSMul
  obtain ⟨_, _, ⟨n, hn⟩, _, hfin, hX⟩ := (isGENR_iff hG).1 h
  exact isLocallyOrbitContractible_of_fixedPoints hG hn hfin hX

/-- **Orbit spaces of `G`-ENRs** (T. tom Dieck, *Transformation Groups*, II (8.9), p. 159). If `X`
is a `G`-ENR for a compact Lie group `G`, then `X/G` is a Euclidean neighborhood retract. -/
theorem isENR_orbitSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) :
    IsENR (orbitRel.Quotient G X) := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := h.isENR.separableSpace
  have := h.isENR.locallyCompactSpace
  obtain ⟨n, hn⟩ := h.isENR.exists_hasCoveringDimLE
  obtain ⟨h1, h2⟩ := metrizableSpace_separableSpace_orbitRel_quotient (G := G) (X := X)
  exact isENR_iff.2 ⟨h1, h2, locallyCompactSpace_iff_orbitRel_quotient.1 inferInstance,
    ⟨n, hasCoveringDimLE_orbitRel_quotient hG (h.finite_range_orbitTypeOf hG).countable hn⟩,
    (h.isLocallyOrbitContractible hG).locallyContractibleSpace_orbitSpace⟩

/-- **Closed families of orbit types.** Let `S` be a closed invariant subspace of a `G`-ENR `X`
which contains, with a point `x`, every point `y` with `G_x ≤ G_y`. Then `S` is a `G`-ENR. -/
theorem of_isClosed_of_forall_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (S : SubMulAction G X) (hS : IsClosed (S : Set X))
    (hle : ∀ x ∈ S, ∀ y : X, stabilizer G x ≤ stabilizer G y → y ∈ S) : IsGENR G S := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := h.isENR.separableSpace
  have := h.isENR.locallyCompactSpace
  obtain ⟨n, hn⟩ := h.isENR.exists_hasCoveringDimLE
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  have : ContinuousSMul G S := inferInstance
  refine (isGENR_iff hG).2 ⟨IsEmbedding.subtypeVal.metrizableSpace,
    (inferInstance : SeparableSpace (S : Set X)), ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hn⟩,
    hS.isClosedEmbedding_subtypeVal.locallyCompactSpace,
    (h.finite_range_orbitTypeOf hG).subset ?_, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x).symm⟩
  · refine (h.fixedPoints (stabilizer G x)).isENR.of_homeomorph
      { toFun := fun y ↦ ⟨⟨y, hle x x.2 y fun g hg ↦ y.2 g ?_⟩, fun g hg ↦ Subtype.ext (y.2 g hg)⟩
        invFun := fun y ↦ ⟨y.1.1, fun g hg ↦ congrArg Subtype.val (y.2 g hg)⟩
        left_inv := fun y ↦ rfl
        right_inv := fun y ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    rwa [SubMulAction.stabilizer_of_subMul]

/-- An invariant open subspace of a `G`-ENR is a `G`-ENR. -/
theorem of_isOpen (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (S : SubMulAction G X) (hS : IsOpen (S : Set X)) : IsGENR G S := by
  have := h.continuousSMul
  have hSE := h.isENR.of_isOpen hS
  have : ContinuousSMul G S := inferInstance
  refine (isGENR_iff hG).2 ⟨hSE.metrizableSpace, hSE.separableSpace, hSE.exists_hasCoveringDimLE,
    hSE.locallyCompactSpace, (h.finite_range_orbitTypeOf hG).subset ?_, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x).symm⟩
  · refine ((h.fixedPoints (stabilizer G x)).isENR.of_isOpen
      (hS.preimage continuous_subtype_val)).of_homeomorph
      { toFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, fun g hg ↦ Subtype.ext (y.1.2 g hg)⟩
        invFun := fun y ↦ ⟨⟨y.1.1, fun g hg ↦ congrArg Subtype.val (y.2 g hg)⟩, y.1.2⟩
        left_inv := fun y ↦ rfl
        right_inv := fun y ↦ rfl
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

/-- The closed subspace of points of orbit type at most `G/H` of a `G`-ENR is a `G`-ENR. -/
theorem pointsOfTypeLE (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X)
    (H : Subgroup G) :
    IsGENR G (⟨pointsOfTypeLE G H, fun g _ ↦ smul_mem_pointsOfTypeLE g⟩ : SubMulAction G X) := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := hG.isTopologicalGroup
  exact h.of_isClosed_of_forall_le hG _ isClosed_pointsOfTypeLE fun x hx y hxy ↦
    le_trans (show OrbitType.mk H ≤ orbitTypeOf G x from hx) (orbitType_mk_mono hxy)

/-- **Points of a given orbit type** (T. tom Dieck, *Transformation Groups*, II (8.11), p. 159). If
`X` is a `G`-ENR, then the subspace `X_(H)` of points of orbit type `G/H` is a `G`-ENR, for every
closed subgroup `H` of `G`. -/
theorem pointsOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsGENR G (⟨pointsOfType G H, fun g _ ↦ smul_mem_pointsOfType g⟩ : SubMulAction G X) := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := hG.isTopologicalGroup
  let S : SubMulAction G X := ⟨TopComb.pointsOfTypeLE G H, fun g _ ↦ smul_mem_pointsOfTypeLE g⟩
  have hTG : ∀ (g : G) (x : S), (x : X) ∉ (pointsOfTypeLT G H : Set X) →
      ((g • x : S) : X) ∉ (pointsOfTypeLT G H : Set X) := fun g x hx hgx ↦ hx (by
    have h2 := smul_mem_pointsOfTypeLT g⁻¹ hgx
    rwa [SubMulAction.val_smul, inv_smul_smul] at h2)
  let T : SubMulAction G S :=
    ⟨{x | (x : X) ∉ (pointsOfTypeLT G H : Set X)}, fun g {x} hx ↦ hTG g x hx⟩
  have hTo : IsOpen (T : Set S) :=
    (isClosed_pointsOfTypeLT hG).isOpen_compl.preimage continuous_subtype_val
  have hS : IsGENR G S := h.pointsOfTypeLE hG H
  have hT : IsGENR G T := hS.of_isOpen hG T hTo
  have hd := pointsOfType_eq_diff (X := X) hH
  have hd' : ∀ y ∈ (TopComb.pointsOfType G H : Set X),
      y ∈ (TopComb.pointsOfTypeLE G H : Set X) ∧ y ∉ (pointsOfTypeLT G H : Set X) :=
    fun y hy ↦ by rwa [hd] at hy
  have hd'' : ∀ y : X, y ∈ (TopComb.pointsOfTypeLE G H : Set X) →
      y ∉ (pointsOfTypeLT G H : Set X) → y ∈ (TopComb.pointsOfType G H : Set X) :=
    fun y h1 h2 ↦ by rw [hd]; exact ⟨h1, h2⟩
  let E : T ≃ₜ (⟨TopComb.pointsOfType G H, fun g _ ↦ smul_mem_pointsOfType g⟩ :
      SubMulAction G X) :=
    { toFun := fun y ↦ ⟨y.1.1, hd'' y.1.1 y.1.2 y.2⟩
      invFun := fun y ↦ ⟨⟨y.1, (hd' y y.2).1⟩, (hd' y y.2).2⟩
      left_inv := fun y ↦ rfl
      right_inv := fun y ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact hT.of_homeomorph E fun g x ↦ rfl

end IsGENR

/-- An orbit `G/H` of a compact Lie group, more generally a compact Hausdorff space with a
transitive action, is a `G`-ENR. -/
theorem isGENR_of_isPretransitive (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [T2Space X]
    [ContinuousSMul G X] [IsPretransitive G X] : IsGENR G X := by
  have := hG.isTopologicalGroup
  rcases isEmpty_or_nonempty X with hE | hE
  · exact Or.inl hE
  · exact Or.inr (isOrthogonalNeighborhoodRetract_of_isPretransitive hG)

end Lie

end TopComb
