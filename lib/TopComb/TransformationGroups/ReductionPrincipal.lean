module

public import TopComb.TransformationGroups.MaximalRankOrbits
public import TopComb.TransformationGroups.LocallySmoothFixed
public import TopComb.TransformationGroups.SliceTheorem

/-!
# Reduction to finite principal isotropy groups

Theorem IV.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), without its last step. Let a compact Lie group `G`
(`TopologicalGroup.IsFiniteDimRealLieGroup G`) act locally smoothly on a Hausdorff space `X` with
`X/G` connected, let `H` be a principal isotropy group and `T` a maximal torus of `H`
(`IsMaximalTorusOf H T`), with normalizer `N = N(T)`.

* `principalFixedComponents G H T X`: the union `X₀^T` of the components of the fixed set `X^T`
  meeting `X_(H)`, an `N`-invariant set;
* `notMaximalRankSet G T X`: the set `D` of points `x` such that `T` is not a maximal torus of any
  isotropy group of a point of `G(x)` (for `x ∈ X^T`: `G_x` has larger rank than `H`);
* `fixedOrbitMap`: the map `φ : X₀^T/N → X/G`, `N(x) ↦ G(x)`;
* `fixedOrbitHomeomorph`: `φ` is a homeomorphism (Theorem IV.5.2). The proof follows the book:
  `φ` is continuous, closed (`X₀^T` is closed and `G` is compact) and onto (its image is closed and
  contains the dense set of principal orbits); it is one-to-one off `D`, since `N` is transitive on
  `(G/K)^T` when `T` is a maximal torus of `K`
  (`IsMaximalTorusOf.exists_mem_mul_mem_normalizer`); and it is one-to-one on `D` by the
  connectedness argument of the book: `X₀^T - D` is dense in `X₀^T`
  (`principalFixedComponents_subset_closure`), and the image in `X/G` of `V - D` is connected for
  small invariant open neighbourhoods `V` of an orbit
  (`exists_isPreconnected_image_diff_notMaximalRankSet`);
* `isPrincipalIsotropy_principalFixedComponents`: `N ∩ H` is a principal isotropy group of `N`
  on `X₀^T`, and `isPrincipalOrbit_of_isPrincipalOrbit`: the points of `X₀^T` on principal
  `G`-orbits lie on principal `N`-orbits;
* `faithfulSMul_quotient_of_isPrincipalIsotropy`: an effective action is effective on its
  principal orbit `G/H` (used in the proof of Corollary IV.5.4).
-/

@[expose] public section

noncomputable section

open Set MulAction Topology TauCeti.Lie Pointwise

open scoped Manifold ContDiff

namespace TopComb

/-! ### Topological preliminaries -/

section Preliminaries

/-- **Locally Euclidean spaces are locally connected.** -/
theorem locallyConnectedSpace_of_forall_exists_homeomorph {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x V hV
  obtain ⟨U, n, hU, hxU, ⟨e⟩⟩ := h x
  have : LocallyConnectedSpace U := e.symm.isQuotientMap.isCoinducing.locallyConnectedSpace
  have hV' : ((↑) : U → X) ⁻¹' V ∈ 𝓝 (⟨x, hxU⟩ : U) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV
  obtain ⟨C, hC, hCc, hCV⟩ := (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) _ _ hV'
  refine ⟨(↑) '' C, hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hC,
    hCc.image _ continuous_subtype_val.continuousOn, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hCV hc

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Locally smooth spaces are locally connected.** -/
theorem IsLocallySmooth.locallyConnectedSpace [T1Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) :
    LocallyConnectedSpace X :=
  locallyConnectedSpace_of_forall_exists_homeomorph (hX.exists_isOpen_homeomorph hG)

variable [IsTopologicalGroup G]

/-- The saturation `G(A)` of a closed set `A` under a compact group is closed. -/
theorem isClosed_univ_smul {A : Set X} (hA : IsClosed A) : IsClosed ((univ : Set G) • A) :=
  hA.smul_left_of_isCompact isCompact_univ

/-- The largest invariant subset of an open set is open, for a compact group. -/
theorem isOpen_setOf_forall_smul_mem {U : Set X} (hU : IsOpen U) :
    IsOpen {x : X | ∀ g : G, g • x ∈ U} := by
  have : {x : X | ∀ g : G, g • x ∈ U} = ((univ : Set G) • Uᶜ)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_univ_smul_iff, not_exists, not_not]
    constructor
    · intro h g
      simpa using h g⁻¹
    · intro h g
      simpa using h g⁻¹
  rw [this]
  exact (isClosed_univ_smul hU.isClosed_compl).isOpen_compl

/-- The image in `X/G` of a closed set is closed, for a compact group. -/
theorem isClosed_image_mk_of_isClosed {A : Set X} (hA : IsClosed A) :
    IsClosed (Quotient.mk (orbitRel G X) '' A) := by
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have : Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' A) =
      (univ : Set G) • A := by
    ext x
    simp only [mem_preimage, mem_image, mem_univ_smul_iff]
    constructor
    · rintro ⟨a, ha, hax⟩
      obtain ⟨g, rfl⟩ := Quotient.exact hax
      exact ⟨g⁻¹, by simpa using ha⟩
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹ • x, hg, quotient_mk_orbitRel_smul _ _⟩
  exact this ▸ isClosed_univ_smul hA

end Preliminaries

/-! ### The union of the components of `X^T` meeting `X_(H)` -/

section Components

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace G] [ContinuousSMul G X]

/-- **The components of `X^T` meeting `X_(H)`.** The union `X₀^T` of the connected components of
the fixed set `X^T` that meet the set `X_(H)` of points of type `G/H`, as an invariant set of the
normalizer `N(T)` (Bredon, *Introduction to Compact Transformation Groups*, p. 191). -/
def principalFixedComponents (H T : Subgroup G) (X : Type*) [MulAction G X] [TopologicalSpace X]
    [ContinuousSMul G X] : SubMulAction (Subgroup.normalizer (T : Set G)) X where
  carrier := {x | x ∈ fixedSubMulAction T X ∧
    (connectedComponentIn (fixedSubMulAction T X : Set X) x ∩ pointsOfType G H).Nonempty}
  smul_mem' n x hx := by
    refine ⟨(fixedSubMulAction T X).smul_mem n hx.1, ?_⟩
    obtain ⟨y, hyC, hyH⟩ := hx.2
    have hsub : (fun z => (n : G) • z) '' connectedComponentIn (fixedSubMulAction T X : Set X) x ⊆
        connectedComponentIn (fixedSubMulAction T X : Set X) (n • x) := by
      refine (isPreconnected_connectedComponentIn.image _
        (continuous_const_smul _).continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx.1, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (fixedSubMulAction T X).smul_mem n (connectedComponentIn_subset _ _ hz)
    exact ⟨(n : G) • y, hsub ⟨y, hyC, rfl⟩, smul_mem_pointsOfType (n : G) hyH⟩

variable {G}

theorem mem_principalFixedComponents {H T : Subgroup G} {x : X} :
    x ∈ principalFixedComponents G H T X ↔ x ∈ fixedSubMulAction T X ∧
      (connectedComponentIn (fixedSubMulAction T X : Set X) x ∩ pointsOfType G H).Nonempty :=
  Iff.rfl

/-- Points of `X^T ∩ X_(H)` lie in `X₀^T`. -/
theorem mem_principalFixedComponents_of_mem {H T : Subgroup G} {x : X}
    (hxT : x ∈ fixedSubMulAction T X) (hxH : x ∈ pointsOfType G H) :
    x ∈ principalFixedComponents G H T X :=
  ⟨hxT, x, mem_connectedComponentIn hxT, hxH⟩

/-- A point of the component of a point of `X₀^T` lies in `X₀^T`. -/
theorem mem_principalFixedComponents_of_mem_connectedComponentIn {H T : Subgroup G} {x y : X}
    (hx : x ∈ principalFixedComponents G H T X)
    (hy : y ∈ connectedComponentIn (fixedSubMulAction T X : Set X) x) :
    y ∈ principalFixedComponents G H T X := by
  refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  rw [← connectedComponentIn_eq hy]
  exact hx.2

variable [CompactSpace G] [T2Space X]

/-- **`X₀^T` is closed.** For a locally smooth action of a compact Lie group, the fixed set `X^T`
of a closed subgroup is closed and locally connected, so a union of its components is closed. -/
theorem isClosed_principalFixedComponents (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (H : Subgroup G) {T : Subgroup G} (hT : IsClosed (T : Set G)) :
    IsClosed (principalFixedComponents G H T X : Set X) := by
  have := hG.isTopologicalGroup
  set F : Set X := (fixedSubMulAction T X : Set X)
  have hF : IsClosed F := isClosed_fixedSubMulAction
  have hNc := Subgroup.isClosed_normalizer hT
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hY := isLocallySmooth_fixedSubMulAction hG hX T hT
  have : LocallyConnectedSpace (fixedSubMulAction T X) :=
    hY.locallyConnectedSpace (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc)
  -- the complement in `F` is open in `F`: it is a union of components, which are open in `F`
  have hopen : ∀ x ∈ F, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      U ∩ F ⊆ connectedComponentIn F x := by
    intro x hx
    have hC : IsOpen (connectedComponent (⟨x, hx⟩ : fixedSubMulAction T X)) :=
      isOpen_connectedComponent
    obtain ⟨U, hU, hUC⟩ := isOpen_induced_iff.1 hC
    refine ⟨U, hU, ?_, ?_⟩
    · have : (⟨x, hx⟩ : fixedSubMulAction T X) ∈ ((↑) : _ → X) ⁻¹' U :=
        hUC ▸ mem_connectedComponent
      exact this
    · rintro y ⟨hyU, hyF⟩
      rw [connectedComponentIn_eq_image hx]
      refine ⟨⟨y, hyF⟩, ?_, rfl⟩
      rw [← hUC]
      exact hyU
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxF : x ∈ F := hF.closure_subset
    (closure_mono (fun y (hy : y ∈ principalFixedComponents G H T X) => hy.1) hx)
  obtain ⟨U, hU, hxU, hUC⟩ := hopen x hxF
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
  have hyC : y ∈ connectedComponentIn F x := hUC ⟨hyU, hy.1⟩
  refine ⟨hxF, ?_⟩
  rw [connectedComponentIn_eq hyC]
  exact hy.2

end Components

/-! ### Isotropy groups along `X^T` -/

section Isotropy

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G X]

/-- **Points of type `G/H` fixed by `T`.** If `T` is a maximal torus of the closed subgroup `H`
and `T` fixes a point `z` of type `G/H`, then `G_z = n H n⁻¹` for some `n` normalizing `T`; in
particular `T` is a maximal torus of `G_z`. -/
theorem exists_mem_normalizer_stabilizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H T : Subgroup G} (hH : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T) {z : X}
    (hzT : z ∈ fixedSubMulAction T X) (hzH : z ∈ pointsOfType G H) :
    ∃ n ∈ Subgroup.normalizer (T : Set G),
      stabilizer G z = H.map (MulAut.conj n).toMonoidHom := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (show OrbitType.mk H = orbitTypeOf G z from hzH.symm)
  have hle : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ H := by
    rintro _ ⟨t, ht, rfl⟩
    have htz : t ∈ H.map (MulAut.conj g).toMonoidHom := hg ▸ hzT t ht
    obtain ⟨h, hh, rfl⟩ := htz
    simpa [mul_assoc] using hh
  obtain ⟨k, hk, hn⟩ := hT.exists_mem_mul_mem_normalizer hG hH hle
  refine ⟨g * k, hn, ?_⟩
  rw [← hg, ← map_conj_map_conj, map_conj_eq_self_of_mem hk]

/-- If `T` is a maximal torus of the closed subgroup `H`, then `T` is a maximal torus of the
isotropy group of every point of `X^T ∩ X_(H)`. -/
theorem isMaximalTorusOf_stabilizer_of_mem_pointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H T : Subgroup G}
    (hH : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T) {z : X}
    (hzT : z ∈ fixedSubMulAction T X) (hzH : z ∈ pointsOfType G H) :
    IsMaximalTorusOf (stabilizer G z) T := by
  have := hG.isTopologicalGroup
  obtain ⟨n, hn, hz⟩ := exists_mem_normalizer_stabilizer_eq hG hH hT hzT hzH
  rw [hz, ← map_conj_eq_of_mem_normalizer hn]
  exact hT.map_conj n

/-- **Orbits of maximal rank meet `X^T` in one `N(T)`-orbit.** If `T` is a maximal torus of `G_x`
for `x ∈ X^T`, then every point of `G(x) ∩ X^T` lies in `N(T)(x)`. -/
theorem exists_normalizer_smul_eq [TopologicalSpace X] [ContinuousSMul G X] [T1Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Subgroup G} {x : X}
    (hx : IsMaximalTorusOf (stabilizer G x) T) {g : G}
    (hgx : g • x ∈ fixedSubMulAction T X) :
    ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G) • x = g • x := by
  have hle : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ stabilizer G x := by
    rintro _ ⟨t, ht, rfl⟩
    have := hgx t ht
    change g⁻¹ * t * g⁻¹⁻¹ ∈ stabilizer G x
    rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, this, inv_smul_smul]
  obtain ⟨k, hk, hn⟩ := hx.exists_mem_mul_mem_normalizer hG
    (isClosed_stabilizer_of_continuousSMul x) hle
  exact ⟨g * k, hn, by rw [mul_smul, mem_stabilizer_iff.1 hk]⟩

variable (G) in
/-- **The orbits of larger rank.** The set `D` of points `x` such that `T` is a maximal torus of
no isotropy group `G_{g x}` of a point of the orbit `G(x)`. For `x ∈ X^T`, this says that `T` is
not a maximal torus of `G_x` (`mem_notMaximalRankSet_iff`); if `T` is a maximal torus of a
principal isotropy group `H`, these are the points whose isotropy groups have larger rank than
`H` (Bredon, *Introduction to Compact Transformation Groups*, p. 191). -/
def notMaximalRankSet (T : Subgroup G) (X : Type*) [MulAction G X] : Set X :=
  {x | ∀ g : G, ¬IsMaximalTorusOf (stabilizer G (g • x)) T}

omit [CompactSpace G] in
/-- `D` is invariant. -/
theorem smul_mem_notMaximalRankSet_iff {T : Subgroup G} (g : G) {x : X} :
    g • x ∈ notMaximalRankSet G T X ↔ x ∈ notMaximalRankSet G T X := by
  constructor
  · intro h g' hg'
    exact h (g' * g⁻¹) (by rwa [mul_smul, inv_smul_smul])
  · intro h g' hg'
    exact h (g' * g) (by rwa [mul_smul])

/-- For `x ∈ X^T`, `x ∉ D` iff `T` is a maximal torus of `G_x`. -/
theorem mem_notMaximalRankSet_iff [TopologicalSpace X] [ContinuousSMul G X] [T1Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Subgroup G} {x : X}
    (hx : x ∈ fixedSubMulAction T X) :
    x ∉ notMaximalRankSet G T X ↔ IsMaximalTorusOf (stabilizer G x) T := by
  have := hG.isTopologicalGroup
  constructor
  · intro h
    simp only [notMaximalRankSet, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨g, hg⟩ := h
    rw [stabilizer_smul_eq_stabilizer_map_conj] at hg
    have h1 := hg.map_conj g⁻¹
    rw [map_conj_map_conj, inv_mul_cancel, map_conj_one] at h1
    have hTx : T ≤ stabilizer G x := fun t ht => hx t ht
    exact h1.of_map_conj hG (isClosed_stabilizer_of_continuousSMul x) hg.isTorus hTx
      (c := g⁻¹) rfl
  · intro h hD
    exact hD 1 (by rwa [one_smul])

omit [CompactSpace G] in
/-- Points of type `G/H` are not in `D`. -/
theorem notMem_notMaximalRankSet_of_mem_pointsOfType [IsTopologicalGroup G] {H T : Subgroup G}
    (hT : IsMaximalTorusOf H T) {z : X}
    (hzH : z ∈ pointsOfType G H) : z ∉ notMaximalRankSet G T X := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (show OrbitType.mk H = orbitTypeOf G z from hzH.symm)
  intro hD
  apply hD g⁻¹
  rw [stabilizer_smul_eq_stabilizer_map_conj, ← hg, map_conj_map_conj, inv_mul_cancel,
    map_conj_one]
  exact hT

omit [CompactSpace G] in
/-- **Maximal rank along `N(T)`-orbit types.** Let `z₁ ∈ X^T` with `T` a maximal torus of `G_{z₁}`,
and let `w ∈ X^T` have `N(T)`-isotropy group conjugate in `N(T)` to that of `z₁`. Then `T` is a
maximal torus of `G_w`: a torus `S` with `T ⊆ S ⊆ G_w` lies in `N(T)`, so a conjugate of `S` by an
element of `N(T)` lies in `G_{z₁}` and contains `T`. -/
theorem isMaximalTorusOf_stabilizer_of_orbitTypeOf_eq [IsTopologicalGroup G]
    {T : Subgroup G} {z₁ w : X} (hz₁ : IsMaximalTorusOf (stabilizer G z₁) T)
    (hw : w ∈ fixedSubMulAction T X)
    (hwz : orbitTypeOf (Subgroup.normalizer (T : Set G)) w =
      orbitTypeOf (Subgroup.normalizer (T : Set G)) z₁) :
    IsMaximalTorusOf (stabilizer G w) T := by
  obtain ⟨m, hm⟩ := orbitType_mk_eq_mk_iff.1 hwz.symm
  refine isMaximalTorusOf_of_forall hz₁.isTorus (fun t ht => hw t ht) fun S hS hTS hSw => ?_
  -- `S` normalizes (indeed centralizes) `T`
  have hSN : ∀ s ∈ S, s ∈ Subgroup.normalizer (T : Set G) := fun s hs =>
    le_normalizer_of_isMulCommutative hS.isMulCommutative hTS hs
  -- conjugating by `m⁻¹` moves `S` into `G_{z₁}`
  have hle : S.map (MulAut.conj (m⁻¹ : G)).toMonoidHom ≤ stabilizer G z₁ := by
    rintro _ ⟨s, hs, rfl⟩
    have hsw : (⟨s, hSN s hs⟩ : Subgroup.normalizer (T : Set G)) ∈
        stabilizer (Subgroup.normalizer (T : Set G)) w := hSw hs
    rw [← hm] at hsw
    obtain ⟨u, hu, hus⟩ := hsw
    have hus' : (m : G) * u * (m : G)⁻¹ = s := congrArg Subtype.val hus
    have : (m⁻¹ : G) * s * (m⁻¹ : G)⁻¹ = u := by
      rw [← hus']
      group
    change (m⁻¹ : G) * s * (m⁻¹ : G)⁻¹ ∈ stabilizer G z₁
    rw [this]
    exact hu
  have hTle : T ≤ S.map (MulAut.conj (m⁻¹ : G)).toMonoidHom := by
    intro t ht
    refine ⟨(m : G) * t * (m : G)⁻¹, hTS ((Subgroup.mem_normalizer_iff.1 m.2 t).1 ht), ?_⟩
    simp [mul_assoc]
  have heq := hz₁.eq_of_le (hS.map _ (continuous_conj_toMonoidHom _)) hTle hle
  have hSeq : S = T.map (MulAut.conj (m : G)).toMonoidHom := by
    refine Eq.trans ?_ (congrArg (fun L => L.map (MulAut.conj (m : G)).toMonoidHom) heq)
    rw [map_conj_map_conj, mul_inv_cancel, map_conj_one]
  exact hSeq.trans (map_conj_eq_of_mem_normalizer m.2)

end Isotropy


/-! ### Density of the points of maximal rank -/

section Density

/-- The orbit type of a point of an invariant subset is its orbit type in the space. -/
theorem orbitTypeOf_subMul {G X : Type*} [Group G] [MulAction G X] {p : SubMulAction G X}
    (x : p) : orbitTypeOf G (x : X) = orbitTypeOf G x := by
  rw [orbitTypeOf, orbitTypeOf, SubMulAction.stabilizer_of_subMul]

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Open and dense principal points.** If `X/G` is connected and `H` is a principal isotropy
group of a locally smooth action, the set `X_(H)` of points of type `G/H` is open and dense. -/
theorem IsPrincipalIsotropy.isOpen_and_dense_pointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) :
    IsOpen (pointsOfType G H : Set X) ∧ Dense (pointsOfType G H : Set X) := by
  have := hG.isTopologicalGroup
  have : Nonempty X := let ⟨x, _⟩ := hH.1; ⟨x⟩
  obtain ⟨H', hH', hopen, hdense, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
  have : (pointsOfType G H : Set X) = pointsOfType G H' := by
    ext x
    change orbitTypeOf G x = _ ↔ orbitTypeOf G x = _
    rw [hH.mk_eq hH']
  exact this ▸ ⟨hopen, hdense⟩

/-- A point of `X₀^T` is a limit of points of `X₀^T` outside `D` (Bredon, *Introduction to Compact
Transformation Groups*, p. 191: the set `X₀^T - D` is dense in `X₀^T`). For `z ∈ X₀^T`, the
saturation `W = N(T)(C)` of the component `C` of `z` in `X^T` is an open invariant subset of the
locally smooth `N(T)`-space `X^T` with connected orbit space, so its principal `N(T)`-orbits are
dense in `W` by the principal orbit theorem. They meet the open set `C ∩ X_(H)`, and so their
isotropy groups are conjugate in `N(T)` to `N(T) ∩ G_{z₁}` for a point `z₁ ∈ X^T ∩ X_(H)`; hence
`T` is a maximal torus of their isotropy groups in `G`. -/
theorem principalFixedComponents_subset_closure
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) :
    (principalFixedComponents G H T X : Set X) ⊆
      closure ((principalFixedComponents G H T X : Set X) \ notMaximalRankSet G T X) := by
  intro z hz
  have := hG.isTopologicalGroup
  have hTc : IsClosed (T : Set G) := hT.isClosed hG
  have hHopen := (hH.isOpen_and_dense_pointsOfType hG hX).1
  have hNc := Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hN := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have hY := isLocallySmooth_fixedSubMulAction hG hX T hTc
  have : LocallyConnectedSpace (fixedSubMulAction T X) := hY.locallyConnectedSpace hN
  set y : fixedSubMulAction T X := ⟨z, hz.1⟩
  set C := connectedComponent y
  have hCo : IsOpen C := isOpen_connectedComponent
  let W : SubMulAction (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X) :=
    { carrier := {w | ∃ n : Subgroup.normalizer (T : Set G), n • w ∈ C}
      smul_mem' := fun m w ⟨n, hn⟩ => ⟨n * m⁻¹, by rwa [mul_smul, inv_smul_smul]⟩ }
  have hWo : IsOpen (W : Set (fixedSubMulAction T X)) := by
    have : (W : Set (fixedSubMulAction T X)) =
        ⋃ n : Subgroup.normalizer (T : Set G), (fun w => n • w) ⁻¹' C := by
      ext w
      simp only [mem_iUnion, mem_preimage]
      rfl
    rw [this]
    exact isOpen_iUnion fun n => hCo.preimage (continuous_const_smul n)
  have hCW : C ⊆ W := fun w hw => ⟨1, by rwa [one_smul]⟩
  have hWl : IsLocallySmooth (Subgroup.normalizer (T : Set G)) W := hY.subtype W hWo
  have : Nonempty W := ⟨⟨y, hCW mem_connectedComponent⟩⟩
  have : PreconnectedSpace (orbitRel.Quotient (Subgroup.normalizer (T : Set G)) W) := by
    refine ⟨?_⟩
    have hpre : IsPreconnected (((↑) : W → fixedSubMulAction T X) ⁻¹' C) := by
      refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
      convert isPreconnected_connectedComponent using 1
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩
        exact hw'
      · intro hw
        exact ⟨⟨w, hCW hw⟩, hw, rfl⟩
    have himg := hpre.image (Quotient.mk (orbitRel (Subgroup.normalizer (T : Set G)) W))
      continuous_quotient_mk'.continuousOn
    convert himg using 1
    refine (eq_univ_of_forall fun q => ?_).symm
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨n, hn⟩ := w.2
    exact ⟨n • w, hn, quotient_mk_orbitRel_smul n w⟩
  obtain ⟨L, hL, -, hLd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hN hWl
  -- a point of `C` of type `G/H`
  obtain ⟨z₀, hz₀C, hz₀H⟩ := hz.2
  rw [connectedComponentIn_eq_image hz.1] at hz₀C
  obtain ⟨y₀, hy₀C, rfl⟩ := hz₀C
  have hO : IsOpen {w : W | (((w : fixedSubMulAction T X) : X)) ∈ pointsOfType G H} :=
    hHopen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨w₁, hw₁H, hw₁L⟩ := hLd.inter_open_nonempty _ hO ⟨⟨y₀, hCW hy₀C⟩, hz₀H⟩
  have hw₁T : IsMaximalTorusOf (stabilizer G ((w₁ : fixedSubMulAction T X) : X)) T :=
    isMaximalTorusOf_stabilizer_of_mem_pointsOfType hG hH.isClosed hT
      (w₁ : fixedSubMulAction T X).2 hw₁H
  -- the principal points of `W` lie in `X₀^T - D`
  have hsub : (fun w : W => ((w : fixedSubMulAction T X) : X)) ''
      (pointsOfType (Subgroup.normalizer (T : Set G)) L : Set W) ⊆
      (principalFixedComponents G H T X : Set X) \ notMaximalRankSet G T X := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn⟩ := w.2
      have hnC : ((n • (w : fixedSubMulAction T X) : fixedSubMulAction T X) : X) ∈
          connectedComponentIn (fixedSubMulAction T X : Set X) z := by
        rw [connectedComponentIn_eq_image hz.1]
        exact ⟨_, hn, rfl⟩
      have := (principalFixedComponents G H T X).smul_mem n⁻¹
        (mem_principalFixedComponents_of_mem_connectedComponentIn hz hnC)
      simpa using this
    · rw [mem_notMaximalRankSet_iff hG (w : fixedSubMulAction T X).2]
      refine isMaximalTorusOf_stabilizer_of_orbitTypeOf_eq hw₁T (w : fixedSubMulAction T X).2 ?_
      rw [orbitTypeOf_subMul, orbitTypeOf_subMul, orbitTypeOf_subMul, orbitTypeOf_subMul]
      exact hw.trans hw₁L.symm
  have hcont : Continuous fun w : W => ((w : fixedSubMulAction T X) : X) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine closure_mono hsub ?_
  have := mem_closure_image hcont.continuousAt (hLd (⟨y, hCW mem_connectedComponent⟩ : W))
  exact this

end Density

/-! ### Connectedness near an orbit -/

section Local

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Small neighbourhoods of an orbit with connected image off `D`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 192). Every invariant open neighbourhood `W` of `x` contains an
invariant open neighbourhood `V` of `x` such that the image of `V - D` in `X/G` is connected: the
principal orbits of `V` form a connected dense subset of `V/G` (Theorem IV.3.1 for `V`), and they
are not in `D`. -/
theorem exists_isPreconnected_image_diff_notMaximalRankSet
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) {x : X} {W : Set X}
    (hW : IsOpen W) (hWinv : ∀ (g : G), ∀ y ∈ W, g • y ∈ W) (hx : x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ (∀ (g : G), ∀ y ∈ V, g • y ∈ V) ∧
      IsPreconnected (Quotient.mk (orbitRel G X) '' (V \ notMaximalRankSet G T X)) := by
  have := hG.isTopologicalGroup
  have : LocallyConnectedSpace X := hX.locallyConnectedSpace hG
  obtain ⟨hHo, hHd⟩ := hH.isOpen_and_dense_pointsOfType hG hX
  set C := connectedComponentIn W x
  have hCo : IsOpen C := hW.connectedComponentIn
  let V : SubMulAction G X := saturation G C
  have hVC : (V : Set X) = (univ : Set G) • C := rfl
  have hVo : IsOpen (V : Set X) := hCo.smul_left
  have hCV : C ⊆ V := subset_saturation (G := G) C
  have hVW : (V : Set X) ⊆ W := by
    intro v hv
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hv
    simpa using hWinv g _ (connectedComponentIn_subset _ _ hg)
  have hxV : x ∈ (V : Set X) := hCV (mem_connectedComponentIn hx)
  refine ⟨V, hVo, hxV, hVW, fun g y hy => V.smul_mem g hy, ?_⟩
  have hVl : IsLocallySmooth G V := hX.subtype V hVo
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : PreconnectedSpace (orbitRel.Quotient G V) := by
    refine ⟨?_⟩
    have hpre : IsPreconnected (((↑) : V → X) ⁻¹' C) := by
      refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
      convert isPreconnected_connectedComponentIn using 1
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩
        exact hw'
      · intro hw
        exact ⟨⟨w, hCV hw⟩, hw, rfl⟩
    have himg := hpre.image (Quotient.mk (orbitRel G V)) continuous_quotient_mk'.continuousOn
    convert himg using 1
    refine (eq_univ_of_forall fun q => ?_).symm
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 w.2
    exact ⟨g⁻¹ • w, hg, quotient_mk_orbitRel_smul _ w⟩
  obtain ⟨H', hH', -, -, hconn⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hVl
  -- `H'` and `H` define the same orbit type
  have hmk : OrbitType.mk H' = OrbitType.mk H := by
    obtain ⟨v₀, hv₀⟩ := hH'.1
    obtain ⟨v₁, hv₁V, hv₁H⟩ := hHd.inter_open_nonempty _ hVo ⟨x, hxV⟩
    refine orbitType_mk_eq_of_le_of_le hH'.isClosed ?_ ?_
    · have := (isPrincipalIsotropy_iff.1 hH').2 ⟨v₁, hv₁V⟩
      rwa [← orbitTypeOf_subMul, show orbitTypeOf G v₁ = OrbitType.mk H from hv₁H] at this
    · have := (isPrincipalIsotropy_iff.1 hH).2 (v₀ : X)
      rwa [orbitTypeOf_subMul, orbitTypeOf, hv₀] at this
  have hP : (Subtype.val '' (pointsOfType G H' : Set V)) =
      (V : Set X) ∩ pointsOfType G H := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, ?_⟩
      change orbitTypeOf G (w : X) = _
      rw [orbitTypeOf_subMul, ← hmk]
      exact hw
    · rintro ⟨hvV, hvH⟩
      refine ⟨⟨v, hvV⟩, ?_, rfl⟩
      change orbitTypeOf G (⟨v, hvV⟩ : V) = _
      rw [← orbitTypeOf_subMul, hmk]
      exact hvH
  have hmap : Continuous (Quotient.map' (fun w : V => (w : X)) fun a b ⟨g, hg⟩ =>
      ⟨g, congrArg Subtype.val hg⟩ :
        orbitRel.Quotient G V → orbitRel.Quotient G X) :=
    continuous_subtype_val.quotient_map' _
  have hPc : IsPreconnected (Quotient.mk (orbitRel G X) '' ((V : Set X) ∩ pointsOfType G H)) := by
    have := hconn.isPreconnected.image _ hmap.continuousOn
    rw [image_image] at this
    rw [← hP, image_image]
    exact this
  refine hPc.subset_closure ?_ ?_
  · rintro _ ⟨v, ⟨hvV, hvH⟩, rfl⟩
    exact ⟨v, ⟨hvV, notMem_notMaximalRankSet_of_mem_pointsOfType hT hvH⟩, rfl⟩
  · rintro _ ⟨v, ⟨hvV, -⟩, rfl⟩
    have hv : v ∈ closure ((V : Set X) ∩ pointsOfType G H) := hHd.open_subset_closure_inter hVo hvV
    exact mem_closure_image continuous_quotient_mk'.continuousAt hv

end Local


/-! ### The map `X₀^T/N(T) → X/G` -/

section Map

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Finitely many `N(T)`-orbits on `G(x)^T`.** For a closed subgroup `T` of a compact Lie group
`G`, the fixed points of `T` on an orbit `G(x)` form finitely many orbits of the normalizer
`N(T)`: this is Corollary II.5.7 for `(G/G_x)^T`. -/
theorem finite_setOf_orbit_normalizer (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T : Subgroup G} (hTc : IsClosed (T : Set G)) (x : X) :
    {O : Set X | ∃ z ∈ orbit G x ∩ (fixedSubMulAction T X : Set X),
      O = orbit (Subgroup.normalizer (T : Set G)) z}.Finite := by
  set K := stabilizer G x
  have hKc : IsClosed (K : Set G) := isClosed_stabilizer_of_continuousSMul x
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  have hfin := finite_orbitRel_fixedPointsNormalizer_of_lieGroup (𝓡 d) hTc hKc
  let f : orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (fixedPointsNormalizer T K) →
      Set X := fun q => orbit (Subgroup.normalizer (T : Set G))
        ((((q.out : fixedPointsNormalizer T K) : G ⧸ K)).out • x)
  refine (finite_range f).subset ?_
  rintro O ⟨z, ⟨⟨g, rfl⟩, hzT⟩, rfl⟩
  have hc : ((g : G ⧸ K)) ∈ fixedPointsNormalizer T K := by
    rw [mem_fixedPointsNormalizer_mk_iff]
    intro t ht
    change (g⁻¹ * t * g) • x = x
    rw [mul_smul, mul_smul, hzT t ht, inv_smul_smul]
  set q : orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (fixedPointsNormalizer T K) :=
    Quotient.mk _ ⟨_, hc⟩
  obtain ⟨n, hn⟩ := Quotient.exact (Quotient.out_eq q)
  refine ⟨q, ?_⟩
  -- `q.out = n • (g K)`, so the representative of `q.out` is `n g k` with `k ∈ K`
  have h1 : ((q.out : fixedPointsNormalizer T K) : G ⧸ K) = (((n : G) * g : G) : G ⧸ K) := by
    have := congrArg Subtype.val hn
    rw [← this]
    rfl
  have h2 : ((((q.out : fixedPointsNormalizer T K) : G ⧸ K)).out : G ⧸ K) =
      (((n : G) * g : G) : G ⧸ K) := by
    rw [QuotientGroup.out_eq', h1]
  rw [QuotientGroup.eq] at h2
  have h3 : ((((q.out : fixedPointsNormalizer T K) : G ⧸ K)).out) • x = (n : G) • g • x := by
    have h2' := K.inv_mem h2
    rw [mul_inv_rev, inv_inv] at h2'
    have hk := mem_stabilizer_iff.1 h2'
    rw [← mul_smul]
    calc _ = ((n : G) * g) • (((n : G) * g)⁻¹ * (((q.out : fixedPointsNormalizer T K) :
            G ⧸ K)).out) • x := by rw [smul_smul, mul_inv_cancel_left]
      _ = ((n : G) * g) • x := by rw [hk]
  change orbit _ _ = _
  rw [h3, show (n : G) • g • x = n • (g • x) from rfl, orbit_smul]

/-- The map `φ : X₀^T/N(T) → X/G`, `N(T)(x) ↦ G(x)`, of Theorem IV.5.2 (Bredon, *Introduction to
Compact Transformation Groups*, p. 191). -/
def fixedOrbitMap (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (H T : Subgroup G) :
    orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T X) →
      orbitRel.Quotient G X :=
  Quotient.map' (fun x => (x : X)) fun _ _ ⟨n, hn⟩ => ⟨(n : G), congrArg Subtype.val hn⟩

omit [CompactSpace G] [T2Space X] in
theorem fixedOrbitMap_mk {H T : Subgroup G} (x : principalFixedComponents G H T X) :
    fixedOrbitMap G X H T (Quotient.mk _ x) = Quotient.mk _ (x : X) :=
  rfl

omit [CompactSpace G] [T2Space X] in
theorem continuous_fixedOrbitMap {H T : Subgroup G} : Continuous (fixedOrbitMap G X H T) :=
  continuous_subtype_val.quotient_map' _

/-- **`φ` is closed**: `X₀^T` is closed in `X` and the saturation of a closed set by the compact
group `G` is closed. -/
theorem isClosedMap_fixedOrbitMap (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {H T : Subgroup G} (hTc : IsClosed (T : Set G)) :
    IsClosedMap (fixedOrbitMap G X H T) := by
  have := hG.isTopologicalGroup
  intro F hF
  have hM := isClosed_principalFixedComponents hG hX H hTc
  have hA : IsClosed (Subtype.val '' (Quotient.mk _ ⁻¹' F :
      Set (principalFixedComponents G H T X)) : Set X) :=
    hM.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage continuous_quotient_mk')
  convert isClosed_image_mk_of_isClosed (G := G) hA using 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    exact ⟨x, ⟨x, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, hx, rfl⟩

/-- **`φ` is onto**: its image is closed and contains the dense set of principal orbits, each of
which meets `X^T ∩ X_(H)`. -/
theorem fixedOrbitMap_surjective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) :
    Function.Surjective (fixedOrbitMap G X H T) := by
  have := hG.isTopologicalGroup
  obtain ⟨-, hHd⟩ := hH.isOpen_and_dense_pointsOfType hG hX
  have hcl : IsClosed (range (fixedOrbitMap G X H T)) := by
    rw [← image_univ]
    exact isClosedMap_fixedOrbitMap hG hX (hT.isClosed hG) _ isClosed_univ
  have hsub : Quotient.mk (orbitRel G X) '' pointsOfType G H ⊆
      range (fixedOrbitMap G X H T) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ :=
      orbitType_mk_eq_mk_iff.1 (show OrbitType.mk H = orbitTypeOf G z from hz.symm)
    have hst : stabilizer G (g⁻¹ • z) = H := by
      rw [stabilizer_smul_eq_stabilizer_map_conj, ← hg, map_conj_map_conj, inv_mul_cancel,
        map_conj_one]
    have hzT : g⁻¹ • z ∈ fixedSubMulAction T X := fun t ht => by
      have : t ∈ stabilizer G (g⁻¹ • z) := hst ▸ hT.le ht
      exact this
    have hmem := mem_principalFixedComponents_of_mem hzT (smul_mem_pointsOfType g⁻¹ hz)
    exact ⟨Quotient.mk _ ⟨_, hmem⟩, by
      rw [fixedOrbitMap_mk]
      exact quotient_mk_orbitRel_smul _ _⟩
  have hdense : Dense (Quotient.mk (orbitRel G X) '' pointsOfType G H) :=
    (Quotient.mk_surjective.denseRange).dense_image continuous_quotient_mk' hHd
  intro q
  have : q ∈ closure (range (fixedOrbitMap G X H T)) := (hdense.mono hsub).closure_eq ▸ mem_univ q
  rwa [hcl.closure_eq] at this

/-- A point `m ∈ X₀^T - D` in an `N(T)`-invariant set `U`: no point of `X₀^T - U` lies on the
orbit `G(m)`, since `G(m) ∩ X^T = N(T)(m)`. -/
theorem notMem_image_diff_of_mem (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H T : Subgroup G} {m : X} (hm : m ∈ principalFixedComponents G H T X)
    (hmD : m ∉ notMaximalRankSet G T X) {U : Set X}
    (hU : ∀ n : Subgroup.normalizer (T : Set G), ∀ z ∈ U, n • z ∈ U) (hmU : m ∈ U) :
    Quotient.mk (orbitRel G X) m ∉
      Quotient.mk (orbitRel G X) '' ((principalFixedComponents G H T X : Set X) \ U) := by
  rintro ⟨m', ⟨hm', hm'U⟩, he⟩
  obtain ⟨g, hg⟩ := Quotient.exact he
  have hg' : g • m = m' := hg
  subst hg'
  have hmax := (mem_notMaximalRankSet_iff hG hm.1).1 hmD
  obtain ⟨n, hn, hnm⟩ := exists_normalizer_smul_eq hG hmax hm'.1
  have : (n : G) • m ∈ U := hU ⟨n, hn⟩ m hmU
  rw [hnm] at this
  exact hm'U this

/-- **`φ` is one-to-one** (Bredon, *Introduction to Compact Transformation Groups*, p. 191–192).
Suppose `x, y ∈ X₀^T` lie on one `G`-orbit but on different `N(T)`-orbits. The orbit `P = N(T)(x)`
and the union `Q` of the other `N(T)`-orbits of `G(x) ∩ X₀^T` (finitely many, by Corollary II.5.7)
are disjoint compact invariant sets with disjoint invariant open neighbourhoods `U_P`, `U_Q`. For
a small invariant open neighbourhood `V` of `G(x)`, the connected image of `V - D` in `X/G` is the
disjoint union of the open sets of orbits meeting `X₀^T` in `U_P` and in `U_Q`, both nonempty by
the density of `X₀^T - D` in `X₀^T`; this is a contradiction. -/
theorem fixedOrbitMap_injective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) :
    Function.Injective (fixedOrbitMap G X H T) := by
  have := hG.isTopologicalGroup
  have hTc := hT.isClosed hG
  have hNc := Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hM := isClosed_principalFixedComponents hG hX H hTc
  intro a b hab
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
  by_contra hne
  rw [fixedOrbitMap_mk, fixedOrbitMap_mk] at hab
  obtain ⟨g₀, hg₀⟩ := Quotient.exact hab.symm
  set M₀ : Set X := (principalFixedComponents G H T X : Set X) with hM₀
  set D := notMaximalRankSet G T X
  set P : Set X := orbit (Subgroup.normalizer (T : Set G)) (x : X)
  set Q : Set X := (orbit G (x : X) ∩ M₀) \ P
  have horb : ∀ z : X, IsCompact (orbit (Subgroup.normalizer (T : Set G)) z) := fun z =>
    isCompact_range (continuous_id.smul continuous_const)
  have hy₀P : (y : X) ∉ P := by
    rintro ⟨n, hn⟩
    have hn' : (n : G) • (x : X) = y := hn
    refine hne (Quotient.sound ⟨n⁻¹, Subtype.ext ?_⟩)
    change (n⁻¹ : G) • (y : X) = x
    rw [← hn', inv_smul_smul]
  have hy₀Q : (y : X) ∈ Q := ⟨⟨⟨g₀, hg₀⟩, y.2⟩, hy₀P⟩
  -- `Q` is compact: it is cut out of finitely many compact orbits by the closed set `X₀^T`
  have hQc : IsCompact Q := by
    set S := {O : Set X | ∃ z ∈ orbit G (x : X) ∩ (fixedSubMulAction T X : Set X),
      O = orbit (Subgroup.normalizer (T : Set G)) z}
    have hR : IsCompact (⋃₀ {O ∈ S | O ≠ P}) :=
      ((finite_setOf_orbit_normalizer hG hTc (x : X)).subset (sep_subset _ _)).isCompact_sUnion
        fun O ⟨⟨z, _, hO⟩, _⟩ => hO ▸ horb z
    have hQeq : Q = M₀ ∩ ⋃₀ {O ∈ S | O ≠ P} := by
      ext z
      constructor
      · rintro ⟨⟨hzG, hzM⟩, hzP⟩
        refine ⟨hzM, orbit (Subgroup.normalizer (T : Set G)) z,
          ⟨⟨z, ⟨hzG, hzM.1⟩, rfl⟩, fun h => hzP (h ▸ mem_orbit_self z)⟩, mem_orbit_self z⟩
      · rintro ⟨hzM, O, ⟨⟨z', ⟨hz'G, -⟩, rfl⟩, hOP⟩, hzO⟩
        refine ⟨⟨?_, hzM⟩, fun hzP => hOP ?_⟩
        · obtain ⟨n, rfl⟩ := hzO
          obtain ⟨g, rfl⟩ := hz'G
          exact ⟨(n : G) * g, mul_smul _ _ _⟩
        · rw [← orbit_eq_iff.2 hzO, orbit_eq_iff.2 hzP]
    rw [hQeq]
    exact hR.inter_left hM
  have hPQ : Disjoint P Q := disjoint_sdiff_right
  obtain ⟨U₁, U₂, hU₁, hU₂, hPU₁, hQU₂, hU₁₂⟩ :=
    SeparatedNhds.of_isCompact_isCompact (horb (x : X)) hQc hPQ
  set UP : Set X := {z | ∀ n : Subgroup.normalizer (T : Set G), n • z ∈ U₁}
  set UQ : Set X := {z | ∀ n : Subgroup.normalizer (T : Set G), n • z ∈ U₂}
  have hUPo : IsOpen UP := isOpen_setOf_forall_smul_mem hU₁
  have hUQo : IsOpen UQ := isOpen_setOf_forall_smul_mem hU₂
  have hUPinv : ∀ n : Subgroup.normalizer (T : Set G), ∀ z ∈ UP, n • z ∈ UP :=
    fun n z hz m => by rw [← mul_smul]; exact hz (m * n)
  have hUQinv : ∀ n : Subgroup.normalizer (T : Set G), ∀ z ∈ UQ, n • z ∈ UQ :=
    fun n z hz m => by rw [← mul_smul]; exact hz (m * n)
  have hPUP : P ⊆ UP := by
    rintro _ ⟨m, rfl⟩ n
    exact hPU₁ ⟨n * m, mul_smul _ _ _⟩
  have hQUQ : Q ⊆ UQ := by
    rintro z ⟨⟨⟨g, rfl⟩, hzM⟩, hzP⟩ n
    refine hQU₂ ⟨⟨⟨(n : G) * g, mul_smul _ _ _⟩,
      (principalFixedComponents G H T X).smul_mem n hzM⟩, fun h => hzP ?_⟩
    obtain ⟨m, hm⟩ := h
    have hm' : (m : G) • (x : X) = (n : G) • g • (x : X) := hm
    refine ⟨n⁻¹ * m, ?_⟩
    change ((n : G)⁻¹ * m) • (x : X) = g • (x : X)
    rw [mul_smul, hm', inv_smul_smul]
  have hUPQ : ∀ z, z ∈ UP → z ∉ UQ := fun z hP hQ =>
    Set.disjoint_left.1 hU₁₂ (by simpa using hP 1) (by simpa using hQ 1)
  -- the orbits avoiding `X₀^T - (U_P ∪ U_Q)` form an open neighbourhood of `G(x)`
  set A := Quotient.mk (orbitRel G X) '' (M₀ \ (UP ∪ UQ))
  have hA : IsClosed A := isClosed_image_mk_of_isClosed (hM.sdiff (hUPo.union hUQo))
  set W : Set X := Quotient.mk (orbitRel G X) ⁻¹' Aᶜ
  have hWo : IsOpen W := hA.isOpen_compl.preimage continuous_quotient_mk'
  have hWinv : ∀ (g : G), ∀ z ∈ W, g • z ∈ W := fun g z hz => by
    change Quotient.mk _ (g • z) ∈ Aᶜ
    rw [quotient_mk_orbitRel_smul]
    exact hz
  have hxW : (x : X) ∈ W := by
    rintro ⟨e, ⟨he, heU⟩, hee⟩
    obtain ⟨g, hg⟩ := Quotient.exact hee
    by_cases heP : e ∈ P
    · exact heU (Or.inl (hPUP heP))
    · exact heU (Or.inr (hQUQ ⟨⟨⟨g, hg⟩, he⟩, heP⟩))
  obtain ⟨V, hVo, hxV, hVW, hVinv, hVconn⟩ :=
    exists_isPreconnected_image_diff_notMaximalRankSet hG hX hH hT hWo hWinv hxW
  set BP := Quotient.mk (orbitRel G X) '' (M₀ \ UP)
  set BQ := Quotient.mk (orbitRel G X) '' (M₀ \ UQ)
  have hBP : IsClosed BP := isClosed_image_mk_of_isClosed (hM.sdiff hUPo)
  have hBQ : IsClosed BQ := isClosed_image_mk_of_isClosed (hM.sdiff hUQo)
  have key : ∀ v ∈ V \ D, ∃ m ∈ M₀, Quotient.mk (orbitRel G X) m = Quotient.mk _ v ∧
      m ∉ D ∧ (m ∈ UP ∨ m ∈ UQ) := by
    rintro v ⟨hvV, hvD⟩
    obtain ⟨q, hq⟩ := fixedOrbitMap_surjective hG hX hH hT (Quotient.mk _ v)
    obtain ⟨m, rfl⟩ := Quotient.mk_surjective q
    rw [fixedOrbitMap_mk] at hq
    obtain ⟨g, hg⟩ := Quotient.exact hq
    have hmV : (m : X) ∈ V := hg ▸ hVinv g v hvV
    have hmD : (m : X) ∉ D := hg ▸ (smul_mem_notMaximalRankSet_iff g).not.2 hvD
    refine ⟨m, m.2, hq, hmD, ?_⟩
    by_contra hcon
    simp only [not_or] at hcon
    exact hVW hmV ⟨m, ⟨m.2, fun h => h.elim hcon.1 hcon.2⟩, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hvP, hvQ⟩ := hVconn BPᶜ BQᶜ hBP.isOpen_compl hBQ.isOpen_compl
    (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨m, hm, hmv, hmD, hmU⟩ := key v hv
      rw [← hmv]
      rcases hmU with h | h
      · exact Or.inl (notMem_image_diff_of_mem hG hm hmD hUPinv h)
      · exact Or.inr (notMem_image_diff_of_mem hG hm hmD hUQinv h))
    (by
      obtain ⟨m, ⟨hmV, hmUP⟩, hm, hmD⟩ := mem_closure_iff.1
        (principalFixedComponents_subset_closure hG hX hH hT x.2) _ (hVo.inter hUPo)
        ⟨hxV, hPUP (mem_orbit_self _)⟩
      exact ⟨_, ⟨m, ⟨hmV, hmD⟩, rfl⟩, notMem_image_diff_of_mem hG hm hmD hUPinv hmUP⟩)
    (by
      obtain ⟨m, ⟨hmV, hmUQ⟩, hm, hmD⟩ := mem_closure_iff.1
        (principalFixedComponents_subset_closure hG hX hH hT y.2) _ (hVo.inter hUQo)
        ⟨hg₀ ▸ hVinv g₀ _ hxV, hQUQ hy₀Q⟩
      exact ⟨_, ⟨m, ⟨hmV, hmD⟩, rfl⟩, notMem_image_diff_of_mem hG hm hmD hUQinv hmUQ⟩)
  obtain ⟨m, hm, hmv, hmD, hmU⟩ := key v hv
  rcases hmU with h | h
  · exact hvQ ⟨m, ⟨hm, hUPQ m h⟩, hmv⟩
  · exact hvP ⟨m, ⟨hm, fun h' => hUPQ m h' h⟩, hmv⟩

/-- **Theorem IV.5.2, the homeomorphism** (Bredon, *Introduction to Compact Transformation
Groups*, p. 191). Let the compact Lie group `G` act locally smoothly on the Hausdorff space `X`
with `X/G` connected, let `H` be a principal isotropy group and `T` a maximal torus of `H`. Then
the natural map `φ : X₀^T/N(T) → X/G` is a homeomorphism. -/
def fixedOrbitHomeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) :
    orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T X) ≃ₜ
      orbitRel.Quotient G X :=
  (Equiv.ofBijective _ ⟨fixedOrbitMap_injective hG hX hH hT,
    fixedOrbitMap_surjective hG hX hH hT⟩).toHomeomorphOfContinuousClosed
    continuous_fixedOrbitMap (isClosedMap_fixedOrbitMap hG hX (hT.isClosed hG))

theorem fixedOrbitHomeomorph_mk (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T)
    (x : principalFixedComponents G H T X) :
    fixedOrbitHomeomorph hG hX hH hT (Quotient.mk _ x) = Quotient.mk _ (x : X) :=
  rfl

end Map


/-! ### Principal orbits -/

section Principal

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  [T2Space X] in
/-- The isotropy group of `x` in a subgroup `L` is `G_x ∩ L`. -/
theorem stabilizer_subgroup_eq_subgroupOf (L : Subgroup G) (x : X) :
    stabilizer L x = (stabilizer G x).subgroupOf L :=
  rfl

/-- `X₀^T` is open in `X^T`: it is a union of components of the locally connected space `X^T`. -/
theorem isOpen_setOf_mem_principalFixedComponents
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    (H : Subgroup G) {T : Subgroup G} (hTc : IsClosed (T : Set G)) :
    IsOpen {y : fixedSubMulAction T X | (y : X) ∈ principalFixedComponents G H T X} := by
  have := hG.isTopologicalGroup
  have hNc := Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hY := isLocallySmooth_fixedSubMulAction hG hX T hTc
  have : LocallyConnectedSpace (fixedSubMulAction T X) :=
    hY.locallyConnectedSpace (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc)
  refine isOpen_iff_forall_mem_open.2 fun y hy => ⟨connectedComponent y, fun w hw => ?_,
    isOpen_connectedComponent, mem_connectedComponent⟩
  refine mem_principalFixedComponents_of_mem_connectedComponentIn hy ?_
  rw [connectedComponentIn_eq_image y.2]
  exact ⟨w, hw, rfl⟩

/-- **`N(T)` acts locally smoothly on `X₀^T`** (from Lemma IV.5.1, since `X₀^T` is open in
`X^T`). -/
theorem isLocallySmooth_principalFixedComponents
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    (H : Subgroup G) {T : Subgroup G} (hTc : IsClosed (T : Set G)) :
    IsLocallySmooth (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T X) := by
  have := hG.isTopologicalGroup
  have hNc := Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hY := isLocallySmooth_fixedSubMulAction hG hX T hTc
  have hU := isOpen_setOf_mem_principalFixedComponents hG hX H hTc
  let f : principalFixedComponents G H T X → fixedSubMulAction T X := fun z => ⟨z, z.2.1⟩
  have hf : IsEmbedding f :=
    (IsEmbedding.subtypeVal.of_comp_iff (f := f)).1 IsEmbedding.subtypeVal
  intro z
  obtain ⟨S, hS⟩ := hY (f z)
  obtain ⟨S', hS'S, hS'⟩ := hS.exists_subset_nhds (hU.mem_nhds z.2)
  refine ⟨_, hS'.comap hf (fun _ _ => rfl) ?_⟩
  intro w hw
  exact ⟨⟨w, (hS'S hw).2⟩, rfl⟩

/-- **The principal isotropy group of `N(T)` on `X₀^T`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 191): `N(T) ∩ H` is a principal isotropy group of the action of the
normalizer `N(T)` on `X₀^T`. The orbit space `X₀^T/N(T) ≅ X/G` is connected, so the principal
`N(T)`-orbits are dense, and they meet the open set `X₀^T ∩ X_(H)`, whose points have
`N(T)`-isotropy groups conjugate to `N(T) ∩ H`. -/
theorem isPrincipalIsotropy_principalFixedComponents
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) :
    IsPrincipalIsotropy (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T X)
      (H.subgroupOf (Subgroup.normalizer (T : Set G))) := by
  have := hG.isTopologicalGroup
  have hTc := hT.isClosed hG
  have hNc := Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hN := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have hM := isLocallySmooth_principalFixedComponents hG hX H hTc
  have hHopen := (hH.isOpen_and_dense_pointsOfType hG hX).1
  let e := fixedOrbitHomeomorph hG hX hH hT
  have : PreconnectedSpace
      (orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T X)) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  -- a point with isotropy group `H`
  obtain ⟨x₀, hx₀⟩ := hH.1
  have hx₀H : x₀ ∈ pointsOfType G H := by
    change OrbitType.mk _ = _
    rw [hx₀]
  have hx₀T : x₀ ∈ fixedSubMulAction T X := fun t ht => by
    have : t ∈ stabilizer G x₀ := hx₀ ▸ hT.le ht
    exact this
  have : Nonempty (principalFixedComponents G H T X) :=
    ⟨⟨x₀, mem_principalFixedComponents_of_mem hx₀T hx₀H⟩⟩
  obtain ⟨L, hL, -, hLd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hN hM
  have hO : IsOpen {z : principalFixedComponents G H T X | (z : X) ∈ pointsOfType G H} :=
    hHopen.preimage continuous_subtype_val
  obtain ⟨z₁, hz₁H, hz₁L⟩ := hLd.inter_open_nonempty _ hO
    ⟨⟨x₀, mem_principalFixedComponents_of_mem hx₀T hx₀H⟩, hx₀H⟩
  obtain ⟨n, hn, hz₁⟩ := exists_mem_normalizer_stabilizer_eq hG hH.isClosed hT z₁.2.1 hz₁H
  set m : Subgroup.normalizer (T : Set G) := ⟨n, hn⟩
  have hz₀ : stabilizer G ((m⁻¹ • z₁ : principalFixedComponents G H T X) : X) = H := by
    change stabilizer G ((n⁻¹ : G) • (z₁ : X)) = H
    rw [stabilizer_smul_eq_stabilizer_map_conj, hz₁, map_conj_map_conj, inv_mul_cancel,
      map_conj_one]
  have hprin : IsPrincipalIsotropy (Subgroup.normalizer (T : Set G))
      (principalFixedComponents G H T X)
      (stabilizer (Subgroup.normalizer (T : Set G)) (m⁻¹ • z₁)) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact ((isPrincipalOrbit_iff_mem_pointsOfType hL).2 hz₁L).map_conj m⁻¹
  rwa [SubMulAction.stabilizer_of_subMul, stabilizer_subgroup_eq_subgroupOf, hz₀] at hprin

/-- **Principal `G`-orbits give principal `N(T)`-orbits** (Bredon, *Introduction to Compact
Transformation Groups*, p. 192: "`Q ∈ M₀^T/N` is principal when `φ(Q)` is principal"). A point of
`X₀^T` on a principal `G`-orbit lies on a principal `N(T)`-orbit of `X₀^T`. -/
theorem isPrincipalOrbit_of_isPrincipalOrbit
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T)
    {x : principalFixedComponents G H T X} (hx : IsPrincipalOrbit G (x : X)) :
    IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x := by
  have := hG.isTopologicalGroup
  have hxH := (isPrincipalOrbit_iff_mem_pointsOfType hH).1 hx
  obtain ⟨n, hn, hx'⟩ := exists_mem_normalizer_stabilizer_eq hG hH.isClosed hT x.2.1 hxH
  set m : Subgroup.normalizer (T : Set G) := ⟨n, hn⟩
  have hz₀ : stabilizer G ((m⁻¹ • x : principalFixedComponents G H T X) : X) = H := by
    change stabilizer G ((n⁻¹ : G) • (x : X)) = H
    rw [stabilizer_smul_eq_stabilizer_map_conj, hx', map_conj_map_conj, inv_mul_cancel,
      map_conj_one]
  have hst : stabilizer (Subgroup.normalizer (T : Set G)) (m⁻¹ • x) =
      H.subgroupOf (Subgroup.normalizer (T : Set G)) := by
    rw [SubMulAction.stabilizer_of_subMul, stabilizer_subgroup_eq_subgroupOf, hz₀]
  have hprin := isPrincipalIsotropy_principalFixedComponents hG hX hH hT
  rw [← hst, stabilizer_smul_eq_stabilizer_map_conj] at hprin
  have := hprin.map_conj m
  rwa [map_conj_map_conj, mul_inv_cancel, map_conj_one] at this

end Principal

/-! ### Effectiveness on principal orbits -/

section Effective

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Effective actions are effective on principal orbits** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Corollary IV.5.4, p. 196: "`G` always acts effectively on a
principal orbit in an effective action"). If `G` acts effectively and locally smoothly on `X`
with `X/G` connected and `H` is a principal isotropy group, then `G` acts effectively on `G/H`:
an element acting trivially on `G/H` fixes the dense set `X_(H)`, hence all of `X`. -/
theorem faithfulSMul_quotient_of_isPrincipalIsotropy
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] [FaithfulSMul G X] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) : FaithfulSMul G (G ⧸ H) := by
  refine ⟨fun {g₁ g₂} h => eq_of_smul_eq_smul (α := X) fun x => ?_⟩
  have hd := (hH.isOpen_and_dense_pointsOfType hG hX).2
  have hc : IsClosed {y : X | g₁ • y = g₂ • y} :=
    isClosed_eq (continuous_const_smul g₁) (continuous_const_smul g₂)
  refine (hd.closure_eq ▸ (closure_minimal (fun z hz => ?_) hc)) (mem_univ x)
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (show OrbitType.mk H = orbitTypeOf G z from hz.symm)
  have h1 := h (g : G ⧸ H)
  rw [MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe, QuotientGroup.eq] at h1
  have h2 : g⁻¹ * (g₂⁻¹ * g₁) * g ∈ H := by
    have := H.inv_mem h1
    rwa [smul_eq_mul, smul_eq_mul,
      show ((g₁ * g)⁻¹ * (g₂ * g))⁻¹ = g⁻¹ * (g₂⁻¹ * g₁) * g by group] at this
  have h3 : g₂⁻¹ * g₁ ∈ stabilizer G z := by
    rw [← hg]
    exact ⟨_, h2, by simp [mul_assoc]⟩
  have h4 : (g₂⁻¹ * g₁) • z = z := h3
  rw [mul_smul, inv_smul_eq_iff] at h4
  exact h4

end Effective

end TopComb
