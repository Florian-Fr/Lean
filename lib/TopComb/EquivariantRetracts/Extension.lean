module

public import TopComb.EquivariantRetracts.Basic
public import TopComb.TransformationGroups.RelativeOrbitExtension
public import TopComb.TransformationGroups.HomotopyDimension
public import TopComb.TransformationGroups.Mostow
public import TopComb.Dimension.RelativeExtension

/-!
# Equivariant extension and orbitwise contractions

Let `G` be a compact Lie group.

* `TopComb.exists_equivariant_extension_near`: let `M` be a metrizable finite-dimensional `G`-space
  with finitely many orbit types, `A ⊆ M` closed and invariant, and `f : A → Y` equivariant. If
  `Y^H` is a Euclidean neighborhood retract for every isotropy group `H` of a point outside `A`,
  then `f` extends to an equivariant map on an invariant neighbourhood of `A`. This follows from
  `TopComb.hasExtensionNear_of_finite_orbitTypes`.
* `TopComb.IsLocallyOrbitContractible G Y`: every invariant neighbourhood `O` of an orbit contains
  an invariant neighbourhood which contracts equivariantly in `O` to the orbit, relative to the
  orbit.
* `TopComb.isLocallyOrbitContractible_of_fixedPoints`: this holds if `Y^H` is a Euclidean
  neighborhood retract for every isotropy group `H` of `Y`.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace unitInterval
open scoped Pointwise ContDiff

namespace TopComb

/-! ### Extension near a closed subspace -/

/-- Euclidean neighborhood retracts have the relative extension property near the closed set on
which a map is given. -/
theorem IsENR.extendsOnSections {X Z : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Z] (hZ : IsENR Z) (A : Set X) (n : ℕ) : ExtendsOnSections A A Z n := by
  intro D P hD hP hPD hAP _ u
  rcases hZ with hZ | ⟨m, e, N, r, he, hN, heN, hr, hre⟩
  · have hPe : P = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ hZ.false (u ⟨x, hx⟩)
    subst hPe
    refine ⟨∅, isClosed_empty, empty_subset _, subset_rfl, u, fun x ↦ x.2.elim, ?_⟩
    rw [sdiff_empty, hD.closure_eq]
    exact disjoint_left.2 fun x hx hxD ↦ hAP ⟨hxD, hx⟩
  · have : NormalSpace D := hD.isClosedEmbedding_subtypeVal.normalSpace
    let P' : Set D := Subtype.val ⁻¹' P
    have hP' : IsClosed P' := hP.preimage continuous_subtype_val
    obtain ⟨U, hU, hPU, F, hF⟩ := exists_extension_neighborhood_of_retract he.continuous hN heN
      ⟨_, hr.domRestrict⟩ hre hP' (u.comp ⟨fun x : P' ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩)
    obtain ⟨V, hV, hPV, hVU⟩ := normal_exists_closure_subset hP' hU hPU
    have h1 : ∀ x : (Subtype.val '' closure V : Set X), (x : X) ∈ D := fun x ↦ by
      obtain ⟨y, -, hy⟩ := x.2
      exact hy ▸ y.2
    have h2 : ∀ x : (Subtype.val '' closure V : Set X), (⟨x, h1 x⟩ : D) ∈ U := fun x ↦ by
      obtain ⟨y, hy, hy'⟩ := x.2
      exact (Subtype.ext hy' : y = ⟨x, h1 x⟩) ▸ hVU hy
    refine ⟨Subtype.val '' closure V, hD.isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_closure, ?_, fun x hx ↦ ⟨⟨x, hPD hx⟩, subset_closure (hPV hx), rfl⟩,
      F.comp ⟨fun x ↦ ⟨⟨x, h1 x⟩, h2 x⟩,
        (continuous_subtype_val.subtype_mk h1).subtype_mk h2⟩, fun x ↦ ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · exact hF ⟨⟨x, hPD x.2⟩, x.2⟩
    · refine disjoint_left.2 fun x hxA hx ↦ ?_
      have hxD : x ∈ D := closure_minimal sdiff_subset hD hx
      have hxV : (⟨x, hxD⟩ : D) ∈ V := hPV (hAP ⟨hxD, hxA⟩)
      obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
      have hxW : x ∈ W := by
        have : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' W := hWV ▸ hxV
        exact this
      obtain ⟨y, hyW, hyD, hy⟩ := mem_closure_iff.1 hx W hW hxW
      exact hy ⟨⟨y, hyD⟩, subset_closure (hWV ▸ hyW), rfl⟩

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Equivariant extension near a closed invariant set.** Let `M` be a metrizable `G`-space of
finite covering dimension with finitely many orbit types, `A ⊆ M` closed and invariant, and
`f : A → Y` equivariant, where `Y^H` is a Euclidean neighborhood retract for the isotropy groups `H`
of the points outside `A`. Then `f` extends equivariantly over an invariant open neighbourhood
of `A`. -/
theorem exists_equivariant_extension_near (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {M Y : Type*} [TopologicalSpace M] [MetrizableSpace M] [MulAction G M] [ContinuousSMul G M]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : ℕ} (hdim : HasCoveringDimLE M n)
    (hfin : (range (orbitTypeOf G : M → OrbitType G)).Finite) {A : Set M} (hA : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hY : ∀ x ∉ A, IsENR (fixedSubMulAction (stabilizer G x) Y)) (f : C(A, Y))
    (hf : ∀ (g : G) (a : A), f ⟨g • (a : M), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set M) (_ : IsOpen U) (hAU : A ⊆ U) (hiU : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (F : C(U, Y)),
      (∀ (g : G) (x : U), F ⟨g • (x : M), hiU g x x.2⟩ = g • F x) ∧
        ∀ a : A, F (inclusion hAU a) = f a := by
  have := hG.isTopologicalGroup
  have : MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have hq := hasCoveringDimLE_orbitRel_quotient hG hfin.countable hdim
  obtain ⟨E, hE, hiE, hAE, F, hF, hFa, hdis⟩ := hasExtensionNear_of_finite_orbitTypes (L := A) hG hA
    hi (hfin.subset (image_subset_range _ _)) hA hi (fun H ⟨x, hx, hxH⟩ ↦
      ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hq, hxH ▸ (hY x hx).extendsOnSections A n⟩) hf
  have hiU : ∀ g : G, ∀ x ∈ (closure (univ \ E))ᶜ, g • x ∈ (closure (univ \ E))ᶜ := by
    intro g x hx h
    refine hx ?_
    have := map_mem_closure (continuous_const_smul g⁻¹) h
      (t := univ \ E) fun y hy ↦ ⟨mem_univ _, fun h' ↦ hy.2 (by simpa using hiE g _ h')⟩
    simpa using this
  have hUE : (closure (univ \ E))ᶜ ⊆ E := fun x hx ↦ by
    by_contra h
    exact hx (subset_closure ⟨mem_univ x, h⟩)
  exact ⟨_, isClosed_closure.isOpen_compl, fun x hx ↦ disjoint_left.1 hdis hx, hiU,
    F.comp ⟨inclusion hUE, continuous_inclusion hUE⟩, fun g x ↦ hF g (inclusion hUE x),
    fun a ↦ hFa a⟩

/-! ### Contractions to orbits -/

/-- A `G`-space `Y` is *locally orbit-contractible* if every invariant open neighbourhood `O` of an
orbit `Gy` contains an invariant open neighbourhood `W` of `Gy` with an equivariant homotopy
`h : W × I → O`, `h(w, 0) = w`, `h(w, 1) ∈ Gy`, constant on `Gy`. -/
def IsLocallyOrbitContractible (G Y : Type*) [Group G] [TopologicalSpace Y] [MulAction G Y] :
    Prop :=
  ∀ (y : Y) (O : Set Y), IsOpen O → (∀ g : G, ∀ z ∈ O, g • z ∈ O) → y ∈ O →
    ∃ (W : Set Y) (h : Y × I → Y), IsOpen W ∧ (∀ g : G, ∀ z ∈ W, g • z ∈ W) ∧ y ∈ W ∧
      ContinuousOn h (W ×ˢ univ) ∧ (∀ w ∈ W, ∀ t, h (w, t) ∈ O) ∧ (∀ w ∈ W, h (w, 0) = w) ∧
      (∀ w ∈ W, h (w, 1) ∈ orbit G y) ∧ (∀ z ∈ orbit G y, ∀ t, h (z, t) = z) ∧
      ∀ g : G, ∀ w ∈ W, ∀ t, h (g • w, t) = g • h (w, t)

attribute [local instance] homotopyAction

/-- Let `Y` be a separable metrizable finite-dimensional `G`-space with finitely many orbit types
such that `Y^H` is a Euclidean neighborhood retract for every isotropy group `H` of `Y`. Then `Y`
contracts locally to its orbits. -/
theorem isLocallyOrbitContractible_of_fixedPoints
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {Y : Type*} [TopologicalSpace Y]
    [MetrizableSpace Y] [SeparableSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}
    (hdim : HasCoveringDimLE Y n) (hfin : (range (orbitTypeOf G : Y → OrbitType G)).Finite)
    (hY : ∀ y : Y, IsENR (fixedSubMulAction (stabilizer G y) Y)) :
    IsLocallyOrbitContractible G Y := by
  classical
  intro y O hO hOG hyO
  have := hG.isTopologicalGroup
  have : ContinuousSMul G (Y × I) := continuousSMul_homotopyAction
  -- a retraction `ρ` of an invariant neighbourhood `N₀` onto the orbit of `y`
  obtain ⟨m, τ, e, hτ, he, heG⟩ : ∃ (m : ℕ) (τ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (e : Y → EuclideanSpace ℝ (Fin m)), Continuous τ ∧ IsEmbedding e ∧
        ∀ (g : G) (x : Y), e (g • x) = orthogonalOp τ g (e x) := by
    obtain ⟨-, d, cs, hlie⟩ := hG
    have : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) ∞ G := hlie
    exact exists_isEmbedding_orthogonal_of_lieGroup
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) hdim hfin
  obtain ⟨N, r, hN, hrN, hNG, hr, hrr, hrf, hrG⟩ :=
    exists_retraction_orbit_of_isFiniteDimRealLieGroup hG τ hτ (e y)
  have hro : ∀ w ∈ N, ∃ z ∈ orbit G y, e z = r w := fun w hw ↦ by
    obtain ⟨g, hg⟩ := hrr w hw
    exact ⟨g • y, mem_orbit y g, (heG g y).trans hg⟩
  let N₀ : Set Y := e ⁻¹' N
  have hN₀ : IsOpen N₀ := hN.preimage he.continuous
  have hN₀G : ∀ g : G, ∀ z ∈ N₀, g • z ∈ N₀ := fun g z hz ↦ by
    change e (g • z) ∈ N
    rw [heG]
    exact hNG g _ hz
  have hyN₀ : orbit G y ⊆ N₀ := by
    rintro _ ⟨g, rfl⟩
    exact hrN ⟨g, (heG g y).symm⟩
  let ρ : Y → Y := fun z ↦ if h : z ∈ N₀ then (hro _ h).choose else y
  have hρ : ∀ z ∈ N₀, ρ z ∈ orbit G y ∧ e (ρ z) = r (e z) := fun z hz ↦ by
    have : ρ z = (hro _ hz).choose := dite_eq_left hz
    rw [this]
    exact (hro _ hz).choose_spec
  have hρc : ContinuousOn ρ N₀ := by
    rw [he.isInducing.continuousOn_iff]
    exact (hr.comp he.continuous.continuousOn (mapsTo_preimage e N)).congr fun z hz ↦ (hρ z hz).2
  have hρG : ∀ g : G, ∀ z ∈ N₀, ρ (g • z) = g • ρ z := fun g z hz ↦ he.injective (by
    rw [(hρ _ (hN₀G g z hz)).2, heG, heG, (hρ z hz).2, hrG g _ hz])
  have hρo : ∀ z ∈ orbit G y, ρ z = z := by
    rintro _ ⟨g, rfl⟩
    refine he.injective ((hρ _ (hyN₀ ⟨g, rfl⟩)).2.trans ?_)
    change r (e (g • y)) = e (g • y)
    rw [heG, hrf]
  -- the closed invariant neighbourhood `C ⊆ N₀` of the orbit
  have horb : IsClosed (orbit G y) :=
    (isCompact_range (continuous_id.smul continuous_const)).isClosed
  obtain ⟨C, hC, hCG, hCN, hyC⟩ : ∃ C : Set Y, IsClosed C ∧ (∀ g : G, ∀ z ∈ C, g • z ∈ C) ∧
      C ⊆ N₀ ∧ orbit G y ⊆ interior C := by
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := Y)
    have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G Y)) :=
      MulAction.isOpenQuotientMap_quotientMk
    have hopen : IsOpen (Quotient.mk (orbitRel G Y) '' N₀) := hq.isOpenMap _ hN₀
    obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset (hopen.mem_nhds
      ⟨y, hyN₀ (mem_orbit_self y), rfl⟩)
    refine ⟨Quotient.mk (orbitRel G Y) ⁻¹' K, hKc.preimage hq.continuous, fun g z hz ↦ ?_,
      fun z hz ↦ ?_, ?_⟩
    · rw [mem_preimage, quotient_mk_orbitRel_smul]
      exact hz
    · obtain ⟨z', hz', h⟩ := hKs hz
      obtain ⟨g, hg⟩ : ∃ g : G, g • z = z' := Quotient.exact h
      simpa [← hg] using hN₀G g⁻¹ _ hz'
    · rintro _ ⟨g, rfl⟩
      refine mem_interior_iff_mem_nhds.2 (hq.continuous.continuousAt.preimage_mem_nhds ?_)
      change K ∈ 𝓝 (Quotient.mk (orbitRel G Y) (g • y))
      rwa [quotient_mk_orbitRel_smul]
  -- the map on `Gy × I ∪ Y' × {0, 1}`, where `Y' = C`
  let P : SubMulAction G Y := ⟨C, fun g {z} hz ↦ hCG g z hz⟩
  have : ContinuousSMul G P := inferInstance
  have : ContinuousSMul G (P × I) := continuousSMul_homotopyAction
  have : MetrizableSpace P := IsEmbedding.subtypeVal.metrizableSpace
  let A : Set P := Subtype.val ⁻¹' orbit G y
  have hA : IsClosed A := horb.preimage continuous_subtype_val
  have hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A := fun g x hx ↦ by
    change g • (x : Y) ∈ orbit G y
    obtain ⟨k, hk⟩ := hx
    exact ⟨g * k, (mul_smul g k y).trans (congrArg (g • ·) hk)⟩
  let f : P × I → Y := fun p ↦ if p.2 = 0 then p.1 else ρ p.1
  have h01 : (1 : I) ≠ 0 := one_ne_zero
  have hB : IsClosed ({0, 1} : Set I) := (finite_singleton _).insert _ |>.isClosed
  have hfc : ContinuousOn f (univ ×ˢ ({0, 1} : Set I)) := by
    have h0 : ContinuousOn f (univ ×ˢ ({0} : Set I)) := by
      refine (continuous_subtype_val.comp continuous_fst).continuousOn.congr ?_
      rintro ⟨p, t⟩ ⟨-, ht⟩
      exact ite_eq_left ht
    have h1 : ContinuousOn f (univ ×ˢ ({1} : Set I)) := by
      have h2 : ContinuousOn (fun p : P × I ↦ ρ p.1) univ :=
        hρc.comp (continuous_subtype_val.comp continuous_fst).continuousOn fun p _ ↦ hCN p.1.2
      refine (h2.mono (subset_univ _)).congr ?_
      rintro ⟨p, t⟩ ⟨-, ht⟩
      exact ite_eq_right (by rw [show t = 1 from ht]; exact h01)
    have := h0.union_of_isClosed h1 (isClosed_univ.prod isClosed_singleton)
      (isClosed_univ.prod isClosed_singleton)
    rwa [← prod_union, ← insert_eq] at this
  obtain ⟨F₀, hF₀G, hF₀A, hF₀B⟩ := exists_equivariant_homotopy_data (Y := Y) hA hAi hB
    (⟨fun p ↦ p.1.1.1, by fun_prop⟩ : C(A × I, Y)) (fun g a t ↦ rfl) f hfc
    (fun g x t _ ↦ by
      by_cases ht : t = 0
      · exact (ite_eq_left ht).trans (congrArg (g • ·) (ite_eq_left ht).symm)
      · exact (ite_eq_right ht).trans ((hρG g x (hCN x.2)).trans
          (congrArg (g • ·) (ite_eq_right ht).symm)))
    (fun a t _ ↦ by
      by_cases ht : t = 0
      · exact (ite_eq_left ht).symm
      · exact ((ite_eq_right ht).trans (hρo _ a.2)).symm)
  -- its extension to a neighbourhood
  have hPdim : HasCoveringDimLE (P × I) (n + 1) :=
    (IsEmbedding.subtypeVal.hasCoveringDimLE hdim).prod_Icc_of_paracompact 0 1
  have hstab : ∀ p : P × I, stabilizer G p = stabilizer G (p.1 : Y) := fun p ↦
    (stabilizer_homotopyAction G p).trans (SubMulAction.stabilizer_of_subMul p.1)
  have hPfin : (range (orbitTypeOf G : P × I → OrbitType G)).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, congrArg OrbitType.mk (hstab p).symm⟩
  obtain ⟨U, hU, hAU, hUG, F, hFG, hFA⟩ := exists_equivariant_extension_near hG hPdim hPfin
    (isClosed_homotopyDomain hA hB) (smul_mem_homotopyDomain hAi _)
    (fun p _ ↦ by rw [hstab p]; exact hY p.1) F₀ hF₀G
  -- the points whose whole path stays in `O`
  let Q : Set P := {p | ∀ t : I, ∃ h : (p, t) ∈ U, F ⟨(p, t), h⟩ ∈ O}
  have hQ : IsOpen Q := by
    have hU' : IsOpen (Subtype.val '' (F ⁻¹' O)) :=
      hU.isOpenMap_subtype_val _ (hO.preimage F.continuous)
    have : Q = {p | ∀ t ∈ (univ : Set I), (p, t) ∈ Subtype.val '' (F ⁻¹' O)} := by
      ext p
      refine ⟨fun h t _ ↦ ?_, fun h t ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := h t
        exact ⟨⟨_, h1⟩, h2, rfl⟩
      · obtain ⟨⟨z, hz⟩, h1, rfl⟩ := h t (mem_univ t)
        exact ⟨hz, h1⟩
    rw [this, isOpen_iff_mem_nhds]
    intro p hp
    exact isCompact_univ.eventually_forall_of_forall_eventually fun t ht ↦
      hU'.mem_nhds (hp t ht)
  have hdomA : ∀ (p : P) (t : I), p ∈ A → (p, t) ∈ homotopyDomain A ({0, 1} : Set I) :=
    fun p t hp ↦ Or.inl ⟨hp, mem_univ t⟩
  let W : Set Y := Subtype.val '' Q ∩ interior C
  have hWC : W ⊆ C := fun z hz ↦ interior_subset hz.2
  have hWQ : ∀ z (hz : z ∈ W), (⟨z, hWC hz⟩ : P) ∈ Q := fun z hz ↦ by
    obtain ⟨p, hp, hpz⟩ := hz.1
    exact (Subtype.ext hpz : p = ⟨z, _⟩) ▸ hp
  let h : Y × I → Y := fun q ↦
    if hq : ∃ hz : q.1 ∈ C, ((⟨q.1, hz⟩ : P), q.2) ∈ U then F ⟨_, hq.choose_spec⟩ else q.1
  have hh : ∀ (p : P) (t : I) (hp : (p, t) ∈ U), h (p, t) = F ⟨(p, t), hp⟩ := fun p t hp ↦
    dite_eq_left (c := ∃ hz : (p : Y) ∈ C, ((⟨p, hz⟩ : P), t) ∈ U) ⟨p.2, hp⟩
  have horbA : ∀ z (hz : z ∈ orbit G y), ∀ t, h (z, t) = z := fun z hz t ↦ by
    have hzC : z ∈ C := interior_subset (hyC hz)
    have hd := hdomA ⟨z, hzC⟩ t hz
    rw [hh ⟨z, hzC⟩ t (hAU hd)]
    exact (hFA ⟨_, hd⟩).trans (hF₀A ⟨⟨z, hzC⟩, hz⟩ t)
  refine ⟨W, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, horbA, ?_⟩
  · obtain ⟨V, hV, hVQ⟩ := isOpen_induced_iff.1 hQ
    have : W = V ∩ interior C := by
      ext z
      refine ⟨fun hz ↦ ⟨?_, hz.2⟩, fun hz ↦ ⟨⟨⟨z, interior_subset hz.2⟩, ?_, rfl⟩, hz.2⟩⟩
      · have : (⟨z, hWC hz⟩ : P) ∈ Subtype.val ⁻¹' V := hVQ ▸ hWQ z hz
        exact this
      · rw [← hVQ]
        exact hz.1
    rw [this]
    exact hV.inter isOpen_interior
  · rintro g z hz
    refine ⟨⟨g • ⟨z, hWC hz⟩, fun t ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hWQ z hz t
      refine ⟨hUG g _ h1, ?_⟩
      have := hFG g ⟨_, h1⟩
      exact (congrArg (· ∈ O) this).mpr (hOG g _ h2)
    · have h1 : g • interior C ⊆ interior C := by
        refine interior_maximal ?_ (isOpen_interior.smul g)
        rintro _ ⟨x, hx, rfl⟩
        exact hCG g x (interior_subset hx)
      exact h1 (smul_mem_smul_set hz.2)
  · refine ⟨⟨⟨y, interior_subset (hyC (mem_orbit_self y))⟩, fun t ↦ ?_, rfl⟩,
      hyC (mem_orbit_self y)⟩
    have hd := hdomA ⟨y, interior_subset (hyC (mem_orbit_self y))⟩ t (mem_orbit_self y)
    refine ⟨hAU hd, ?_⟩
    rw [← hh]
    exact (congrArg (· ∈ O) (horbA y (mem_orbit_self y) t)).mpr hyO
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (W ×ˢ (univ : Set I)).domRestrict h = fun q ↦
        F ⟨(⟨q.1.1, hWC q.2.1⟩, q.1.2), (hWQ _ q.2.1 _).choose⟩ :=
      funext fun q ↦ hh ⟨q.1.1, hWC q.2.1⟩ q.1.2 _
    rw [this]
    fun_prop
  · intro w hw t
    obtain ⟨h1, h2⟩ := hWQ w hw t
    exact (congrArg (· ∈ O) (hh ⟨w, hWC hw⟩ t h1)).mpr h2
  · intro w hw
    have hd : ((⟨w, hWC hw⟩ : P), (0 : I)) ∈ homotopyDomain A ({0, 1} : Set I) :=
      Or.inr ⟨mem_univ _, Or.inl rfl⟩
    refine (hh ⟨w, hWC hw⟩ 0 (hAU hd)).trans ((hFA ⟨_, hd⟩).trans
      ((hF₀B ⟨w, hWC hw⟩ 0 (Or.inl rfl)).trans (ite_eq_left rfl)))
  · intro w hw
    have hd : ((⟨w, hWC hw⟩ : P), (1 : I)) ∈ homotopyDomain A ({0, 1} : Set I) :=
      Or.inr ⟨mem_univ _, Or.inr rfl⟩
    have : h (w, 1) = ρ w := (hh ⟨w, hWC hw⟩ 1 (hAU hd)).trans ((hFA ⟨_, hd⟩).trans
      ((hF₀B ⟨w, hWC hw⟩ 1 (Or.inr rfl)).trans (ite_eq_right h01)))
    rw [this]
    exact (hρ w (hCN (hWC hw))).1
  · intro g w hw t
    obtain ⟨h1, -⟩ := hWQ w hw t
    exact (hh (g • ⟨w, hWC hw⟩) t (hUG g _ h1)).trans ((hFG g ⟨_, h1⟩).trans
      (congrArg (g • ·) (hh ⟨w, hWC hw⟩ t h1).symm))

end Lie

end TopComb
