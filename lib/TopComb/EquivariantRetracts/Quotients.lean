module

public import TopComb.EquivariantRetracts.Characterization
public import TopComb.EquivariantRetracts.FiniteComplex
public import TopComb.GCW.Quotient
public import TopComb.TransformationGroups.SigmaSpaceAdjunction

/-!
# Quotients of compact `G`-ENRs

Let `G` be a compact Lie group, `X` a `G`-ENR and `A` a closed invariant subspace of `X` which is a
`G`-ENR.

* `TopComb.IsGENR.exists_deformation_near`: a neighbourhood of `A` deforms equivariantly into `A`,
  relative to `A`, inside any given invariant neighbourhood of `A`.
* `TopComb.IsGENR.collapse`: if `X` is compact, then the quotient `X/A` is a `G`-ENR.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace unitInterval

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

attribute [local instance] homotopyAction

/-- **Deformation of a neighbourhood.** Let `A` be a closed invariant subspace of a `G`-ENR `X`
which is a `G`-ENR, and `O` an invariant open neighbourhood of `A`. Then there are an invariant open
neighbourhood `W ⊆ O` of `A` and an equivariant homotopy `h : W × I → O` with `h(w, 0) = w`,
`h(w, 1) ∈ A`, which is constant on `A`. -/
theorem IsGENR.exists_deformation_near (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type*} [TopologicalSpace X] [MulAction G X] (hX : IsGENR G X) (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) (hAG : IsGENR G A) {O : Set X} (hO : IsOpen O)
    (hOG : ∀ g : G, ∀ z ∈ O, g • z ∈ O) (hAO : (A : Set X) ⊆ O) :
    ∃ (W : Set X) (h : X × I → X), IsOpen W ∧ (∀ g : G, ∀ z ∈ W, g • z ∈ W) ∧ (A : Set X) ⊆ W ∧
      ContinuousOn h (W ×ˢ univ) ∧ (∀ w ∈ W, ∀ t, h (w, t) ∈ O) ∧ (∀ w ∈ W, h (w, 0) = w) ∧
      (∀ w ∈ W, h (w, 1) ∈ A) ∧ (∀ z ∈ A, ∀ t, h (z, t) = z) ∧
      ∀ g : G, ∀ w ∈ W, ∀ t, h (g • w, t) = g • h (w, t) := by
  classical
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  obtain ⟨n, hdim⟩ := hX.isENR.exists_hasCoveringDimLE
  have hfin := hX.finite_range_orbitTypeOf hG
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  -- a retraction `ρ` of an invariant neighbourhood `N₀` onto `A`
  obtain ⟨N₀, hN₀, hAN₀, hN₀G, r, hrG, hrA⟩ := exists_equivariant_extension_near (Y := A) hG hdim
    hfin hA (fun g x hx => A.smul_mem g hx) (fun x _ => (hAG.fixedPoints _).isENR)
    (ContinuousMap.id _) fun _ _ => rfl
  let ρ : X → X := fun z ↦ if h : z ∈ N₀ then r ⟨z, h⟩ else z
  have hρ : ∀ z (hz : z ∈ N₀), ρ z = r ⟨z, hz⟩ := fun z hz ↦ dite_eq_left hz
  have hρc : ContinuousOn ρ N₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : N₀.domRestrict ρ = fun z ↦ (r z : X) := funext fun z ↦ hρ z z.2
    rw [this]
    fun_prop
  have hρG : ∀ g : G, ∀ z ∈ N₀, ρ (g • z) = g • ρ z := fun g z hz ↦ by
    rw [hρ _ (hN₀G g z hz), hρ z hz]
    exact congrArg Subtype.val (hrG g ⟨z, hz⟩)
  have hρo : ∀ z ∈ A, ρ z = z := fun z hz ↦
    (hρ z (hAN₀ hz)).trans (congrArg Subtype.val (hrA ⟨z, hz⟩))
  -- a closed invariant neighbourhood `C ⊆ N₀` of `A`
  obtain ⟨C, hC, hCG, hCN, hyC⟩ : ∃ C : Set X, IsClosed C ∧ (∀ g : G, ∀ z ∈ C, g • z ∈ C) ∧
      C ⊆ N₀ ∧ (A : Set X) ⊆ interior C := by
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
    have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G X)) :=
      MulAction.isOpenQuotientMap_quotientMk
    have hopen : IsOpen (Quotient.mk (orbitRel G X) '' N₀) := hq.isOpenMap _ hN₀
    have hsat : ∀ {S : Set X}, (∀ g : G, ∀ z ∈ S, g • z ∈ S) →
        ∀ z, Quotient.mk (orbitRel G X) z ∈ Quotient.mk (orbitRel G X) '' S → z ∈ S := by
      rintro S hS z ⟨z', hz', h⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • z = z' := Quotient.exact h
      simpa [← hg] using hS g⁻¹ _ hz'
    have hcl : IsClosed (Quotient.mk (orbitRel G X) '' (A : Set X)) := by
      rw [← hq.isQuotientMap.isClosed_preimage]
      convert hA using 1
      exact Subset.antisymm (fun z hz ↦ hsat (fun g z hz ↦ A.smul_mem g hz) z hz)
        (subset_preimage_image _ _)
    obtain ⟨V, hV, hAV, hVN⟩ := normal_exists_closure_subset hcl hopen (image_mono hAN₀)
    refine ⟨Quotient.mk (orbitRel G X) ⁻¹' closure V, isClosed_closure.preimage hq.continuous,
      fun g z hz ↦ ?_, fun z hz ↦ hsat hN₀G z (hVN hz), fun z hz ↦ ?_⟩
    · rw [mem_preimage, quotient_mk_orbitRel_smul]
      exact hz
    · exact interior_maximal (preimage_mono subset_closure) (hV.preimage hq.continuous)
        (hAV ⟨z, hz, rfl⟩)
  -- the map on `A × I ∪ C × {0, 1}`
  let P : SubMulAction G X := ⟨C, fun g {z} hz ↦ hCG g z hz⟩
  have : ContinuousSMul G P := inferInstance
  have : ContinuousSMul G (P × I) := continuousSMul_homotopyAction
  have : MetrizableSpace P := IsEmbedding.subtypeVal.metrizableSpace
  let A' : Set P := Subtype.val ⁻¹' (A : Set X)
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hAi : ∀ g : G, ∀ x ∈ A', g • x ∈ A' := fun g x hx ↦ A.smul_mem g hx
  let f : P × I → X := fun p ↦ if p.2 = 0 then p.1 else ρ p.1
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
  obtain ⟨F₀, hF₀G, hF₀A, hF₀B⟩ := exists_equivariant_homotopy_data (Y := X) hA' hAi hB
    (⟨fun p ↦ p.1.1.1, by fun_prop⟩ : C(A' × I, X)) (fun g a t ↦ rfl) f hfc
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
  have hstab : ∀ p : P × I, stabilizer G p = stabilizer G (p.1 : X) := fun p ↦
    (stabilizer_homotopyAction G p).trans (SubMulAction.stabilizer_of_subMul p.1)
  have hPfin : (range (orbitTypeOf G : P × I → OrbitType G)).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, congrArg OrbitType.mk (hstab p).symm⟩
  obtain ⟨U, hU, hAU, hUG, F, hFG, hFA⟩ := exists_equivariant_extension_near hG hPdim hPfin
    (isClosed_homotopyDomain hA' hB) (smul_mem_homotopyDomain hAi _)
    (fun p _ ↦ (hX.fixedPoints _).isENR) F₀ hF₀G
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
  have hdomA : ∀ (p : P) (t : I), p ∈ A' → (p, t) ∈ homotopyDomain A' ({0, 1} : Set I) :=
    fun p t hp ↦ Or.inl ⟨hp, mem_univ t⟩
  let W : Set X := Subtype.val '' Q ∩ interior C
  have hWC : W ⊆ C := fun z hz ↦ interior_subset hz.2
  have hWQ : ∀ z (hz : z ∈ W), (⟨z, hWC hz⟩ : P) ∈ Q := fun z hz ↦ by
    obtain ⟨p, hp, hpz⟩ := hz.1
    exact (Subtype.ext hpz : p = ⟨z, _⟩) ▸ hp
  let h : X × I → X := fun q ↦
    if hq : ∃ hz : q.1 ∈ C, ((⟨q.1, hz⟩ : P), q.2) ∈ U then F ⟨_, hq.choose_spec⟩ else q.1
  have hh : ∀ (p : P) (t : I) (hp : (p, t) ∈ U), h (p, t) = F ⟨(p, t), hp⟩ := fun p t hp ↦
    dite_eq_left (c := ∃ hz : (p : X) ∈ C, ((⟨p, hz⟩ : P), t) ∈ U) ⟨p.2, hp⟩
  have horbA : ∀ z (hz : z ∈ A), ∀ t, h (z, t) = z := fun z hz t ↦ by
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
    · have h1 : (g • ·) '' interior C ⊆ interior C := by
        refine interior_maximal ?_ ((Homeomorph.smul g).isOpenMap _ isOpen_interior)
        rintro _ ⟨x, hx, rfl⟩
        exact hCG g x (interior_subset hx)
      exact h1 ⟨z, hz.2, rfl⟩
  · intro y hy
    refine ⟨⟨⟨y, interior_subset (hyC hy)⟩, fun t ↦ ?_, rfl⟩, hyC hy⟩
    have hd := hdomA ⟨y, interior_subset (hyC hy)⟩ t hy
    refine ⟨hAU hd, ?_⟩
    rw [← hh]
    exact (congrArg (· ∈ O) (horbA y hy t)).mpr (hAO hy)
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
    have hd : ((⟨w, hWC hw⟩ : P), (0 : I)) ∈ homotopyDomain A' ({0, 1} : Set I) :=
      Or.inr ⟨mem_univ _, Or.inl rfl⟩
    refine (hh ⟨w, hWC hw⟩ 0 (hAU hd)).trans ((hFA ⟨_, hd⟩).trans
      ((hF₀B ⟨w, hWC hw⟩ 0 (Or.inl rfl)).trans (ite_eq_left rfl)))
  · intro w hw
    have hd : ((⟨w, hWC hw⟩ : P), (1 : I)) ∈ homotopyDomain A' ({0, 1} : Set I) :=
      Or.inr ⟨mem_univ _, Or.inr rfl⟩
    have : h (w, 1) = ρ w := (hh ⟨w, hWC hw⟩ 1 (hAU hd)).trans ((hFA ⟨_, hd⟩).trans
      ((hF₀B ⟨w, hWC hw⟩ 1 (Or.inr rfl)).trans (ite_eq_right h01)))
    rw [this, hρ w (hCN (hWC hw))]
    exact (r _).2
  · intro g w hw t
    obtain ⟨h1, -⟩ := hWQ w hw t
    exact (hh (g • ⟨w, hWC hw⟩) t (hUG g _ h1)).trans
      ((hFG g ⟨_, h1⟩).trans (congrArg (g • ·) (hh ⟨w, hWC hw⟩ t h1).symm))

omit [TopologicalSpace G] [CompactSpace G] in
/-- The quotient map `X ⊔ pt → X/A` is a quotient map, and remains one after taking the product with
the unit interval, if `X` is compact and `X/A` is Hausdorff. -/
private theorem isQuotientMap_collapse_prod {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (A : SubMulAction G X) [T2Space (Collapse A)] :
    IsQuotientMap fun q : (X ⊕ Unit) × I ↦
      ((Sum.elim (Collapse.mk A) (fun _ ↦ Collapse.pt A) q.1 : Collapse A), q.2) := by
  have hc : Continuous fun q : (X ⊕ Unit) × I ↦
      ((Sum.elim (Collapse.mk A) (fun _ ↦ Collapse.pt A) q.1 : Collapse A), q.2) :=
    ((Collapse.continuous_mk.sumElim continuous_const).comp continuous_fst).prodMk continuous_snd
  refine hc.isClosedMap.isQuotientMap hc ?_
  rintro ⟨z, t⟩
  rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
  exacts [⟨(.inl x, t), rfl⟩, ⟨(.inr (), t), rfl⟩]

/-- **Quotients of compact `G`-ENRs.** Let `X` be a compact `G`-ENR, for a compact Lie group `G`,
and `A` a closed invariant subspace which is a `G`-ENR. Then `X/A` is a `G`-ENR. -/
theorem IsGENR.collapse (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction G X] (hX : IsGENR G X)
    (A : SubMulAction G X) (hA : IsClosed (A : Set X)) (hAG : IsGENR G A) :
    IsGENR G (Collapse A) := by
  classical
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  have := hX.isENR.separableSpace
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  obtain ⟨n, hdim⟩ := hX.isENR.exists_hasCoveringDimLE
  have hfin := hX.finite_range_orbitTypeOf hG
  have : T2Space (Collapse A) := AdjunctionSpace.t2Space hA continuous_const
  have hq := isQuotientMap_collapse_prod A
  have hsurj : Function.Surjective
      (Sum.elim (Collapse.mk A) (fun _ : Unit ↦ Collapse.pt A)) := fun z ↦ by
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    exacts [⟨.inl x, rfl⟩, ⟨.inr (), rfl⟩]
  have hcont : Continuous (Sum.elim (Collapse.mk A) (fun _ : Unit ↦ Collapse.pt A)) :=
    Collapse.continuous_mk.sumElim continuous_const
  have : CompactSpace (Collapse A) := ⟨by
    rw [← hsurj.range_eq]
    exact isCompact_range hcont⟩
  have : SecondCountableTopology (Collapse A) :=
    secondCountableTopology_of_surjective hcont hsurj
  have : MetrizableSpace (Collapse A) := inferInstance
  have hstab : ∀ x ∉ A, stabilizer G (Collapse.mk A x) = stabilizer G x := fun x hx ↦ by
    ext g
    exact ⟨fun h ↦ ((Collapse.mk_eq_mk_iff hx).1 (Eq.symm h)).symm,
      fun h ↦ congrArg (Collapse.mk A) h⟩
  refine isGENR_of_isLocallyOrbitContractible hG (n := n) ?_ ?_ ?_
  · -- the covering dimension
    obtain ⟨F, hF, hFA, hFU⟩ : ∃ F : ℕ → Set X, (∀ k, IsClosed (F k)) ∧
        (∀ k, F k ⊆ (A : Set X)ᶜ) ∧ ⋃ k, F k = (A : Set X)ᶜ := by
      let _ := metrizableSpaceMetric X
      obtain ⟨F, h1, h2, h3, -⟩ := hA.isOpen_compl.exists_iUnion_isClosed
      exact ⟨F, h1, h2, h3⟩
    refine hasCoveringDimLE_of_countable_isClosed_cover
      (F := fun k : Option ℕ ↦ k.elim {Collapse.pt A} fun k ↦ Collapse.mk A '' F k) ?_ ?_ ?_
    · rintro (_ | k)
      · exact isClosed_singleton
      · exact Collapse.continuous_mk.isClosedMap _ (hF k)
    · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      · by_cases hx : x ∈ A
        · exact ⟨none, Collapse.mk_of_mem hx⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (hFU.symm.subset (show x ∈ (A : Set X)ᶜ from hx))
          exact ⟨some k, x, hk, rfl⟩
      · exact ⟨none, rfl⟩
    · rintro (_ | k)
      · change HasCoveringDimLE ({Collapse.pt A} : Set (Collapse A)) n
        exact ((IsEmbedding.of_subsingleton fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)))
          |>.hasCoveringDimLE (hasCoveringDimLE_euclideanSpace 0)).mono (Nat.zero_le _)
      · have : CompactSpace (F k) := isCompact_iff_compactSpace.1 (hF k).isCompact
        let e : F k → Collapse.mk A '' F k := fun x ↦ ⟨Collapse.mk A x, x, x.2, rfl⟩
        have he : IsHomeomorph e := by
          refine (isHomeomorph_iff_continuous_bijective).2 ⟨(Collapse.continuous_mk.comp
            continuous_subtype_val).subtype_mk _, fun x y hxy ↦ Subtype.ext
              ((Collapse.mk_eq_mk_iff (hFA k x.2)).1 (congrArg Subtype.val hxy)), ?_⟩
          rintro ⟨_, x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
        exact he.homeomorph.symm.isEmbedding.hasCoveringDimLE
          (IsEmbedding.subtypeVal.hasCoveringDimLE hdim)
  · -- the orbit types
    refine (hfin.insert (orbitTypeOf G (Collapse.pt A))).subset ?_
    rintro _ ⟨z, rfl⟩
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · by_cases hx : x ∈ A
      · exact .inl (congrArg _ (Collapse.mk_of_mem hx))
      · exact .inr ⟨x, congrArg OrbitType.mk (hstab x hx).symm⟩
    · exact .inl rfl
  · -- the contractions to orbits
    have key : ∀ (W : Set X) (V : Set (Collapse A)) (h : X × I → X), IsOpen W → IsOpen V →
        (∀ x, Collapse.mk A x ∈ V → x ∈ W) → ContinuousOn h (W ×ˢ univ) →
        (∀ z ∈ A, ∀ t, h (z, t) = z) → ∃ k : Collapse A × I → Collapse A,
          (∀ x t, k (Collapse.mk A x, t) = Collapse.mk A (h (x, t))) ∧
          (∀ t, k (Collapse.pt A, t) = Collapse.pt A) ∧ ContinuousOn k (V ×ˢ univ) := by
      intro W V h hW hV hVW hh hhA
      let H : (X ⊕ Unit) × I → Collapse A := fun p ↦
        Sum.elim (fun x ↦ Collapse.mk A (h (x, p.2))) (fun _ ↦ Collapse.pt A) p.1
      let k : Collapse A × I → Collapse A := fun p ↦ H ((hsurj p.1).choose, p.2)
      have hk1 : ∀ x t, k (Collapse.mk A x, t) = Collapse.mk A (h (x, t)) := fun x t ↦ by
        have hs := (hsurj (Collapse.mk A x)).choose_spec
        change H ((hsurj (Collapse.mk A x)).choose, t) = _
        generalize (hsurj (Collapse.mk A x)).choose = s at hs
        by_cases hx : x ∈ A
        · rw [hhA x hx, Collapse.mk_of_mem hx]
          rcases s with s | s
          · have hs' : s ∈ A := Collapse.mk_eq_pt_iff.1 (hs.trans (Collapse.mk_of_mem hx))
            change Collapse.mk A (h (s, t)) = _
            rw [hhA s hs', Collapse.mk_of_mem hs']
          · rfl
        · rcases s with s | s
          · rw [show x = s from (Collapse.mk_eq_mk_iff hx).1 (Eq.symm hs)]
            rfl
          · exact absurd (Collapse.mk_eq_pt_iff.1 (Eq.symm hs)) hx
      have hk2 : ∀ t, k (Collapse.pt A, t) = Collapse.pt A := fun t ↦ by
        have hs := (hsurj (Collapse.pt A)).choose_spec
        change H ((hsurj (Collapse.pt A)).choose, t) = _
        generalize (hsurj (Collapse.pt A)).choose = s at hs
        rcases s with s | s
        · have hs' : s ∈ A := Collapse.mk_eq_pt_iff.1 hs
          change Collapse.mk A (h (s, t)) = _
          rw [hhA s hs', Collapse.mk_of_mem hs']
        · rfl
      refine ⟨k, hk1, hk2, ?_⟩
      have hO : IsOpen (V ×ˢ (univ : Set I)) := hV.prod isOpen_univ
      rw [continuousOn_iff_continuous_domRestrict, (hq.restrictPreimage_isOpen hO).continuous_iff,
        continuous_iff_continuousAt]
      rintro ⟨⟨x | u, t⟩, hx⟩
      · have hxW : x ∈ W := hVW x hx.1
        have h1 : ContinuousAt H (.inl x, t) := by
          have he : IsOpenEmbedding (Prod.map (Sum.inl : X → X ⊕ Unit) (id : I → I)) :=
            IsOpenEmbedding.inl.prodMap .id
          refine (he.continuousAt_iff (x := (x, t))).1 ?_
          exact Collapse.continuous_mk.continuousAt.comp
            (hh.continuousAt ((hW.prod isOpen_univ).mem_nhds ⟨hxW, mem_univ _⟩))
        refine (ContinuousAt.comp (f := Subtype.val) (x := ⟨(Sum.inl x, t), hx⟩)
          h1 continuousAt_subtype_val).congr (.of_forall ?_)
        rintro ⟨⟨y | y, s⟩, hy⟩
        exacts [(hk1 y s).symm, (hk2 s).symm]
      · have h1 : ContinuousAt H (.inr u, t) := by
          have he : IsOpenEmbedding (Prod.map (Sum.inr : Unit → X ⊕ Unit) (id : I → I)) :=
            IsOpenEmbedding.inr.prodMap .id
          exact (he.continuousAt_iff (x := (u, t))).1 continuousAt_const
        refine (ContinuousAt.comp (f := Subtype.val) (x := ⟨(Sum.inr u, t), hx⟩)
          h1 continuousAt_subtype_val).congr (.of_forall ?_)
        rintro ⟨⟨y | y, s⟩, hy⟩
        exacts [(hk1 y s).symm, (hk2 s).symm]
    have hopen : ∀ {V : Set (Collapse A)}, IsOpen (Collapse.mk A ⁻¹' V) → IsOpen V := fun h ↦ by
      rw [← isClosed_compl_iff] at h ⊢
      exact Collapse.isClosed_iff.2 h
    have hAG' : ∀ (g : G), ∀ x ∉ A, g • x ∉ A := fun g x hx h ↦ hx (by
      simpa using A.smul_mem g⁻¹ h)
    intro y O hO hOG hyO
    have hO' : IsOpen (Collapse.mk A ⁻¹' O) := hO.preimage Collapse.continuous_mk
    by_cases hy : y = Collapse.pt A
    · -- near the base point
      subst hy
      obtain ⟨W, h, hW, hWG, hAW, hh, hhO, hh0, hh1, hhA, hhG⟩ := hX.exists_deformation_near hG A hA
        hAG hO' (fun g z hz ↦ hOG g _ hz) fun z hz ↦
          Set.mem_of_eq_of_mem (s := O) (Collapse.mk_of_mem hz) hyO
      have hVW : ∀ x, Collapse.mk A x ∈ Collapse.mk A '' W ∪ {Collapse.pt A} → x ∈ W := by
        rintro x (⟨x', hx', hxx⟩ | hx)
        · by_cases hx : x ∈ A
          · exact hAW hx
          · exact (Collapse.mk_eq_mk_iff hx).1 hxx.symm ▸ hx'
        · exact hAW (Collapse.mk_eq_pt_iff.1 hx)
      have hV : IsOpen (Collapse.mk A '' W ∪ {Collapse.pt A}) := hopen (by
        convert hW using 1
        exact Subset.antisymm (fun x hx ↦ hVW x hx) fun x hx ↦ .inl ⟨x, hx, rfl⟩)
      obtain ⟨k, hk1, hk2, hk⟩ := key W _ h hW hV hVW hh hhA
      refine ⟨_, k, hV, ?_, .inr rfl, hk, ?_, ?_, ?_, ?_, ?_⟩
      · rintro g _ (⟨x, hx, rfl⟩ | rfl)
        exacts [.inl ⟨g • x, hWG g x hx, rfl⟩, .inr rfl]
      · rintro _ (⟨x, hx, rfl⟩ | rfl) t
        · rw [hk1]
          exact hhO x hx t
        · rw [hk2]
          exact hyO
      · rintro _ (⟨x, hx, rfl⟩ | rfl)
        exacts [(hk1 x 0).trans (congrArg _ (hh0 x hx)), hk2 0]
      · rintro _ (⟨x, hx, rfl⟩ | rfl)
        · rw [hk1, Collapse.mk_of_mem (hh1 x hx)]
          exact mem_orbit_self _
        · rw [hk2]
          exact mem_orbit_self _
      · rintro _ ⟨g, rfl⟩ t
        exact hk2 t
      · rintro g _ (⟨x, hx, rfl⟩ | rfl) t
        · refine (hk1 (g • x) t).trans ?_
          rw [hhG g x hx, hk1]
          rfl
        · exact (hk2 t).trans (congrArg (g • ·) (hk2 t)).symm
    · -- near the other points
      obtain ⟨x, rfl⟩ := (Collapse.mk_or_pt y).resolve_right hy
      have hx : x ∉ A := fun h ↦ hy (Collapse.mk_of_mem h)
      obtain ⟨W, h, hW, hWG, hxW, hh, hhO, hh0, hh1, hhx, hhG⟩ := hX.isLocallyOrbitContractible hG x
        (Collapse.mk A ⁻¹' O ∩ (A : Set X)ᶜ) (hO'.inter hA.isOpen_compl)
        (fun g z hz ↦ ⟨hOG g _ hz.1, hAG' g z hz.2⟩) ⟨hyO, hx⟩
      have hWA : ∀ w ∈ W, w ∉ A := fun w hw ↦ (hh0 w hw ▸ hhO w hw 0).2
      have hVW : ∀ x, Collapse.mk A x ∈ Collapse.mk A '' W → x ∈ W := by
        rintro x ⟨x', hx', hxx⟩
        exact (Collapse.mk_eq_mk_iff (hWA x' hx')).1 hxx ▸ hx'
      have hV : IsOpen (Collapse.mk A '' W) := hopen (by
        convert hW using 1
        exact Subset.antisymm (fun x hx ↦ hVW x hx) fun x hx ↦ ⟨x, hx, rfl⟩)
      let h' : X × I → X := fun p ↦ if p.1 ∈ A then p.1 else h p
      have hh' : ∀ w ∉ A, ∀ t, h' (w, t) = h (w, t) := fun w hw t ↦ ite_eq_right hw
      obtain ⟨k, hk1, hk2, hk⟩ := key W _ h' hW hV hVW
        (hh.congr fun p hp ↦ hh' p.1 (hWA _ hp.1) p.2) fun z hz t ↦ ite_eq_left hz
      refine ⟨_, k, hV, ?_, ⟨x, hxW, rfl⟩, hk, ?_, ?_, ?_, ?_, ?_⟩
      · rintro g _ ⟨x, hx, rfl⟩
        exact ⟨g • x, hWG g x hx, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩ t
        rw [hk1, hh' w (hWA w hw)]
        exact (hhO w hw t).1
      · rintro _ ⟨w, hw, rfl⟩
        rw [hk1, hh' w (hWA w hw), hh0 w hw]
      · rintro _ ⟨w, hw, rfl⟩
        rw [hk1, hh' w (hWA w hw)]
        obtain ⟨g, hg⟩ := hh1 w hw
        exact ⟨g, congrArg (Collapse.mk A) hg⟩
      · rintro _ ⟨g, rfl⟩ t
        refine (hk1 (g • x) t).trans ?_
        rw [hh' _ (hAG' g x hx), hhx _ ⟨g, rfl⟩]
        rfl
      · rintro g _ ⟨w, hw, rfl⟩ t
        refine (hk1 (g • w) t).trans ?_
        rw [hh' _ (hAG' g w (hWA w hw)), hhG g w hw, hk1, hh' w (hWA w hw)]
        rfl

end TopComb
