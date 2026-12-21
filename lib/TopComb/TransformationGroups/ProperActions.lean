module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Covering.Quotient

/-!
# Proper actions

Proper actions of topological groups in the form of T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), Section I.3, pp. 27–29. An action of `G` on `X` is proper when
`θ : G × X → X × X`, `(g, x) ↦ (x, g x)`, is a proper map; Mathlib's `ProperSMul` uses the map
`(g, x) ↦ (g x, x)`, which differs from `θ` by the swap of the factors.

* `properSMul_iff_isProperMap_actionGraphMap`: the two definitions agree;
* `ProperSMul.isProperMap_smul_const`, `ProperSMul.isCompact_stabilizer`,
  `ProperSMul.isClosedEmbedding_ofQuotientStabilizer`, `ProperSMul.isClosed_orbit`: orbit maps
  `g ↦ g x` of a proper action are proper, isotropy groups are compact, `G ⧸ G_x → X` is a
  closed embedding onto the orbit, and orbits are closed;
* `properSMul_iff_isClosed_range_and_continuous`: a free action is proper exactly when the image
  `C` of `θ` is closed and `C → G`, `(x, g x) ↦ g`, is continuous;
* `properSMul_iff_forall_nhds_isCompact_closure`: for a locally compact Hausdorff group acting on
  a Hausdorff space, the action is proper exactly when every pair of points `x, y` has
  neighbourhoods `V, W` with `{g | g V ∩ W ≠ ∅}` relatively compact; for discrete groups
  (`properSMul_iff_forall_nhds_finite`) these sets are finite;
* `ProperSMul.finite_stabilizer`, `ProperSMul.exists_isOpen_disjoint_smul`,
  `isOpenEmbedding_subOrbitMap`: for a discrete group acting properly on a Hausdorff space,
  isotropy groups are finite, every point `x` has an open `G_x`-invariant neighbourhood `U` with
  `U ∩ g U = ∅` for `g ∉ G_x`, and `U / G_x → X / G` is an open embedding;
* `ProperSMul.isCoveringMap_quotientMk`: for a discrete group acting freely and properly on a
  Hausdorff space, the orbit map is a covering map.
-/

@[expose] public section

open Set Filter Topology MulAction Pointwise

namespace TopComb

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]

variable (G X) in
/-- The map `θ : G × X → X × X`, `(g, x) ↦ (x, g x)`, of tom Dieck, *Transformation Groups*,
p. 27. -/
def actionGraphMap (p : G × X) : X × X :=
  (p.2, p.1 • p.2)

omit [TopologicalSpace G] [TopologicalSpace X] in
@[simp]
theorem actionGraphMap_apply (g : G) (x : X) : actionGraphMap G X (g, x) = (x, g • x) :=
  rfl

/-- `ProperSMul` (properness of `(g, x) ↦ (g x, x)`) is properness of `θ`, `(g, x) ↦ (x, g x)`. -/
theorem properSMul_iff_isProperMap_actionGraphMap :
    ProperSMul G X ↔ IsProperMap (actionGraphMap G X) := by
  rw [properSMul_iff]
  have h : actionGraphMap G X =
      (Homeomorph.prodComm X X) ∘ fun p : G × X => (p.1 • p.2, p.2) := rfl
  have h' : (fun p : G × X => (p.1 • p.2, p.2)) =
      (Homeomorph.prodComm X X) ∘ actionGraphMap G X := rfl
  constructor
  · intro hp
    rw [h]
    exact (Homeomorph.prodComm X X).isProperMap.comp hp
  · intro hp
    rw [h']
    exact (Homeomorph.prodComm X X).isProperMap.comp hp

theorem continuous_actionGraphMap [ContinuousSMul G X] : Continuous (actionGraphMap G X) :=
  continuous_snd.prodMk continuous_smul

/-! ### Orbits of proper actions -/

/-- For a proper action, the orbit map `G → X`, `g ↦ g x`, is proper. -/
theorem ProperSMul.isProperMap_smul_const [ProperSMul G X] (x : X) :
    IsProperMap fun g : G => g • x := by
  have h := ProperSMul.isProperMap_smul_pair_set (G := G) (t := ({x} : Set X))
  have h' := (Homeomorph.prodUnique X ({x} : Set X)).isProperMap.comp
    (h.comp (Homeomorph.prodUnique G ({x} : Set X)).symm.isProperMap)
  convert h' using 1
  ext g
  rfl

/-- For a proper action, the isotropy groups are compact. -/
theorem ProperSMul.isCompact_stabilizer [ProperSMul G X] (x : X) :
    IsCompact (stabilizer G x : Set G) :=
  (ProperSMul.isProperMap_smul_const x).isCompact_preimage (isCompact_singleton (x := x))

/-- For a proper action, the orbits are closed. -/
theorem ProperSMul.isClosed_orbit [ProperSMul G X] (x : X) : IsClosed (orbit G x) :=
  (ProperSMul.isProperMap_smul_const x).isClosed_range

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- The image of `G ⧸ G_x → X`, `g G_x ↦ g x`, is the orbit `G x`. -/
theorem range_ofQuotientStabilizer (x : X) : range (ofQuotientStabilizer G x) = orbit G x := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ofQuotientStabilizer_mem_orbit G x q
  · rintro ⟨g, rfl⟩
    exact ⟨g, ofQuotientStabilizer_mk G x g⟩

theorem continuous_ofQuotientStabilizer [ContinuousSMul G X] (x : X) :
    Continuous (ofQuotientStabilizer G x) :=
  (QuotientGroup.isQuotientMap_mk (stabilizer G x)).continuous_iff.2
    (continuous_id.smul continuous_const)

/-- For a proper action, `G ⧸ G_x → X`, `g G_x ↦ g x`, is a closed embedding; its image is the
orbit `G x` (`MulAction.range_ofQuotientStabilizer`). -/
theorem ProperSMul.isClosedEmbedding_ofQuotientStabilizer [ProperSMul G X] (x : X) :
    IsClosedEmbedding (ofQuotientStabilizer G x) := by
  have hp : IsProperMap (ofQuotientStabilizer G x) :=
    isProperMap_of_comp_of_surj QuotientGroup.continuous_mk (continuous_ofQuotientStabilizer x)
      (ProperSMul.isProperMap_smul_const x) QuotientGroup.mk_surjective
  exact .of_continuous_injective_isClosedMap hp.continuous (injective_ofQuotientStabilizer G x)
    hp.isClosedMap

/-! ### Free proper actions -/

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem actionGraphMap_injective (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Function.Injective (actionGraphMap G X) := by
  rintro ⟨g, x⟩ ⟨g', x'⟩ h
  simp only [actionGraphMap_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : g'⁻¹ * g = 1 := hfree _ x (by rw [mul_smul, h, inv_smul_smul])
  rw [inv_mul_eq_one.mp this]

/-- A free action is proper exactly when the image `C` of `θ : (g, x) ↦ (x, g x)` is closed and
the map `C → G`, `(x, g x) ↦ g`, is continuous. -/
theorem properSMul_iff_isClosed_range_and_continuous [ContinuousSMul G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ProperSMul G X ↔ IsClosed (range (actionGraphMap G X)) ∧
      Continuous fun c : range (actionGraphMap G X) =>
        ((Equiv.ofInjective _ (actionGraphMap_injective hfree)).symm c).1 := by
  set e := Equiv.ofInjective _ (actionGraphMap_injective (G := G) (X := X) hfree)
  rw [properSMul_iff_isProperMap_actionGraphMap]
  constructor
  · intro hp
    have hce : IsClosedEmbedding (actionGraphMap G X) :=
      .of_continuous_injective_isClosedMap hp.continuous
        (actionGraphMap_injective hfree) hp.isClosedMap
    refine ⟨hp.isClosed_range, continuous_fst.comp ?_⟩
    refine hce.isEmbedding.continuous_iff.2 ?_
    have : actionGraphMap G X ∘ e.symm = Subtype.val := funext fun c => by
      simp [e, Equiv.apply_ofInjective_symm]
    rw [this]
    exact continuous_subtype_val
  · rintro ⟨hC, hφ⟩
    have hsymm : (e.symm : range (actionGraphMap G X) → G × X) =
        fun c => (((e.symm c).1, (c : X × X).1)) := by
      funext c
      refine Prod.ext rfl ?_
      have h := Equiv.apply_ofInjective_symm (actionGraphMap_injective (G := G) (X := X) hfree) c
      exact congrArg Prod.fst h
    let E : G × X ≃ₜ range (actionGraphMap G X) :=
      { e with
        continuous_toFun := continuous_actionGraphMap.subtype_mk _
        continuous_invFun := by
          change Continuous (e.symm : range (actionGraphMap G X) → G × X)
          rw [hsymm]
          exact hφ.prodMk (continuous_fst.comp continuous_subtype_val) }
    have hemb : IsEmbedding (actionGraphMap G X) := IsEmbedding.subtypeVal.comp E.isEmbedding
    exact (IsClosedEmbedding.mk hemb hC).isProperMap

/-! ### The neighbourhood criterion -/

/-- For a locally compact Hausdorff group `G` acting continuously on a Hausdorff space `X`, the
action is proper exactly when every pair of points `x, y` has neighbourhoods `V ∋ x`, `W ∋ y` such
that `{g | g V ∩ W ≠ ∅}` is relatively compact. -/
theorem properSMul_iff_forall_nhds_isCompact_closure [ContinuousSMul G X] [T2Space G]
    [WeaklyLocallyCompactSpace G] [T2Space X] :
    ProperSMul G X ↔ ∀ x y : X, ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 y,
      IsCompact (closure {g : G | (g • V ∩ W).Nonempty}) := by
  constructor
  · intro hP x y
    by_contra hcon
    push Not at hcon
    let F : Filter (G × X) :=
      comap (fun p : G × X => (p.1 • p.2, p.2)) (𝓝 (y, x)) ⊓ comap Prod.fst (cocompact G)
    have hF : F.NeBot := by
      refine inf_neBot_iff.2 ?_
      rintro s ⟨u, hu, hus⟩ t ⟨c, hc, hct⟩
      obtain ⟨W, hW, V, hV, hWV⟩ := mem_nhds_prod_iff.1 hu
      obtain ⟨K, hK, hKc⟩ := hasBasis_cocompact.mem_iff.1 hc
      have hnot : ¬ {g : G | (g • V ∩ W).Nonempty} ⊆ K := fun hsub =>
        hcon V hV W hW (hK.of_isClosed_subset isClosed_closure
          (closure_minimal hsub hK.isClosed))
      obtain ⟨g, ⟨_, ⟨z, hz, rfl⟩, hzW⟩, hgK⟩ := not_subset.1 hnot
      refine ⟨(g, z), hus (hWV ⟨hzW, hz⟩), hct (hKc hgK)⟩
    let 𝒰 : Ultrafilter (G × X) := Ultrafilter.of F
    have h𝒰 : (𝒰 : Filter (G × X)) ≤ F := Ultrafilter.of_le F
    have htend : Tendsto (fun p : G × X => (p.1 • p.2, p.2)) 𝒰 (𝓝 (y, x)) :=
      tendsto_iff_comap.2 (h𝒰.trans inf_le_left)
    obtain ⟨g, -, hg⟩ :=
      (properSMul_iff_continuousSMul_ultrafilter_tendsto.1 hP).2 𝒰 y x htend
    obtain ⟨K, hK, hKg⟩ := exists_compact_mem_nhds g
    have h1 : Prod.fst ⁻¹' K ∈ (𝒰 : Filter (G × X)) := hg hKg
    have h2 : Prod.fst ⁻¹' Kᶜ ∈ (𝒰 : Filter (G × X)) :=
      h𝒰 (mem_inf_of_right (preimage_mem_comap hK.compl_mem_cocompact))
    obtain ⟨p, hp1, hp2⟩ := Filter.nonempty_of_mem (inter_mem h1 h2)
    exact hp2 hp1
  · intro h
    refine (properSMul_iff_continuousSMul_ultrafilter_tendsto_t2).2 ⟨inferInstance, ?_⟩
    intro 𝒰 x₁ x₂ hx
    obtain ⟨V, hV, W, hW, hK⟩ := h x₂ x₁
    have hmem : (fun p : G × X => (p.1 • p.2, p.2)) ⁻¹' (W ×ˢ V) ∈ (𝒰 : Filter (G × X)) :=
      hx (prod_mem_nhds hW hV)
    have hle : (𝒰.map Prod.fst : Filter G) ≤ 𝓟 (closure {g : G | (g • V ∩ W).Nonempty}) := by
      rw [le_principal_iff, Ultrafilter.coe_map]
      refine mem_map.2 (mem_of_superset hmem ?_)
      rintro ⟨g, z⟩ ⟨hzW, hzV⟩
      exact subset_closure ⟨g • z, ⟨z, hzV, rfl⟩, hzW⟩
    obtain ⟨g, -, hg⟩ := hK.ultrafilter_le_nhds (𝒰.map Prod.fst) hle
    exact ⟨g, by rwa [Ultrafilter.coe_map] at hg⟩

/-- A discrete group acting continuously on a Hausdorff space acts properly exactly when every pair
of points `x, y` has neighbourhoods `V ∋ x`, `W ∋ y` such that `{g | g V ∩ W ≠ ∅}` is finite. -/
theorem properSMul_iff_forall_nhds_finite [DiscreteTopology G] [ContinuousSMul G X] [T2Space X] :
    ProperSMul G X ↔ ∀ x y : X, ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 y,
      {g : G | (g • V ∩ W).Nonempty}.Finite := by
  have : WeaklyLocallyCompactSpace G :=
    ⟨fun g => ⟨{g}, isCompact_singleton, by simp [nhds_discrete]⟩⟩
  rw [properSMul_iff_forall_nhds_isCompact_closure]
  simp only [closure_discrete, isCompact_iff_finite]

/-! ### Proper actions of discrete groups -/

/-- For a discrete group acting properly, the isotropy groups are finite. -/
theorem ProperSMul.finite_stabilizer [DiscreteTopology G] [ProperSMul G X] (x : X) :
    (stabilizer G x : Set G).Finite :=
  isCompact_iff_finite.1 (ProperSMul.isCompact_stabilizer x)

/-- For a discrete group acting properly on a Hausdorff space, every point `x` has an open
neighbourhood `U` with `g U = U` for `g ∈ G_x` and `U ∩ g U = ∅` for `g ∉ G_x`. -/
theorem ProperSMul.exists_isOpen_disjoint_smul [DiscreteTopology G] [ProperSMul G X]
    [T2Space X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∀ g ∈ stabilizer G x, g • U = U) ∧
      ∀ g ∉ stabilizer G x, Disjoint U (g • U) := by
  obtain ⟨V₁, hV₁, W₁, hW₁, hfin⟩ := (properSMul_iff_forall_nhds_finite.1 ‹_›) x x
  obtain ⟨V₀, hV₀sub, hV₀o, hxV₀⟩ := mem_nhds_iff.1 (inter_mem hV₁ hW₁)
  set K := {g : G | (g • V₁ ∩ W₁).Nonempty}
  have hKfin : (K \ (stabilizer G x : Set G)).Finite := hfin.sdiff
  -- separate `x` from `g x` for the finitely many `g ∈ K \ G_x`
  have hsep : ∀ g ∈ K \ (stabilizer G x : Set G), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      Disjoint U (g • U) := by
    rintro g ⟨-, hg⟩
    have hne : x ≠ g • x := fun h => hg (mem_stabilizer_iff.2 h.symm)
    obtain ⟨A, B, hA, hB, hxA, hgB, hAB⟩ := t2_separation hne
    refine ⟨A ∩ g⁻¹ • B, hA.inter (hB.smul _), ⟨hxA, ?_⟩, ?_⟩
    · exact mem_inv_smul_set_iff.2 hgB
    · refine hAB.mono inter_subset_left ?_
      rw [smul_set_inter, smul_inv_smul]
      exact inter_subset_right
  choose! Ug hUgo hxUg hUgd using hsep
  set U' := V₀ ∩ ⋂ g ∈ K \ (stabilizer G x : Set G), Ug g
  have hU'o : IsOpen U' := hV₀o.inter (hKfin.isOpen_biInter fun g hg => hUgo g hg)
  have hxU' : x ∈ U' := ⟨hxV₀, mem_iInter₂.2 fun g hg => hxUg g hg⟩
  have hU'd : ∀ g ∉ stabilizer G x, Disjoint U' (g • U') := by
    intro g hg
    by_cases hgK : g ∈ K
    · refine (hUgd g ⟨hgK, hg⟩).mono ?_ ?_
      · exact inter_subset_right.trans (biInter_subset_of_mem ⟨hgK, hg⟩)
      · exact smul_set_mono (inter_subset_right.trans (biInter_subset_of_mem ⟨hgK, hg⟩))
    · refine disjoint_left.2 fun z hz hz' => hgK ?_
      obtain ⟨w, hw, rfl⟩ := hz'
      exact ⟨g • w, ⟨w, (hV₀sub hw.1).1, rfl⟩, (hV₀sub hz.1).2⟩
  have hstabfin := ProperSMul.finite_stabilizer (G := G) x
  set U := ⋂ s ∈ (stabilizer G x : Set G), s • U'
  have hUsub : U ⊆ U' := by
    refine (biInter_subset_of_mem (Subgroup.one_mem _)).trans ?_
    rw [one_smul]
  refine ⟨U, hstabfin.isOpen_biInter fun s _ => hU'o.smul s, mem_iInter₂.2 fun s hs => ?_,
    fun g hg => ?_, fun g hg => (hU'd g hg).mono hUsub (smul_set_mono hUsub)⟩
  · exact ⟨x, hxU', mem_stabilizer_iff.1 hs⟩
  · have hsub : ∀ g ∈ stabilizer G x, g • U ⊆ U := by
      intro g hg z hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine mem_iInter₂.2 fun s hs => ?_
      have h1 := mem_iInter₂.1 hw (g⁻¹ * s)
        ((stabilizer G x).mul_mem ((stabilizer G x).inv_mem hg) hs)
      have h2 := smul_mem_smul_set (a := g) h1
      rwa [smul_smul, mul_inv_cancel_left] at h2
    refine (hsub g hg).antisymm ?_
    calc U = g • g⁻¹ • U := by rw [smul_inv_smul]
      _ ⊆ g • U := smul_set_mono (hsub _ ((stabilizer G x).inv_mem hg))

section SubOrbit

variable {H : Subgroup G}

/-- The map `S / H → X / G` of orbit spaces induced by the inclusion of an `H`-invariant subset
`S` of `X`, for a subgroup `H` of `G`. -/
def subOrbitMap (S : SubMulAction H X) :
    orbitRel.Quotient H S → orbitRel.Quotient G X :=
  Quotient.map' (fun s : S => (s : X)) fun s s' hss' => by
    obtain ⟨h, rfl⟩ := hss'
    exact ⟨(h : G), rfl⟩

omit [TopologicalSpace G] [TopologicalSpace X] in
@[simp]
theorem subOrbitMap_mk (S : SubMulAction H X) (s : S) :
    subOrbitMap S (Quotient.mk _ s) = Quotient.mk _ (s : X) :=
  rfl

omit [TopologicalSpace G] in
/-- For an open `H`-invariant subset `S` of a `G`-space with `g S ∩ S ≠ ∅ → g ∈ H`, the map
`S / H → X / G` is an open embedding. -/
theorem isOpenEmbedding_subOrbitMap [ContinuousConstSMul G X] (S : SubMulAction H X)
    (hS : IsOpen (S : Set X)) (hdisj : ∀ (g : G) (s : S), g • (s : X) ∈ S → g ∈ H) :
    IsOpenEmbedding (subOrbitMap S) := by
  have hc : Continuous (subOrbitMap S) :=
    Continuous.quotient_map' continuous_subtype_val _
  refine .of_continuous_injective_isOpenMap hc ?_ ?_
  · rintro ⟨s⟩ ⟨s'⟩ h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have hgH : g ∈ H := hdisj g s' (by
      change g • (s' : X) = s at hg
      rw [hg]
      exact s.2)
    refine Quotient.sound ⟨⟨g, hgH⟩, Subtype.ext ?_⟩
    exact hg
  · intro O hO
    have hO' : IsOpen (((↑) : S → X) '' (Quotient.mk _ ⁻¹' O)) :=
      hS.isOpenMap_subtype_val _ (hO.preimage continuous_quotient_mk')
    have heq : subOrbitMap S '' O =
        Quotient.mk (orbitRel G X) '' (((↑) : S → X) '' (Quotient.mk _ ⁻¹' O)) := by
      rw [← image_comp]
      conv_lhs => rw [← image_preimage_eq O Quotient.mk_surjective, ← image_comp]
      rfl
    rw [heq]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hO'

end SubOrbit

/-- For a discrete group acting properly on a Hausdorff space, every point `x` has an open
`G_x`-invariant neighbourhood `U` such that `U / G_x → X / G` is an open embedding (a
homeomorphism onto an open subset). -/
theorem ProperSMul.exists_isOpenEmbedding_subOrbitMap [DiscreteTopology G] [ProperSMul G X]
    [T2Space X] (x : X) :
    ∃ U : SubMulAction (stabilizer G x) X, IsOpen (U : Set X) ∧ x ∈ U ∧
      (∀ g ∉ stabilizer G x, Disjoint (U : Set X) (g • (U : Set X))) ∧
      IsOpenEmbedding (subOrbitMap U) := by
  obtain ⟨U, hUo, hxU, hinv, hdisj⟩ := ProperSMul.exists_isOpen_disjoint_smul (G := G) x
  let S : SubMulAction (stabilizer G x) X :=
    { carrier := U
      smul_mem' := fun s y hy => by
        rw [← hinv s s.2]
        exact smul_mem_smul_set hy }
  refine ⟨S, hUo, hxU, hdisj, isOpenEmbedding_subOrbitMap S hUo fun g s hgs => ?_⟩
  by_contra hg
  exact disjoint_left.1 (hdisj g hg) hgs (smul_mem_smul_set s.2)

/-- For a discrete group acting freely and properly on a Hausdorff space, the orbit map
`X → X / G` is a covering map (with fibres the orbits, copies of `G`). -/
theorem ProperSMul.isQuotientCoveringMap_quotientMk [DiscreteTopology G] [ProperSMul G X]
    [T2Space X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel G X)) G where
  __ := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    obtain ⟨U, hUo, heU, -, hdisj⟩ := ProperSMul.exists_isOpen_disjoint_smul (G := G) e
    refine ⟨U, hUo.mem_nhds heU, fun g hg => ?_⟩
    by_contra hg1
    have hgs : g ∉ stabilizer G e := fun h => hg1 (hfree g e (mem_stabilizer_iff.1 h))
    obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := hg
    exact disjoint_left.1 (hdisj g hgs) hu' (smul_mem_smul_set hu)

/-- For a discrete group acting freely and properly on a Hausdorff space, the orbit map
`X → X / G` is a covering map. -/
theorem ProperSMul.isCoveringMap_quotientMk [DiscreteTopology G] [ProperSMul G X]
    [T2Space X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsCoveringMap (Quotient.mk (orbitRel G X)) :=
  (ProperSMul.isQuotientCoveringMap_quotientMk hfree).isCoveringMap

end TopComb
