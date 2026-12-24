module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.BurnsideRingLie.MaximalTorusOrbits
public import TopComb.LieGroups.Finiteness.ConnectedSolvable
public import TopComb.TransformationGroups.StrataHomogeneous

/-!
# Euler characteristics of the components of `(G/H)^K`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(7.8) (pp. 269–270). Let
`H` and `K` be closed subgroups of the compact Lie group `G` such that `H_s` and `K_s`, the smallest
normal subgroups with solvable quotient, are conjugate, and let `χ((G/H)^K) ≠ 0`. Then the
components of `(G/H)^K` with non-zero Euler characteristic are the ones of minimal dimension.

* `eulerChar_connectedComponent_ne_zero_iff`: the components of a homogeneous space `W/B` have
  non-zero Euler characteristic if and only if `χ(W/B) ≠ 0`;
* `exists_coveringDim_quotient_of_isSolvable`: for closed solvable subgroups `B` of `W` one has
  `dim W/B ≥ dim W - rank W`, with equality if and only if `χ(W/B) ≠ 0`;
* `eulerChar_connectedComponent_ne_zero_iff_of_isSolvable_stabilizer`: the statement on components
  for actions with finitely many orbits and solvable isotropy groups;
* `isSolvable_stabilizer_fixedPoints`: the isotropy groups of the action of `NK/K` on `(G/H)^K` are
  solvable;
* `eulerChar_component_fixedPoints_ne_zero_iff`: Proposition IV.(7.8).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie

namespace TopComb

open Cech

/-! ### Components -/

section Components

/-- `χ(X)` is the sum of the Euler characteristics of the components, for a compact Euclidean
neighbourhood retract `X` with open components. -/
theorem IsENR.eulerChar_eq_finsum_connectedComponent {X : Type} [TopologicalSpace X]
    [CompactSpace X] (hX : IsENR X) (ho : ∀ x : X, IsOpen (connectedComponent x)) :
    eulerChar X ∅ = ∑ᶠ e : ConnectedComponents X,
      eulerChar ↥(((↑) : X → ConnectedComponents X) ⁻¹' {e}) ∅ := by
  have := ConnectedComponents.discreteTopology_iff.2 ho
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  exact hX.eulerChar_eq_finsum_fiber ConnectedComponents.continuous_coe

/-- If `χ(X) ≠ 0`, then some component of `X` has non-zero Euler characteristic. -/
theorem IsENR.exists_eulerChar_connectedComponent_ne_zero {X : Type} [TopologicalSpace X]
    [CompactSpace X] (hX : IsENR X) (ho : ∀ x : X, IsOpen (connectedComponent x))
    (h : eulerChar X ∅ ≠ 0) : ∃ x : X, eulerChar (connectedComponent x) ∅ ≠ 0 := by
  by_contra! hne
  refine h ((hX.eulerChar_eq_finsum_connectedComponent ho).trans (finsum_eq_zero_of_forall_eq_zero
    fun e => ?_))
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
  rw [connectedComponents_preimage_singleton]
  exact hne x

/-- An open embedding with closed image maps components homeomorphically onto components. -/
theorem image_connectedComponent_of_isClopen_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) (x : X) :
    f '' connectedComponent x = connectedComponent (f x) := by
  refine Subset.antisymm ((isPreconnected_connectedComponent.image f
    hf.continuous.continuousOn).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩) ?_
  have hsub : connectedComponent (f x) ⊆ range f :=
    IsClopen.connectedComponent_subset ⟨hc, hf.isOpen_range⟩ ⟨x, rfl⟩
  have h := isPreconnected_connectedComponent (x := f x) |>.preimage_of_isOpenMap hf.injective
    hf.isOpenMap hsub
  intro y hy
  obtain ⟨z, rfl⟩ := hsub hy
  exact ⟨z, h.subset_connectedComponent mem_connectedComponent hy, rfl⟩

end Components

/-! ### Components of homogeneous spaces -/

section Homogeneous

variable {W : Type} [Group W] [TopologicalSpace W] [CompactSpace W]

omit [CompactSpace W] in
/-- The components of a homogeneous space of a compact Lie group are open. -/
theorem isOpen_connectedComponent_quotient (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (B : Subgroup W) (q : W ⧸ B) : IsOpen (connectedComponent q) := by
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hW
  have : LocallyConnectedSpace (W ⧸ B) :=
    (QuotientGroup.isQuotientMap_mk B).isCoinducing.locallyConnectedSpace
  exact isOpen_connectedComponent

/-- **The dimension of a component of `W/B`** is the dimension of `W/B`. -/
theorem coveringDim_connectedComponent_quotient (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    {B : Subgroup W} (hB : IsClosed (B : Set W)) (q : W ⧸ B) :
    coveringDim (connectedComponent q) = coveringDim (W ⧸ B) := by
  have := hW.isTopologicalGroup
  have : IsClosed (B : Set W) := hB
  obtain ⟨b, hb, hbq⟩ := exists_coveringDim_quotient_eq hW hB
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := W ⧸ B) fun q => ⟨b, hbq q⟩).1
  have : Nonempty (connectedComponent q) := ⟨⟨q, mem_connectedComponent⟩⟩
  rw [hb]
  refine coveringDim_eq_of_forall_isLocallyEuclideanAt fun x => ?_
  obtain ⟨φ, hφ, hx, hφc⟩ := (hbq x).exists_subset
    ((isOpen_connectedComponent_quotient hW B q).mem_nhds x.2)
  have hmem : ∀ v, φ v ∈ connectedComponent q := fun v => hφc ⟨v, rfl⟩
  refine ⟨fun v => ⟨φ v, hmem v⟩, ?_, ?_⟩
  · refine .of_comp _ (isOpen_connectedComponent_quotient hW B q).isOpenEmbedding_subtypeVal ?_
    exact hφ
  · obtain ⟨v, hv⟩ := hx
    exact ⟨v, Subtype.ext hv⟩

/-- **The components of `W/B`** are homeomorphic, so they have non-zero Euler characteristic if and
only if `χ(W/B) ≠ 0`. -/
theorem eulerChar_connectedComponent_ne_zero_iff
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) {B : Subgroup W}
    (hB : IsClosed (B : Set W)) (q : W ⧸ B) :
    eulerChar (connectedComponent q) ∅ ≠ 0 ↔ eulerChar (W ⧸ B) ∅ ≠ 0 := by
  have := hW.isTopologicalGroup
  have := hW.t2Space
  have : IsClosed (B : Set W) := hB
  have ho := isOpen_connectedComponent_quotient hW B
  have hENR : IsENR (W ⧸ B) := (isGENR_of_isPretransitive (X := W ⧸ B) hW).isENR
  have heq : ∀ q' : W ⧸ B,
      eulerChar (connectedComponent q') ∅ = eulerChar (connectedComponent q) ∅ := fun q' => by
    obtain ⟨w, rfl⟩ := exists_smul_eq W q q'
    have h := image_connectedComponent_of_isClopen_range
      (Homeomorph.smul w : (W ⧸ B) ≃ₜ (W ⧸ B)).isOpenEmbedding
      (by rw [(Homeomorph.smul w : (W ⧸ B) ≃ₜ (W ⧸ B)).surjective.range_eq]
          exact isClosed_univ) q
    change _ = connectedComponent (w • q) at h
    rw [← h]
    exact (eulerChar_eq_of_homeomorph (B := ∅)
      ((Homeomorph.smul w : (W ⧸ B) ≃ₜ (W ⧸ B)).image (connectedComponent q))
      preimage_empty).symm
  constructor
  · intro h
    have := ConnectedComponents.discreteTopology_iff.2 ho
    have : Finite (ConnectedComponents (W ⧸ B)) := finite_of_compact_of_discrete
    rw [hENR.eulerChar_eq_finsum_connectedComponent ho, finsum_congr (g := fun _ =>
      eulerChar (connectedComponent q) ∅) fun e => ?_]
    · have := Fintype.ofFinite (ConnectedComponents (W ⧸ B))
      have : Nonempty (ConnectedComponents (W ⧸ B)) := ⟨q⟩
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
      rw [connectedComponents_preimage_singleton]
      exact heq x
  · intro h
    obtain ⟨x, hx⟩ := hENR.exists_eulerChar_connectedComponent_ne_zero ho h
    rwa [heq] at hx

/-- **Solvable isotropy groups** (tom Dieck, *Transformation Groups*, proof of Proposition IV.(7.8)
(p. 270)): there is a number `r`, the dimension of `W` minus its rank, such that `r ≤ dim W/B` for
all closed solvable subgroups `B` of `W`, with equality if and only if `χ(W/B) ≠ 0`. -/
theorem exists_coveringDim_quotient_of_isSolvable
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) :
    ∃ r : ℕ, ∀ B : Subgroup W, IsClosed (B : Set W) → Group.IsSolvable B →
      r ≤ coveringDim (W ⧸ B) ∧ (eulerChar (W ⧸ B) ∅ ≠ 0 ↔ coveringDim (W ⧸ B) = r) := by
  have := hW.isTopologicalGroup
  have := hW.t2Space
  obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hW isClosed_univ
    (K := ⊤) isTorus_bot bot_le
  have hTm := isMaximalTorusOf_top_iff.1 hT
  obtain ⟨r, hr, -⟩ := exists_coveringDim_quotient_eq hW hTm.isTorus.isClosed
  -- all maximal tori give the same dimension
  have hmax : ∀ S : Subgroup W, IsMaximalTorus S → coveringDim (W ⧸ S) = r := fun S hS => by
    obtain ⟨k, -, hk⟩ := hT.exists_mem_map_conj_le hW isClosed_univ hS.isTorus le_top
    rw [← coveringDim_quotient_map_conj S k, (hS.map_conj k).eq_of_le hTm.isTorus hk, hr]
  refine ⟨r, fun B hB hs => ?_⟩
  -- the identity component of `B` is a torus
  obtain ⟨C, hCB, hC, hCconn, -, hCfin⟩ := exists_identity_component hW hB
  have hCs : Group.IsSolvable C :=
    have := hs
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hCB)
      (Subgroup.inclusion_injective hCB)
  have hCT : IsTorus C := ⟨hC.isCompact, hCconn,
    ⟨⟨fun x y => Subtype.ext (by
      have h := commutator_eq_bot_of_isConnected_of_isSolvable hW hC hCconn hCs
      have := h ▸ Subgroup.commutator_mem_commutator x.2 y.2
      exact commutatorElement_eq_one_iff_mul_comm.1 (Subgroup.mem_bot.1 this))⟩⟩⟩
  have hdim : coveringDim (W ⧸ C) = coveringDim (W ⧸ B) :=
    (finite_quotient_iff_coveringDim_eq hW hC hB hCB).1.1 (Nat.finite_of_card_ne_zero hCfin)
  -- a maximal torus which contains it
  obtain ⟨S, hS, hCS⟩ := exists_isMaximalTorusOf_le_of_isTorus hW isClosed_univ hCT le_top
  rw [isMaximalTorusOf_top_iff] at hS
  have h := finite_quotient_iff_coveringDim_eq hW hC hS.isTorus.isClosed hCS
  rw [hmax S hS, hdim] at h
  have hle : (r : WithBot ℕ∞) ≤ coveringDim (W ⧸ B) := by
    by_cases hf : Finite (S ⧸ C.subgroupOf S)
    · exact (h.1.1 hf).ge
    · refine le_trans ?_ (h.2 hf)
      exact_mod_cast Nat.le_succ r
  refine ⟨hle, (eulerChar_quotient_ne_zero_iff hW hB).trans ⟨?_, fun hr' => ?_⟩⟩
  · rintro ⟨T', hT', hT'B⟩
    refine le_antisymm ?_ hle
    obtain ⟨b, c, hb, hc, hbc, -⟩ := exists_coveringDim_quotient_eq_add hW hT'.isTorus.isClosed
      hB hT'B
    rw [← hmax T' hT', hbc, hb]
    exact_mod_cast Nat.le_add_right b c
  · have hf := h.1.2 hr'
    have hCne : C.relIndex S ≠ 0 := Nat.card_pos.ne'
    have heq : C = S := hCS.antisymm fun s hs => by
      have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hS.isTorus.isConnected
      have hcl : IsClosed (C.subgroupOf S : Set S) := hC.preimage continuous_subtype_val
      have : (C.subgroupOf S).FiniteIndex := ⟨hCne⟩
      have huniv := IsClopen.eq_univ ⟨hcl, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl⟩
        ⟨1, (C.subgroupOf S).one_mem⟩
      exact huniv.ge (mem_univ (⟨s, hs⟩ : S))
    exact ⟨S, hS, heq ▸ hCB⟩

end Homogeneous

/-! ### Actions with solvable isotropy groups -/

/-- **Components and solvable isotropy groups.** Let the compact Lie group `W` act on the compact
space `X` with finitely many orbits and solvable isotropy groups, and let `χ(X) ≠ 0`. The components
of `X` are open. For the minimal dimension `d` of the components, a component of `X` has non-zero
Euler characteristic if and only if it has dimension `d`. -/
theorem eulerChar_connectedComponent_ne_zero_iff_of_isSolvable_stabilizer {W X : Type} [Group W]
    [TopologicalSpace W] [CompactSpace W] (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction W X] [ContinuousSMul W X]
    (hX : IsENR X) (hfin : Finite (orbitRel.Quotient W X))
    (hs : ∀ x : X, Group.IsSolvable (stabilizer W x)) (hχ : eulerChar X ∅ ≠ 0) :
    (∀ x : X, IsOpen (connectedComponent x)) ∧ ∃ d : ℕ,
      (∃ x : X, coveringDim (connectedComponent x) = d) ∧
      (∀ x : X, d ≤ coveringDim (connectedComponent x)) ∧
      ∀ x : X, eulerChar (connectedComponent x) ∅ ≠ 0 ↔ coveringDim (connectedComponent x) = d := by
  -- the orbits are closed and open
  have hcl : ∀ x : X, IsClosed (orbit W x) := fun x =>
    (isCompact_range (by fun_prop : Continuous fun w : W => w • x)).isClosed
  have hop : ∀ x : X, IsOpen (orbit W x) := fun x => by
    have h : (orbit W x)ᶜ = ⋃ q : {q : orbitRel.Quotient W X // q ≠ Quotient.mk _ x},
        (q : orbitRel.Quotient W X).orbit := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, orbitRel.Quotient.mem_orbit]
      refine ⟨fun hy => ⟨⟨Quotient.mk _ y, fun h => hy (Quotient.exact h)⟩, rfl⟩, ?_⟩
      rintro ⟨⟨q, hq⟩, h⟩ hy
      exact hq (h.symm.trans (Quotient.sound hy))
    rw [← isClosed_compl_iff, h]
    refine isClosed_iUnion_of_finite fun q => ?_
    obtain ⟨⟨y⟩, hq⟩ := q
    exact hcl y
  -- the orbit of `x` as a homogeneous space
  have hemb : ∀ x : X, IsOpenEmbedding (ofQuotientStabilizer W x) := fun x => by
    have hc : Continuous (ofQuotientStabilizer W x) :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
        (by fun_prop : Continuous fun w : W => w • x)
    refine ⟨(hc.isClosedEmbedding (injective_ofQuotientStabilizer W x)).isEmbedding, ?_⟩
    convert hop x
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact ofQuotientStabilizer_mem_orbit W x q
    · rintro ⟨w, rfl⟩
      exact ⟨(w : W ⧸ stabilizer W x), rfl⟩
  have himg : ∀ x : X, ofQuotientStabilizer W x ''
      connectedComponent (((1 : W) : W ⧸ stabilizer W x)) = connectedComponent x := fun x => by
    have h := image_connectedComponent_of_isClopen_range (hemb x)
      ((hemb x).continuous.isClosedMap.isClosed_range) ((1 : W) : W ⧸ stabilizer W x)
    rwa [ofQuotientStabilizer_mk, one_smul] at h
  have ho : ∀ x : X, IsOpen (connectedComponent x) := fun x => by
    rw [← himg x]
    exact (hemb x).isOpenMap _ (isOpen_connectedComponent_quotient hW _ _)
  have hstab : ∀ x : X, IsClosed (stabilizer W x : Set W) := fun x =>
    isClosed_eq (by fun_prop : Continuous fun w : W => w • x) continuous_const
  let e : ∀ x : X, connectedComponent (((1 : W) : W ⧸ stabilizer W x)) ≃ₜ connectedComponent x :=
    fun x => ((hemb x).isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (himg x))
  have hdim : ∀ x : X, coveringDim (connectedComponent x) =
      coveringDim (W ⧸ stabilizer W x) := fun x =>
    (e x).coveringDim_congr.symm.trans (coveringDim_connectedComponent_quotient hW (hstab x) _)
  have hchi : ∀ x : X, eulerChar (connectedComponent x) ∅ ≠ 0 ↔
      eulerChar (W ⧸ stabilizer W x) ∅ ≠ 0 := fun x => by
    rw [← eulerChar_connectedComponent_ne_zero_iff hW (hstab x) ((1 : W) : W ⧸ stabilizer W x),
      eulerChar_eq_of_homeomorph (B := ∅) (e x) preimage_empty]
  obtain ⟨r, hr⟩ := exists_coveringDim_quotient_of_isSolvable hW
  obtain ⟨z, hz⟩ := hX.exists_eulerChar_connectedComponent_ne_zero ho hχ
  have hzr := (hr _ (hstab z) (hs z)).2.1 ((hchi z).1 hz)
  exact ⟨ho, r, ⟨z, (hdim z).trans hzr⟩, fun x => hdim x ▸ (hr _ (hstab x) (hs x)).1,
    fun x => by rw [hchi, (hr _ (hstab x) (hs x)).2, hdim]⟩

/-! ### The components of `(G/H)^K` -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [T2Space G] in
/-- **Solvable isotropy groups on `(G/H)^K`** (tom Dieck, *Transformation Groups*, proof of
Proposition IV.(7.8) (p. 270)): if `H_s` and `K_s` are conjugate, then the isotropy groups of the
action of `NK/K` on `(G/H)^K` are solvable. -/
theorem isSolvable_stabilizer_fixedPoints {H K : SubgroupSpace G}
    (hHK : SubgroupClassSpace.mk H.solvableResidual = SubgroupClassSpace.mk K.solvableResidual)
    (x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) :
    Group.IsSolvable (stabilizer (NormalizerQuotient K.toSubgroup) x) := by
  obtain ⟨q, hq⟩ := x
  induction q using QuotientGroup.induction_on with | H g => ?_
  -- `S = g H g⁻¹` contains `K`, and `S_s = K_s`
  set S : SubgroupSpace G := g • H with hS
  have hKS : K ≤ S := fun k hk => by
    change k ∈ (g • H).toSubgroup
    rw [SubgroupSpace.toSubgroup_smul]
    exact ⟨g⁻¹ * k * g, (mem_fixedSubMulAction_mk_iff g).1 hq k hk, by simp [mul_assoc]⟩
  have hres : S.solvableResidual = K.solvableResidual := by
    have hle : K.solvableResidual ≤ S.solvableResidual :=
      le_iInf fun n => (iInf_le _ n).trans (closedDerivedSeries_mono hKS n)
    have hmk : SubgroupClassSpace.mk K.solvableResidual =
        SubgroupClassSpace.mk S.solvableResidual := by
      rw [← hHK, hS, SubgroupSpace.solvableResidual_smul, SubgroupClassSpace.mk_smul]
    obtain ⟨a, ha⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 hmk
    refine SubgroupSpace.toSubgroup_injective (eq_of_le_of_map_conj_eq (a := a)
      K.solvableResidual.isClosed_toSubgroup hle ?_)
    rw [← SubgroupSpace.toSubgroup_smul, ha]
  obtain ⟨n, hn⟩ := SubgroupSpace.exists_closedDerived_eq_solvableResidual hG.out
  have hnK : closedDerivedSeries S.toSubgroup n ≤ K.toSubgroup := by
    have : (S.closedDerived n).toSubgroup ≤ K.toSubgroup := by
      rw [hn, hres]
      exact K.solvableResidual_le
    exact this
  -- the images of the closed derived series of `S`
  set N := Subgroup.normalizer (K.toSubgroup : Set G) with hN
  let f : N →* NormalizerQuotient K.toSubgroup := QuotientGroup.mk' _
  have hf : Continuous f := QuotientGroup.continuous_mk
  let E : ℕ → Subgroup (NormalizerQuotient K.toSubgroup) := fun m =>
    ((closedDerivedSeries S.toSubgroup m).subgroupOf N).map f
  have hEc : ∀ m, IsClosed (E m : Set (NormalizerQuotient K.toSubgroup)) := fun m =>
    (((isClosed_closedDerivedSeries S.isClosed_toSubgroup m).preimage
      continuous_subtype_val).isCompact.image hf).isClosed
  have hstab : IsClosed (stabilizer (NormalizerQuotient K.toSubgroup)
      (⟨g, hq⟩ : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) :
        Set (NormalizerQuotient K.toSubgroup)) := by
    have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
    exact isClosed_eq (by fun_prop : Continuous fun w : NormalizerQuotient K.toSubgroup =>
      w • (⟨g, hq⟩ : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup))) continuous_const
  have key : ∀ m, closedDerivedSeries (stabilizer (NormalizerQuotient K.toSubgroup)
      (⟨g, hq⟩ : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup))) m ≤ E m := by
    intro m
    induction m with
    | zero =>
      intro w hw
      induction w using QuotientGroup.induction_on with | H a => ?_
      refine ⟨a, ?_, rfl⟩
      have h : (a : G) • (g : G ⧸ H.toSubgroup) = g := congrArg Subtype.val hw
      change (a : G) ∈ (g • H).toSubgroup
      rw [SubgroupSpace.toSubgroup_smul]
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq] at h
      exact ⟨g⁻¹ * (a * g), h, by simp [mul_assoc]⟩
    | succ m ih =>
      refine Subgroup.topologicalClosure_minimal _ ?_ (hEc _)
      refine (Subgroup.commutator_mono ih ih).trans ?_
      rw [← Subgroup.map_commutator]
      refine Subgroup.map_mono (Subgroup.commutator_le.2 fun a ha b hb => ?_)
      exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
  refine (isSolvable_iff_exists_closedDerivedSeries_eq_bot hstab).2 ⟨n, le_bot_iff.1 ?_⟩
  refine (key n).trans ?_
  rintro _ ⟨a, ha, rfl⟩
  exact Subgroup.mem_bot.2 ((QuotientGroup.eq_one_iff a).2 (hnK ha))

omit [T2Space G] in
/-- **Euler characteristics of the components of `(G/H)^K`** (tom Dieck, *Transformation Groups*,
Proposition IV.(7.8) (p. 269)): let `H_s` and `K_s` be conjugate and `χ((G/H)^K) ≠ 0`. The
components of `(G/H)^K` are open and finite in number. Let `d` be the minimal dimension of the
components. Then `χ(M) ≠ 0` for a component `M` if and only if `dim M = d`. -/
theorem eulerChar_component_fixedPoints_ne_zero_iff {H K : SubgroupSpace G}
    (hHK : SubgroupClassSpace.mk H.solvableResidual = SubgroupClassSpace.mk K.solvableResidual)
    (hχ : fixedEulerChar K.toSubgroup (G ⧸ H.toSubgroup) ≠ 0) :
    Finite (ConnectedComponents (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup))) ∧
    (∀ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup), IsOpen (connectedComponent x)) ∧
    ∃ d : ℕ, (∃ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        coveringDim (connectedComponent x) = d) ∧
      (∀ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        d ≤ coveringDim (connectedComponent x)) ∧
      ∀ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        eulerChar (connectedComponent x) ∅ ≠ 0 ↔ coveringDim (connectedComponent x) = d := by
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
  have hENR : IsGENR G (G ⧸ H.toSubgroup) := isGENR_of_isPretransitive hG.out
  have : CompactSpace (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K.toSubgroup)).isCompact
  have hfin : Finite (orbitRel.Quotient (NormalizerQuotient K.toSubgroup)
      (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup))) := by
    have := (finiteFixedOrbits_of_fact (G := G)).finite K.toSubgroup H.toSubgroup
      K.isClosed_toSubgroup H.isClosed_toSubgroup
    let φ : fixedPointsNormalizer K.toSubgroup H.toSubgroup →
        fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup) := fun q => ⟨q.1, q.2⟩
    refine Finite.of_surjective (Quotient.map' φ ?_ : orbitRel.Quotient
      (Subgroup.normalizer (K.toSubgroup : Set G)) (fixedPointsNormalizer K.toSubgroup H.toSubgroup)
        → _) ?_
    · rintro _ b ⟨n, rfl⟩
      exact ⟨(n : NormalizerQuotient K.toSubgroup), rfl⟩
    · rintro ⟨q⟩
      exact ⟨Quotient.mk _ ⟨q.1, q.2⟩, rfl⟩
  have h := eulerChar_connectedComponent_ne_zero_iff_of_isSolvable_stabilizer
    (fact_isFiniteDimRealLieGroup_weylGroup K).out (hENR.fixedPoints K.toSubgroup).isENR hfin
    (isSolvable_stabilizer_fixedPoints hHK) hχ
  have := ConnectedComponents.discreteTopology_iff.2 h.1
  exact ⟨finite_of_compact_of_discrete, h⟩

end TopComb
