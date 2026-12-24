module

public import TopComb.GCW.HopfTheoremLie.CongruenceAssumptions
public import TopComb.GCW.HopfTheoremLie.WeylFixedPoints

/-!
# Restriction of the hypotheses of II(4.19) to fixed sets

Let `X = ΣA` and `Y` satisfy the hypotheses (i)–(vii) of T. tom Dieck, *Transformation Groups*,
pp. 130–131, for a compact Lie group `G`, and let `H` be a closed subgroup with finite `W = NH/H`.
Then the `W`-spaces `X^H = Σ(A^H)` and `Y^H` satisfy the hypotheses for the finite group `W`
(`TopComb.LieCongruenceAssumptions.weyl`). The subgroups of `W` correspond to the subgroups `L` with
`H ⊆ L ⊆ NH`, and `WL` is finite for these groups by Remark (ii) after II(4.11).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
/-- The preimage in `NH` of a subgroup of the finite group `NH/H` is closed. -/
theorem isClosed_weylPreimage {H : Subgroup G} (hH : IsClosed (H : Set G))
    [DiscreteTopology (NormalizerQuotient H)] (S : Subgroup (NormalizerQuotient H)) :
    IsClosed (weylPreimage H S : Set G) :=
  SubgroupSpace.isClosed_weylPreimage_of_isClosed hH (isClosed_discrete _)

/-- If `NH/H` is finite, the preimages `L` of its subgroups have finite `WL`. -/
theorem finite_normalizerQuotient_weylPreimage (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)]
    [DiscreteTopology (NormalizerQuotient H)] (S : Subgroup (NormalizerQuotient H)) :
    Finite (NormalizerQuotient (weylPreimage H S)) :=
  have := hG.t2Space
  finite_normalizerQuotient_of_map_conj_le hG hH (isClosed_weylPreimage hH S) inferInstance (g := 1)
    ((mapConjSubgroup_one H).le.trans (le_weylPreimage H S))

namespace LieCongruenceAssumptions

variable {A : Type} [MulAction G A] [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ} (P : LieCongruenceAssumptions ha y₀ n)
  [T2Space A] [T2Space G] [FiniteFixedOrbits G]
  (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}) {H : Subgroup G}

variable (ha) in
/-- The relative `NH/H`-complex `(A^H, a₀)`. -/
def fixedComplex (hH : IsClosed (H : Set G)) : RelGCWComplex.{0, 0} (NormalizerQuotient H)
    (univ : Set (fixedPoints H A)) {GSuspension.fixedBase ha H} :=
  (K.closedWeylPair hH).copy rfl (Set.ext fun _ ↦ Subtype.ext_iff)

variable (ha H) in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
theorem isWeylModel_suspension :
    IsWeylModel (H := H) (X := GSuspension ha) (GSuspension.fixedIncl ha H) :=
  GSuspension.isWeylModel_fixedIncl ha H (isClosed_fixedPoints_of_subgroup H)

/-- **Restriction to fixed sets.** If `X = ΣA` and `Y` satisfy the hypotheses of II(4.19) for the
compact Lie group `G`, the spaces `X^H = Σ(A^H)` and `Y^H` satisfy them for the group `WH`, if `WH`
is finite. The integer for a subgroup of `WH` is `n(L)` for its preimage `L` in `NH`. -/
theorem weyl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    [Finite (NormalizerQuotient H)] [DiscreteTopology (NormalizerQuotient H)] :
    TopComb.CongruenceAssumptions (G := NormalizerQuotient H) (GSuspension.smul_fixedBase ha H)
      (fixedComplex ha K hH) (⟨y₀, P.base_mem H⟩ : fixedPoints H Y)
      fun S ↦ n (weylPreimage H S) := by
  have hX := isWeylModel_suspension ha H
  have hY := isWeylModel_subtype H Y
  have hLc := isClosed_weylPreimage hH
  have hLW := finite_normalizerQuotient_weylPreimage hG hH
  let KW := GSuspension.complex (GSuspension.smul_fixedBase ha H) (fixedComplex ha K hH)
  refine
    { dim_le := fun S ↦ ?_
      connected := fun S k hk ↦ subsingleton_homotopyGroup_of_homeomorph (hY.fixedHomeomorph S)
        (P.connected _ (hLc S) k hk)
      pos := fun S ↦ P.pos _ (hLc S) (hLW S)
      cohomology := fun S ↦ ⟨(P.cohomology _ (hLc S) (hLW S)).some.congr
        (hX.fixedHomeomorph S).symm⟩
      homotopy_equiv := fun S m hm ↦ nonempty_homotopyGroup_mulEquiv_of_homeomorph
        (hY.fixedHomeomorph S) (P.homotopy_equiv _ (hLc S) (hLW S) m hm)
      behaviour := fun S ↦ exists_behaviour_congr (hX.fixedHomeomorph S) (hY.fixedHomeomorph S) _
        (fun w ↦ ?_) (P.behaviour _ (hLc S) (hLW S))
      dim_above := ?_
      base_fixed := fun w ↦ ?_
      simplyConnected := ?_
      exists_isotropy := fun S ↦ ?_ }
  · exact (KW.fixedPoints_subset_of_hasCoveringDimLE
      (((hX.fixedHomeomorph S).hasCoveringDimLE _).2 (P.dim_le _ (hLc S)))).trans
        (empty_union _).le
  · obtain ⟨v, hv⟩ := exists_weylPreimage_translation w
    exact ⟨v, hv hX, hv hY⟩
  · rintro S ⟨x₀, rfl⟩
    -- the isotropy group `M` of `X` with the same fixed set
    let S := stabilizer (NormalizerQuotient H) x₀
    obtain ⟨M, hM, hLM, hMc, hMW, he⟩ := P.exists_isotropy_ge hG (hLc S) (hLW S)
    have hx₀ : GSuspension.fixedIncl ha H x₀ ∈ fixedPoints M (GSuspension ha) :=
      he.subset ((hX.mem_fixedPoints_iff S).2 fun s ↦ s.2)
    have hd : HasCoveringDimLT (fixedAbove S (GSuspension (GSuspension.smul_fixedBase ha H)))
        (n (weylPreimage H S) - 1) := by
      rw [P.dim_eq K (hLc S) (hLW S) hMc hMW (.setCongr he)]
      have hm (x : fixedAbove S (GSuspension (GSuspension.smul_fixedBase ha H))) :
          GSuspension.fixedIncl ha H x.1 ∈ fixedAbove M (GSuspension ha) := by
        refine ⟨he.subset ((hX.mem_fixedPoints_iff S).2 x.2.1), fun h ↦ x.2.2 ?_⟩
        refine le_antisymm (fun s hs ↦ ?_) fun s hs ↦ x.2.1 ⟨s, hs⟩
        induction s using QuotientGroup.induction_on with | H g =>
        have h1 : (g : G) ∈ M := h.le ((hX.map_smul g x.1).symm.trans (congrArg _ hs))
        exact hX.isEmbedding.injective ((hX.map_smul g x₀).trans (hx₀ ⟨g, h1⟩))
      have hcl : IsClosed (fixedAbove S (GSuspension (GSuspension.smul_fixedBase ha H))) := by
        rw [← isotropyIn_aboveFamily_inter (isClosed_discrete _)]
        exact (KW.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).isClosed.inter
          (isClosed_fixedPoints_of_subgroup S)
      have hce : IsClosedEmbedding fun x : fixedAbove S
          (GSuspension (GSuspension.smul_fixedBase ha H)) ↦
            (⟨_, hm x⟩ : fixedAbove M (GSuspension ha)) := by
        have h1 : IsClosedEmbedding (GSuspension.fixedIncl ha H) :=
          GSuspension.isClosedEmbedding_fixedIncl ha H (isClosed_fixedPoints_of_subgroup H)
        have h2 := h1.comp hcl.isClosedEmbedding_subtypeVal
        refine .of_continuous_injective_isClosedMap (h2.continuous.subtype_mk _)
          (fun x x' h ↦ h2.injective (congrArg Subtype.val h)) fun T hT ↦ ?_
        convert (h2.isClosedMap T hT).preimage continuous_subtype_val
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, h⟩
          exact ⟨x, hx, Subtype.ext h⟩
      exact hce.hasCoveringDimLT (P.dim_above M hM hMW)
    exact (KW.fixedAbove_subset_skeletonLT hd).trans (empty_union _).le
  · induction w using QuotientGroup.induction_on with | H g =>
    exact Subtype.ext (P.base_fixed g)
  · have h2 := P.two_le K hG (hLc ⊤) (hLW ⊤)
    have hc := P.connected _ (hLc ⊤)
    have e : fixedPoints (NormalizerQuotient H) (fixedPoints H Y) ≃ₜ
        fixedPoints (weylPreimage H ⊤) Y :=
      (Homeomorph.setCongr (s := fixedPoints (NormalizerQuotient H) (fixedPoints H Y))
        (t := fixedPoints (⊤ : Subgroup (NormalizerQuotient H)) (fixedPoints H Y))
        (Set.ext fun y ↦ ⟨fun h g ↦ h g, fun h g ↦ h ⟨g, trivial⟩⟩)).trans
        (hY.fixedHomeomorph ⊤)
    have : SimplyConnectedSpace (fixedPoints (weylPreimage H ⊤) Y) :=
      TopologicalSpace.isNConnected_one_iff_simplyConnectedSpace.mp
        ((TopologicalSpace.isNConnected_def 1 _).mpr ⟨⟨⟨y₀, P.base_mem _⟩⟩,
          fun k hk y ↦ hc k (by omega) y⟩)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨_, ⟨x, rfl⟩, hLM, -, -, he⟩ := P.exists_isotropy_ge hG (hLc S) (hLW S)
    have hx : x ∈ fixedPoints (weylPreimage H S) (GSuspension ha) :=
      he.symm.subset fun g : stabilizer G x ↦ g.2
    obtain ⟨z, rfl⟩ := hX.range_eq.ge (IsWeylModel.fixedPoints_weylPreimage_subset S hx)
    refine ⟨stabilizer _ z, ⟨z, rfl⟩, Subset.antisymm (fun u hu ↦ ?_) fun u hu s ↦
      hu ⟨s, (hX.mem_fixedPoints_iff S).1 hx s⟩⟩
    rw [← hX.mem_fixedPoints_iff, hX.weylPreimage_stabilizer]
    exact fun g ↦ (he.subset ((hX.mem_fixedPoints_iff S).2 hu)) ⟨g, g.2.2⟩

end LieCongruenceAssumptions

end TopComb
