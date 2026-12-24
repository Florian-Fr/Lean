module

public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import TopComb.TransformationGroups.MappingSpaces
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Topological properties of orbit spaces, pull-backs and proper actions

* `isEmbedding_subMulActionQuotientMap`, `isEmbedding_mk_fixedPoints`: for an invariant subset `A`
  of a `G`-space `X`, the map `A/G → X/G` is an embedding, and so is `X^G → X/G`;
* `exists_isOpen_invariant_of_isClosed`: for compact `G`, the invariant neighbourhoods of an
  invariant closed set are cofinal;
* `regularSpace_orbitRel_quotient` and its companions: for compact `G`, the orbit space inherits
  regularity, complete regularity, normality, and complete normality (for paracompactness see
  `TopComb.paracompactSpace_orbitRel_quotient`);
* `EquivariantPullback f g`: the pull-back of two equivariant maps;
* `properSMul_of_isProperMap_of_surjective`: the image of a proper `G`-space under a proper
  equivariant surjection is a proper `G`-space;
* `properSMul_of_isCompact_closure`, `locallyCompactSpace_of_isCompact_closure`: an action on a
  locally compact Hausdorff space for which `{g | g K ∩ L ≠ ∅}` is relatively compact for compact
  `K`, `L`.

## References

* T. tom Dieck, *Transformation Groups*, Chapter I, (3.25).
* R. Engelking, *General Topology*.
-/

@[expose] public section

open Set Topology Pointwise MulAction

namespace TopComb

section Subsets

variable {G X : Type*} [Group G] [MulAction G X]

/-- The map `A/G → X/G` induced by the inclusion of an invariant subset `A ⊆ X`. -/
def subMulActionQuotientMap (A : SubMulAction G X) :
    orbitRel.Quotient G A → orbitRel.Quotient G X :=
  Quotient.map' (fun a => (a : X)) fun a b h => by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, congrArg Subtype.val hg⟩

@[simp]
theorem subMulActionQuotientMap_mk (A : SubMulAction G X) (a : A) :
    subMulActionQuotientMap A (Quotient.mk _ a) = Quotient.mk (orbitRel G X) (a : X) :=
  rfl

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- For an invariant subset `A` of a `G`-space `X`, the map `A/G → X/G` is an embedding. -/
theorem isEmbedding_subMulActionQuotientMap (A : SubMulAction G X) :
    IsEmbedding (subMulActionQuotientMap A) := by
  have hc : Continuous (subMulActionQuotientMap A) :=
    (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
  refine ⟨isInducing_iff_nhds.2 fun q => le_antisymm hc.continuousAt.le_comap ?_, ?_⟩
  · intro V hV
    induction q using Quotient.inductionOn with
    | h a =>
      have h1 := (continuous_quotient_mk' (s := orbitRel G A)).continuousAt.preimage_mem_nhds hV
      rw [nhds_subtype_eq_comap] at h1
      obtain ⟨U, hU, hUV⟩ := h1
      refine ⟨_, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hU, fun r => ?_⟩
      induction r using Quotient.inductionOn with
      | h b =>
        rintro ⟨u, hu, hub⟩
        obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact hub)
        have hg' : ((g • b : A) : X) = u := hg
        have h2 : Quotient.mk (orbitRel G A) (g • b) ∈ V :=
          hUV (show ((g • b : A) : X) ∈ U by rwa [hg'])
        rwa [show Quotient.mk (orbitRel G A) (g • b) = Quotient.mk (orbitRel G A) b from
          Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)] at h2
  · intro p q
    refine Quotient.inductionOn₂ p q fun a b h => ?_
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact h)
    exact Quotient.sound (orbitRel_apply.2 ⟨g, Subtype.ext hg⟩)

/-- For a `G`-space `X`, the map `X^G → X/G` is an embedding. -/
theorem isEmbedding_mk_fixedPoints :
    IsEmbedding fun x : fixedPoints G X => Quotient.mk (orbitRel G X) (x : X) := by
  have hc : Continuous fun x : fixedPoints G X => Quotient.mk (orbitRel G X) (x : X) :=
    continuous_quotient_mk'.comp continuous_subtype_val
  have hfix : ∀ (x : X) (y : fixedPoints G X),
      Quotient.mk (orbitRel G X) x = Quotient.mk (orbitRel G X) (y : X) → x = y := fun x y h => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact h)
    exact hg.symm.trans (y.2 g)
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm hc.continuousAt.le_comap ?_,
    fun x y h => Subtype.ext (hfix x y h)⟩
  rw [nhds_subtype_eq_comap]
  rintro V ⟨U, hU, hUV⟩
  refine ⟨_, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro y ⟨u, hu, huy⟩
  exact hUV (show (y : X) ∈ U from hfix u y huy ▸ hu)

end Subsets

section Compact

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [ContinuousSMul G X] [CompactSpace G]

/-- For a compact group, each neighbourhood of an invariant closed set contains an open invariant
neighbourhood. -/
theorem exists_isOpen_invariant_of_isClosed {A U : Set X} (hA : ∀ (g : G), ∀ a ∈ A, g • a ∈ A)
    (hU : U ∈ 𝓝ˢ A) :
    ∃ V : Set X, IsOpen V ∧ (∀ (g : G), ∀ x ∈ V, g • x ∈ V) ∧ A ⊆ V ∧ V ⊆ U := by
  have hcl : IsClosed ((univ : Set G) • (interior U)ᶜ) :=
    isClosed_univ_smul_of_compactSpace isOpen_interior.isClosed_compl
  have hmem : ∀ x, x ∈ ((univ : Set G) • (interior U)ᶜ)ᶜ ↔ ∀ g : G, g • x ∈ interior U := by
    intro x
    simp only [mem_compl_iff, mem_smul, mem_univ, true_and, not_exists, not_and]
    refine ⟨fun h g => ?_, fun h g y hy hx => ?_⟩
    · by_contra hg
      exact h g⁻¹ _ hg (inv_smul_smul g x)
    · exact hy (by simpa [← hx] using h g⁻¹)
  refine ⟨_, hcl.isOpen_compl, fun g x hx => ?_, fun a ha => ?_, fun x hx => ?_⟩
  · rw [hmem] at hx ⊢
    exact fun h => by simpa [mul_smul] using hx (h * g)
  · exact (hmem a).2 fun g => subset_interior_iff_mem_nhdsSet.2 hU (hA g a ha)
  · simpa using interior_subset ((hmem x).1 hx 1)

/-- The orbit space of a regular space under a compact group is regular. -/
theorem regularSpace_orbitRel_quotient [RegularSpace X] : RegularSpace (orbitRel.Quotient G X) := by
  refine .of_exists_mem_nhds_isClosed_subset fun q s hs => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨C, hC, hCcl, hCs⟩ := exists_mem_nhds_isClosed_subset
      ((continuous_quotient_mk' (s := orbitRel G X)).continuousAt.preimage_mem_nhds hs)
    exact ⟨_, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hC,
      isClosedMap_orbitRel_mk C hCcl, image_subset_iff.2 hCs⟩

omit [IsTopologicalGroup G] in
/-- The orbit space of a completely regular space under a compact group is completely regular. -/
theorem completelyRegularSpace_orbitRel_quotient [CompletelyRegularSpace X] :
    CompletelyRegularSpace (orbitRel.Quotient G X) := by
  refine ⟨fun q K hK hq => ?_⟩
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨f, hf, hfx, hfK⟩ := CompletelyRegularSpace.completely_regular x
      (Quotient.mk (orbitRel G X) ⁻¹' K) (hK.preimage continuous_quotient_mk') hq
    -- the infimum of `f` over the orbits of the points of `X` need not vanish outside `x`, but it
    -- vanishes at `x` and equals `1` on the invariant closed set `p⁻¹(K)`
    let F : X → unitInterval := fun y => sInf ((fun g : G => f (g • y)) '' univ)
    have hF : Continuous F := isCompact_univ.continuous_sInf (f := fun y (g : G) => f (g • y))
      (by change Continuous fun p : X × G => f (p.2 • p.1); fun_prop)
    have hinv : ∀ (g : G) (y : X), F (g • y) = F y := fun g y => by
      refine congrArg sInf (Set.ext fun t => ?_)
      simp only [image_univ, mem_range, smul_smul]
      exact ⟨fun ⟨h, hh⟩ => ⟨h * g, hh⟩, fun ⟨h, hh⟩ => ⟨h * g⁻¹, by simpa using hh⟩⟩
    refine ⟨Quotient.lift F ?_, hF.quotient_lift _, ?_, ?_⟩
    · rintro _ y ⟨g, rfl⟩
      exact hinv g y
    · refine le_antisymm (sInf_le ⟨1, mem_univ _, ?_⟩) bot_le
      simpa using hfx
    · intro r hr
      induction r using Quotient.inductionOn with
      | h y =>
        refine le_antisymm le_top (le_sInf ?_)
        rintro _ ⟨g, -, rfl⟩
        have hy : g • y ∈ Quotient.mk (orbitRel G X) ⁻¹' K := by
          rw [mem_preimage, show Quotient.mk (orbitRel G X) (g • y) = Quotient.mk (orbitRel G X) y
            from Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)]
          exact hr
        exact (hfK hy).ge

/-- Disjoint neighbourhoods of the preimages of two sets under the orbit map of a compact group
give disjoint neighbourhoods of the two sets. -/
theorem disjoint_nhdsSet_orbitRel_quotient {s t : Set (orbitRel.Quotient G X)}
    (h : Disjoint (𝓝ˢ (Quotient.mk (orbitRel G X) ⁻¹' s)) (𝓝ˢ (Quotient.mk (orbitRel G X) ⁻¹' t))) :
    Disjoint (𝓝ˢ s) (𝓝ˢ t) := by
  obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 h
  have key : ∀ {W : Set X} {r : Set (orbitRel.Quotient G X)}, IsOpen W →
      Quotient.mk (orbitRel G X) ⁻¹' r ⊆ W → r ⊆ (Quotient.mk (orbitRel G X) '' Wᶜ)ᶜ := by
    rintro W r - hr _ hq ⟨x, hx, rfl⟩
    exact hx (hr hq)
  refine separatedNhds_iff_disjoint.1 ⟨_, _,
    (isClosedMap_orbitRel_mk _ hU.isClosed_compl).isOpen_compl,
    (isClosedMap_orbitRel_mk _ hV.isClosed_compl).isOpen_compl, key hU hsU, key hV htV, ?_⟩
  rw [disjoint_left]
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    intro h1 h2
    have hxU : x ∈ U := by_contra fun hx => h1 ⟨x, hx, rfl⟩
    have hxV : x ∈ V := by_contra fun hx => h2 ⟨x, hx, rfl⟩
    exact Set.disjoint_left.1 hUV hxU hxV

/-- The orbit space of a completely normal space under a compact group is completely normal. -/
theorem completelyNormalSpace_orbitRel_quotient [CompletelyNormalSpace X] :
    CompletelyNormalSpace (orbitRel.Quotient G X) := by
  have hc : Continuous (Quotient.mk (orbitRel G X)) := continuous_quotient_mk'
  refine ⟨fun s t h1 h2 => disjoint_nhdsSet_orbitRel_quotient (completely_normal ?_ ?_)⟩
  · exact (h1.preimage _).mono_left (hc.closure_preimage_subset s)
  · exact (h2.preimage _).mono_right (hc.closure_preimage_subset t)

/-- The orbit space of a normal space under a compact group is normal. -/
theorem normalSpace_orbitRel_quotient [NormalSpace X] : NormalSpace (orbitRel.Quotient G X) := by
  have hc : Continuous (Quotient.mk (orbitRel G X)) := continuous_quotient_mk'
  exact ⟨fun s t hs ht hst => separatedNhds_iff_disjoint.2 (disjoint_nhdsSet_orbitRel_quotient
    (separatedNhds_iff_disjoint.1 (normal_separation (hs.preimage hc) (ht.preimage hc)
      (hst.preimage _))))⟩

/-- The orbit space of a separable metrizable space under a compact group is separable and
metrizable. -/
theorem separable_metrizable_orbitRel_quotient [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    TopologicalSpace.SeparableSpace (orbitRel.Quotient G X) ∧
      TopologicalSpace.MetrizableSpace (orbitRel.Quotient G X) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SecondCountableTopology (orbitRel.Quotient G X) :=
    (isOpenQuotientMap_quotientMk (Γ := G) (T := X)).secondCountableTopology
  have : RegularSpace (orbitRel.Quotient G X) := regularSpace_orbitRel_quotient
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  exact ⟨inferInstance, inferInstance⟩

end Compact

section Pullback

variable {G X Y B : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

/-- The pull-back `{(x, y) | f x = g y}` of two equivariant maps `f : X → B` and `g : Y → B`, an
invariant subspace of `X × Y` with the diagonal action. -/
def EquivariantPullback (f : EquivariantMap G X B) (g : EquivariantMap G Y B) :
    SubMulAction G (X × Y) where
  carrier := {p | f p.1 = g p.2}
  smul_mem' a p hp := by
    change f (a • p.1) = g (a • p.2)
    rw [f.map_smul, g.map_smul, show f p.1 = g p.2 from hp]

end Pullback

section Proper

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [TopologicalSpace X]
  [MulAction G Y] [TopologicalSpace Y]

/-- If `f : X → Y` is a proper equivariant surjection and `G` acts properly on `X`, then `G` acts
properly on `Y`. -/
theorem properSMul_of_isProperMap_of_surjective [ProperSMul G X] [ContinuousSMul G Y] {f : X → Y}
    (hf : IsProperMap f) (hsurj : Function.Surjective f)
    (hsmul : ∀ (g : G) (x : X), f (g • x) = g • f x) : ProperSMul G Y where
  isProperMap_smul_pair := by
    refine isProperMap_of_comp_of_surj (f := Prod.map (id : G → G) f)
      (continuous_id.prodMap hf.continuous) (by fun_prop) ?_ (Function.surjective_id.prodMap hsurj)
    have h := (hf.prodMap hf).comp (ProperSMul.isProperMap_smul_pair (G := G) (X := X))
    have he : (fun p : G × Y => (p.1 • p.2, p.2)) ∘ Prod.map (id : G → G) f =
        Prod.map f f ∘ fun p : G × X => (p.1 • p.2, p.2) :=
      funext fun p => by simp [hsmul]
    rw [he]
    exact h

variable [ContinuousSMul G X] [T2Space X]

theorem isClosed_setOf_smul_inter_nonempty {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    IsClosed {g : G | (g • K ∩ L).Nonempty} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : {g : G | (g • K ∩ L).Nonempty} =
      Prod.fst '' {p : G × K | p.1 • (p.2 : X) ∈ L} := by
    ext g
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hl⟩
      exact ⟨(g, ⟨k, hk⟩), hl, rfl⟩
    · rintro ⟨⟨g, k⟩, hl, rfl⟩
      exact ⟨_, ⟨k, k.2, rfl⟩, hl⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hL.isClosed.preimage (by fun_prop))

/-- N. Bourbaki, *Topologie générale*, III.4.5, Theorem 1: if `{g | g K ∩ L ≠ ∅}` is relatively
compact for all compact subsets `K`, `L` of the locally compact Hausdorff space `X`, then `G` acts
properly on `X`. -/
theorem properSMul_of_isCompact_closure [LocallyCompactSpace X]
    (h : ∀ K L : Set X, IsCompact K → IsCompact L →
      IsCompact (closure {g : G | (g • K ∩ L).Nonempty})) : ProperSMul G X := by
  refine MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty.2 fun {K L} hK hL => ?_
  rw [← (isClosed_setOf_smul_inter_nonempty hK hL).closure_eq]
  exact h K L hK hL

omit [T2Space X] in
/-- If `{g | g K ∩ L ≠ ∅}` is relatively compact for all compact subsets `K`, `L` of the nonempty
locally compact Hausdorff space `X`, then `G` is locally compact. -/
theorem locallyCompactSpace_of_isCompact_closure [IsTopologicalGroup G] [LocallyCompactSpace X]
    [Nonempty X]
    (h : ∀ K L : Set X, IsCompact K → IsCompact L →
      IsCompact (closure {g : G | (g • K ∩ L).Nonempty})) : LocallyCompactSpace G := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨L, hL, hxL⟩ := exists_compact_mem_nhds x
  have hn : {g : G | (g • ({x} : Set X) ∩ L).Nonempty} ∈ 𝓝 (1 : G) := by
    have hc : Continuous fun g : G => g • x := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hxL)] with g hg
    exact ⟨g • x, smul_mem_smul_set rfl, hg⟩
  exact (h {x} L isCompact_singleton hL).locallyCompactSpace_of_mem_nhds_of_group
    (Filter.mem_of_superset hn subset_closure)

end Proper

end TopComb
