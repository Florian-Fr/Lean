module

public import TopComb.CompactLie.WeylEuler
import TauCeti.GroupTheory.Coset.Basic
import KushkuleyBalanov.Chapter3.Normalizer

/-!
# Chapter 3, §3. Euler characteristics of intermediate homogeneous spaces

Let T be a maximal torus of a compact Lie group G and N its normalizer.
For T ≤ K ≤ N the projection from G/K to G/N is a finite covering. Since
the Euler characteristic of G/N is one, the number of sheets gives the
Euler characteristic of G/K directly. For finite-index closed subgroups
the formula follows because the torus fixes every point of the quotient.
For arbitrary closed K containing T the formula is equivalent to
multiplicativity of the Euler characteristic along G/T → G/K.
-/

@[expose] public section

open Function Set Topology TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace KushkuleyBalanov

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T K N : Subgroup G}

/-- The projection onto a coarser coset space is open. -/
private theorem isOpenMap_projection (h : K ≤ N) :
    IsOpenMap (Subgroup.quotientMapOfLE h) := by
  intro U hU
  have he : Subgroup.quotientMapOfLE h '' U =
      (QuotientGroup.mk : G → G ⧸ N) '' ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' U) := by
    conv_lhs => rw [← image_preimage_eq U QuotientGroup.mk_surjective, ← image_comp]
    rfl
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ (hU.preimage QuotientGroup.continuous_mk)

/-- If G/T projects locally homeomorphically onto G/N, the same is true
of the intermediate quotient G/K. -/
theorem isLocalHomeomorph_intermediate_projection (ht : T ≤ K) (hk : K ≤ N)
    (hp : IsLocalHomeomorph (Subgroup.quotientMapOfLE (ht.trans hk))) :
    IsLocalHomeomorph (Subgroup.quotientMapOfLE hk) := by
  let p := Subgroup.quotientMapOfLE ht
  let q := Subgroup.quotientMapOfLE hk
  have hc : Continuous q := continuous_id.quotient_map' _
  have he (x : G ⧸ T) : q (p x) = Subgroup.quotientMapOfLE (ht.trans hk) x := by
    induction x using QuotientGroup.induction_on with | H g => rfl
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨U, ho, hg, hi⟩ := hp.isLocallyInjective (g : G ⧸ T)
  have hv := isOpenMap_projection ht U ho
  refine ⟨p '' U, hv.mem_nhds ⟨_, hg, rfl⟩, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ ?_⟩
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ h
    exact Subtype.ext (congrArg p (hi ha hb ((he a).symm.trans (h.trans (he b)))))
  · intro W hw
    rw [domRestrict_eq, image_comp]
    exact isOpenMap_projection hk _ (hv.isOpenMap_subtype_val W hw)

/-- If T is closed and has finite index in N, every intermediate subgroup is closed. -/
theorem isClosed_intermediate_subgroup (ht : T ≤ K) (hk : K ≤ N)
    (hc : IsClosed (T : Set G)) (hf : T.relIndex N ≠ 0) : IsClosed (K : Set G) := by
  have : IsClosed (T : Set G) := hc
  let π := (QuotientGroup.mk : G → G ⧸ T)
  have hfin : (π '' (K : Set G)).Finite := by
    let b := ((1 : G) : G ⧸ N)
    have h : (Subgroup.quotientMapOfLE (ht.trans hk) ⁻¹' {b}).Finite :=
      finite_coe_iff.mp (Nat.finite_of_card_ne_zero
        ((Subgroup.card_fiber_quotientMapOfLE (ht.trans hk) b).trans_ne hf))
    refine h.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact QuotientGroup.eq.mpr (by simpa using inv_mem (hk hg) : g⁻¹ * 1 ∈ N)
  have he : π ⁻¹' (π '' (K : Set G)) = K := by
    refine Subset.antisymm ?_ (subset_preimage_image π _)
    rintro g ⟨a, ha, he⟩
    simpa using K.mul_mem ha (ht (QuotientGroup.eq.mp he))
  rw [← he]
  exact hfin.isClosed.preimage QuotientGroup.continuous_mk

end Quotient

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {T K : Subgroup G}

include I

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A subgroup lying between a maximal torus and its normalizer is closed. -/
theorem isClosed_of_le_normalizer_of_isMaximalTorus (hT : IsMaximalTorus T)
    (ht : T ≤ K) (hk : K ≤ Subgroup.normalizer (T : Set G)) : IsClosed (K : Set G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : Finite T.normalizerQuotient := hT.finite_normalizerQuotient (I := I)
  exact isClosed_intermediate_subgroup ht hk (TopComb.isClosed_of_isMaximalTorus I hT)
    (show Nat.card T.normalizerQuotient ≠ 0 from Nat.card_pos.ne')

/-- The projection from G/K to G/N(T) is a covering when T ≤ K ≤ N(T). -/
theorem isCoveringMap_quotientMapOfLE_intermediate (hT : IsMaximalTorus T)
    (ht : T ≤ K) (hk : K ≤ Subgroup.normalizer (T : Set G)) :
    IsCoveringMap (Subgroup.quotientMapOfLE hk) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (K : Set G) := isClosed_of_le_normalizer_of_isMaximalTorus I hT ht hk
  have : IsClosed (Subgroup.normalizer (T : Set G) : Set G) :=
    TopComb.isClosed_normalizer_of_isMaximalTorus I hT
  have hloc := isLocalHomeomorph_intermediate_projection ht hk
    (TopComb.isCoveringMap_quotientMapOfLE_normalizer I hT).isLocalHomeomorph
  exact hloc.isCoveringMap_of_isProperMap hloc.continuous.isProperMap

/-- **Lemma 3.9** (p. 72) for subgroups between T and its normalizer.
The Euler characteristic counts the cosets of K in the normalizer. -/
theorem lemma_3_9_of_le_normalizer (hT : IsMaximalTorus T)
    (ht : T ≤ K) (hk : K ≤ Subgroup.normalizer (T : Set G)) :
    haveI := TopComb.finiteCWType_quotient I
      (isClosed_of_le_normalizer_of_isMaximalTorus I hT ht hk)
    eulerChar (G ⧸ K) = K.relIndex (Subgroup.normalizer (T : Set G)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (Subgroup.normalizer (T : Set G) : Set G) :=
    TopComb.isClosed_normalizer_of_isMaximalTorus I hT
  have := TopComb.finiteCWType_quotient I (TopComb.isClosed_normalizer_of_isMaximalTorus I hT)
  have hp := isCoveringMap_quotientMapOfLE_intermediate I hT ht hk
  have hfin := hp.isProperMap_iff_finite_fiber.mp hp.continuous.isProperMap
  have h := eulerChar_eq_mul_of_isCoveringMap hp hfin
    (d := K.relIndex (Subgroup.normalizer (T : Set G)))
    (fun b => Subgroup.card_fiber_quotientMapOfLE hk b)
  rw [TopComb.eulerChar_quotient_normalizer I hT, mul_one] at h
  exact h

/-- **Lemma 3.9** for closed subgroups of finite index. A torus acts
trivially on a discrete space, so T ≤ K follows automatically. -/
theorem lemma_3_9_of_finiteIndex (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G))
    [K.FiniteIndex] :
    haveI := TopComb.finiteCWType_quotient I hK
    eulerChar (G ⧸ K) = K.relIndex (Subgroup.normalizer (T : Set G)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
  have hfix (x : G ⧸ K) (t : T) : t • x = x := by
    have h : Continuous fun a : T => a • x := by fun_prop
    exact (h.isConst_of_preconnectedSpace t 1).trans (one_smul T x)
  have ht : T ≤ K := by
    intro g hg
    have he : ((1 : G) : G ⧸ K) = g := by
      simpa [MulAction.Quotient.smul_coe] using (hfix (1 : G) ⟨g, hg⟩).symm
    simpa using QuotientGroup.eq.mp he
  have he : MulAction.fixedPoints T (G ⧸ K) = univ := eq_univ_of_forall hfix
  have h := (lemma_3_9_fixed_cosets (TopComb.isFiniteDimRealLieGroup_of_lieGroup I G)
    hT hK ht).trans (card_normalizerCosets _ _)
  rw [he, Nat.card_congr (Equiv.Set.univ _)] at h
  rw [eulerChar_of_discreteTopology, h]

/-- For any closed subgroup K, the space K/(K ∩ T) has finite CW type. -/
theorem finiteCWType_flag_fiber (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G)) :
    FiniteCWType (K ⧸ T.subgroupOf K) := by
  obtain ⟨_, d, _, hL⟩ := TopComb.isFiniteDimRealLieGroup_subgroup_of_isClosed
    (TopComb.isFiniteDimRealLieGroup_of_lieGroup I G) K hK
  have : LieGroup (𝓡 d) ∞ K := hL
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact TopComb.finiteCWType_quotient (𝓡 d)
    ((TopComb.isClosed_of_isMaximalTorus I hT).preimage continuous_subtype_val)

/-- The Euler characteristic of the fibre of G/T → G/K is the index
of T in its normalizer in K. -/
theorem eulerChar_flag_fiber (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G)) (ht : T ≤ K) :
    haveI := finiteCWType_flag_fiber I hT hK
    eulerChar (K ⧸ T.subgroupOf K) = T.relIndex (K ⊓ Subgroup.normalizer (T : Set G)) := by
  obtain ⟨_, d, _, hL⟩ := TopComb.isFiniteDimRealLieGroup_subgroup_of_isClosed
    (TopComb.isFiniteDimRealLieGroup_of_lieGroup I G) K hK
  have : LieGroup (𝓡 d) ∞ K := hL
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hm : TopComb.IsMaximalTorusOf K T :=
    TopComb.isMaximalTorusOf_of_forall hT.isTorus ht fun _ hs h _ => (hT.eq_of_le hs h).symm
  rw [TopComb.eulerChar_quotient_maximalTorus (𝓡 d) hm.2]
  change ((T.subgroupOf K).relIndex (Subgroup.normalizer (T.subgroupOf K : Set K)) : ℤ) = _
  have he : (Subgroup.normalizer (T : Set G)).subgroupOf K =
      (K ⊓ Subgroup.normalizer (T : Set G)).subgroupOf K := by
    rw [inf_comm, Subgroup.inf_subgroupOf_right]
  rw [← Subgroup.subgroupOf_normalizer_eq ht, he, Subgroup.relIndex_subgroupOf inf_le_left]

/-- **Lemma 3.9**, reduction for all closed maximal-rank subgroups.
The formula is equivalent to multiplicativity along the flag bundle. -/
theorem lemma_3_9_iff_multiplicativity (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G))
    (ht : T ≤ K) :
    haveI := TopComb.finiteCWType_quotient I hK
    haveI := TopComb.finiteCWType_quotient I (TopComb.isClosed_of_isMaximalTorus I hT)
    haveI := finiteCWType_flag_fiber I hT hK
    eulerChar (G ⧸ K) = K.relIndex (Subgroup.normalizer (T : Set G)) ↔
      eulerChar (G ⧸ T) = eulerChar (K ⧸ T.subgroupOf K) * eulerChar (G ⧸ K) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite T.normalizerQuotient := hT.finite_normalizerQuotient (I := I)
  have he : T.relIndex (K ⊓ Subgroup.normalizer (T : Set G)) *
      K.relIndex (Subgroup.normalizer (T : Set G)) = Nat.card T.normalizerQuotient :=
    card_relativeWeyl_mul ht
  have hn : (T.relIndex (K ⊓ Subgroup.normalizer (T : Set G)) : ℤ) ≠ 0 := by
    exact_mod_cast ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (dvd_of_mul_right_eq _ he)
  rw [TopComb.eulerChar_quotient_maximalTorus I hT, eulerChar_flag_fiber I hT hK ht,
    ← he, Nat.cast_mul, mul_right_inj' hn, eq_comm]

end Euler

end KushkuleyBalanov
