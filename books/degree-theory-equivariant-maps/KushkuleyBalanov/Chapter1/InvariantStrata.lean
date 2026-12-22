module

public import TopComb.Dimension.Morita
public import TopComb.Dimension.StratifiedFrontier
public import TopComb.TransformationGroups.CountableStrata

/-!
# Chapter 1, §1.1. Invariant neighbourhoods for actions with several orbit types

For Lemma 1.6 the dimension bound can be imposed on each orbit type separately.
On the quotient we choose one frontier simultaneously small on all strata.
The relative bundle charts lift these bounds back to the original space.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

universe u v

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] [MulAction G X]
  [ContinuousSMul G X] {n : ℕ} {K W : Set X}

local notation "π" => Quotient.mk (orbitRel G X)

/-- **Lemma 1.6** (p. 16) for compact Lie groups acting on separable
metrizable spaces. For each orbit type we assume a bound on the sum of the
dimension of its image in the quotient and the dimension of one orbit. -/
theorem lemma_1_6_strata (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hd : ∀ x : X, coveringDim (quotientPointsOfType G (stabilizer G x) :
      Set (orbitRel.Quotient G X)) + coveringDim (orbit G x) ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (hK : IsClosed K) (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  have := hG.isTopologicalGroup
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have hp : Continuous π := continuous_quotient_mk'
  let T := range (orbitTypeOf G : X → OrbitType G)
  have : Countable T :=
    (countable_range_orbitTypeOf_of_secondCountableTopology (X := X) hG).to_subtype
  choose x he using fun t : T => t.property
  let H (t : T) := stabilizer G (x t)
  let P (t : T) := (pointsOfType G (H t) : Set X)
  let S (t : T) := (quotientPointsOfType G (H t) : Set (orbitRel.Quotient G X))
  have htype (t : T) (y : X) (hy : y ∈ P t) : orbitTypeOf G y = t.val :=
    (show orbitTypeOf G y = orbitTypeOf G (x t) from hy).trans (he t)
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    refine disjoint_left.mpr fun q hqi hqj => ?_
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    have hmem (t) (h : π y ∈ S t) : y ∈ P t := by
      change y ∈ pointsOfType G (H t)
      rw [← preimage_quotientPointsOfType]
      exact h
    exact hij (Subtype.ext ((htype i y (hmem i hqi)).symm.trans (htype j y (hmem j hqj))))
  choose d hd' _ using fun t : T => exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (G := G) (x := x t) (continuous_id.smul continuous_const))
  have hdim (t : T) : HasCoveringDimLE (S t) (n + 1 - d t) := by
    have h := hd (x t)
    rw [coveringDim_orbit, hd' t] at h
    exact coveringDim_le_iff.mp (le_natCast_sub_of_add_le h)
  obtain ⟨U, hu, hk, hw, hf⟩ := exists_open_stratified_frontier S
    (fun t => isLocallyClosed_quotientPointsOfType hG (H t)) hdis _ hdim
    (isClosedMap_orbitRel_mk _ hK) (isOpenMap_quotient_mk'_mul _ ho) (image_mono hs)
  let V := π ⁻¹' U
  refine ⟨V, hu.preimage hp, fun _ h => hk (mem_image_of_mem π h), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hw (hp.closure_preimage_subset U hy)
    obtain ⟨g, rfl⟩ : ∃ g : G, g • z = y := Quotient.exact hzy.symm
    exact hi g z hz
  · intro g y hy
    change π (g • y) ∈ U
    rw [quotient_mk_orbitRel_smul]
    exact hy
  let F (t) := ((↑) : frontier V → X) ⁻¹' P t
  refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := F)
    (fun t => (isLocallyClosed_pointsOfType hG (H t)).preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => ?_) fun t => ?_
  · let i : T := ⟨orbitTypeOf G y.val, y.val, rfl⟩
    exact mem_iUnion.mpr ⟨i, (he i).symm⟩
  · let B := frontier U ∩ S t
    have hB : coveringDim B + coveringDim (G ⧸ H t) ≤ n := by
      change coveringDim B + coveringDim (G ⧸ stabilizer G (x t)) ≤ n
      rw [hd' t]
      have h : HasCoveringDimLT B (n + 1 - d t) := hf t
      cases hk' : n + 1 - d t with
      | zero =>
        rw [hk', hasCoveringDimLT_zero_iff] at h
        rw [coveringDim_of_isEmpty, WithBot.bot_add]
        exact bot_le
      | succ k =>
        rw [hk'] at h
        refine (add_le_add_left (coveringDim_le_iff.mpr (show HasCoveringDimLE B k from h))
          _).trans ?_
        exact_mod_cast (by omega : k + d t ≤ n)
    have hm : MapsTo ((↑) : frontier V → X) (F t) (π ⁻¹' B ∩ P t) :=
      fun y hy => ⟨⟨hp.frontier_preimage_subset U y.2, ⟨y.val, hy, rfl⟩⟩, hy⟩
    exact (IsEmbedding.subtypeVal.restrict hm).hasCoveringDimLE
      (coveringDim_le_iff.mp
        ((coveringDim_preimage_orbitRel_inter_pointsOfType_le hG (H t) B).trans hB))

/-- Lemma 1.6 with only an ambient dimension bound when each stratum in
the orbit space is locally Euclidean. -/
theorem lemma_1_6_of_locallyEuclidean_strata (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hl : ∀ (H : Subgroup G) (q : quotientPointsOfType G H (X := X)),
      ∃ k, IsLocallyEuclideanAt q k)
    (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K) (ho : IsOpen W)
    (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n :=
  lemma_1_6_strata hG (fun x =>
    (coveringDim_quotientPointsOfType_add_le_of_locallyEuclidean hG x
      (hl (stabilizer G x))).trans (coveringDim_le_iff.mpr hd)) hK ho hs hi

/-- Lemma 1.6 for locally smooth actions in bounded covering dimension.
The ambient space may have components of different dimensions. -/
theorem lemma_1_6_locallySmooth_of_dim (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (hd : HasCoveringDimLE X (n + 1))
    (hK : IsClosed K) (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n :=
  lemma_1_6_of_locallyEuclidean_strata hG
    (exists_isLocallyEuclideanAt_quotientPointsOfType hG hX) hd hK ho hs hi

/-- Lemma 1.6 when the product dimension formula with a Euclidean factor
holds on each orbit stratum in the quotient. -/
theorem lemma_1_6_of_prod_euclidean (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hp : ∀ x : X, let B := quotientPointsOfType G (stabilizer G x) (X := X)
      ∀ d : ℕ, coveringDim B + d ≤ coveringDim (B × EuclideanSpace ℝ (Fin d)))
    (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K) (ho : IsOpen W)
    (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n :=
  lemma_1_6_strata hG (fun x =>
    (coveringDim_quotientPointsOfType_add_le_of_prod_euclidean hG x (hp x)).trans
      (coveringDim_le_iff.mpr hd)) hK ho hs hi

/-- Lemma 1.6 when every stratum in the quotient has dimension at most one.
No local smoothness or manifold assumptions are needed. -/
theorem lemma_1_6_of_strata_dim_le_one (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hb : ∀ x : X, HasCoveringDimLE (quotientPointsOfType G (stabilizer G x) (X := X)) 1)
    (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K) (ho : IsOpen W)
    (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact lemma_1_6_of_prod_euclidean hG
    (fun x d => (coveringDim_prod_euclidean_eq_of_dim_le_one (hb x) d).ge) hd hK ho hs hi

/-- Lemma 1.6 when the covering dimension of each quotient stratum is
detected by a relative Čech group of a closed pair. -/
theorem lemma_1_6_of_strata_cohomology (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (hb : ∀ x : X, let B := quotientPointsOfType G (stabilizer G x) (X := X)
      ∃ (k : ℕ) (A : Set B), HasCoveringDimLE B k ∧ IsClosed A ∧
        Nontrivial (Cech.cohomology PUnit.{1} B A M k))
    (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K) (ho : IsOpen W)
    (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  refine lemma_1_6_of_prod_euclidean hG ?_ hd hK ho hs hi
  intro x _ d
  obtain ⟨k, A, hk, ha, hn⟩ := hb x
  exact (coveringDim_prod_euclidean_eq_of_nontrivial_cohomology hk ha hn d).ge

end KushkuleyBalanov
