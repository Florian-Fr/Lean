module

public import TopComb.Dimension.MetrizableFrontier
public import TopComb.TransformationGroups.WeylDimension
import TopComb.Dimension.DisjointRefinement
import Mathlib.Topology.ShrinkingLemma

/-!
# Chapter 1, §1.1. Small frontiers in metric spaces

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, pp. 16 and
20–21, for arbitrary metrizable spaces. The spaces are not assumed separable.

* `lemma_1_3_metric`: Lemma 1.3, small neighbourhoods of closed sets with frontiers of smaller
  dimension;
* `lemma_1_6`: Lemma 1.6, invariant neighbourhoods with frontiers of smaller dimension, for a
  compact Lie group acting with finitely many orbit types. The book assumes that the invariant set
  `F` is compact; here it is closed, and `lemma_1_6_countable` allows countably many orbit types;
* `lemma_1_14_closure_metric`: the disjoint refinements of Lemma 1.14.

`HasCoveringDimLE X n` means `dim X ≤ n` and `HasCoveringDimLT X n` means `dim X < n`. For `n = 0`
the frontiers in Lemmas 1.3 and 1.6 are empty.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

section Frontier

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {n : ℕ} {K W : Set X}

/-- **Lemma 1.3** (p. 16). In a metrizable space `X` with `dim X ≤ n`, every neighbourhood `W` of a
closed set `K` contains the closure of an open set `V ⊇ K` with `dim ∂V < n`. -/
theorem lemma_1_3_metric (hd : HasCoveringDimLE X n) (hK : IsClosed K) (ho : IsOpen W)
    (hs : K ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧ HasCoveringDimLT (frontier V) n :=
  exists_open_frontier_hasCoveringDimLT hd hK ho hs

/-- **Lemma 1.14** (pp. 20–21) for metrizable spaces of dimension at most `n + 1`, with the
covering condition on the closures. The uncovered set and each frontier have dimension at most
`n`. -/
theorem lemma_1_14_closure_metric {ι : Type*} {U : ι → Set X} (hd : HasCoveringDimLE X (n + 1))
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, LocallyFinite V ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, closure (V i) ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (⋃ i, closure (V i)) = univ ∧ HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n ∧
      ∀ i, HasCoveringDimLE (frontier (V i)) n := by
  obtain ⟨R, hr, hrc, hrl, hru⟩ := precise_refinement U ho hc
  obtain ⟨F, hf, hF, hfr⟩ := exists_iUnion_eq_closed_subset hr hrl.point_finite hrc
  choose A ha hfa har hdim using fun i => lemma_1_3_metric hd (hF i) (hr i) (hfr i)
  have hla : LocallyFinite A := hrl.subset fun i => subset_closure.trans (har i)
  have hca : ⋃ i, A i = univ := eq_univ_of_univ_subset (hf.ge.trans (iUnion_mono hfa))
  obtain ⟨V, hv, hva, hdisj, hcov, hbound⟩ :=
    exists_disjoint_refinement_of_small_frontiers ha hla hca hdim
  refine ⟨V, hla.subset hva, hv, fun i => (closure_mono (hva i)).trans ((har i).trans (hru i)),
    hdisj, hcov, hbound, fun i => (IsEmbedding.inclusion ?_).hasCoveringDimLE hbound⟩
  intro x hx hx'
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
  by_cases hij : i = j
  · subst j
    exact hx.2 (by rwa [(hv i).interior_eq])
  · have hs : V i ⊆ (V j)ᶜ := fun _ hy => disjoint_left.mp (hdisj hij) hy
    exact closure_minimal hs (hv j).isClosed_compl hx.1 hj

end Frontier

section Invariant

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X] {n : ℕ}
  {F W : Set X}

local notation "π" => Quotient.mk (orbitRel G X)

/-- **Lemma 1.6** (p. 16) for a compact Lie group acting with countably many orbit types on a
metrizable space `X` with `dim X ≤ n`. Every invariant neighbourhood `W` of a closed set `F`
contains the closure of an invariant open set `V ⊇ F` with `dim ∂V < n`. -/
theorem lemma_1_6_countable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hT : (range (orbitTypeOf G : X → OrbitType G)).Countable) (hd : HasCoveringDimLE X n)
    (hF : IsClosed F) (ho : IsOpen W) (hs : F ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLT (frontier V) n := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have hp : Continuous π := continuous_quotient_mk'
  let T := range (orbitTypeOf G : X → OrbitType G)
  have : Countable T := hT.to_subtype
  choose x he using fun t : T => t.property
  let H (t : T) := stabilizer G (x t)
  let P (t : T) := (pointsOfType G (H t) : Set X)
  let S (t : T) := (quotientPointsOfType G (H t) : Set (orbitRel.Quotient G X))
  have hdis : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    refine disjoint_left.mpr fun q hqi hqj => hij (Subtype.ext ?_)
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    have hmem (t) (h : π y ∈ S t) : orbitTypeOf G y = t.val := by
      have h' : y ∈ pointsOfType G (H t) := by
        rw [← preimage_quotientPointsOfType]
        exact h
      exact (show orbitTypeOf G y = orbitTypeOf G (x t) from h').trans (he t)
    exact (hmem i hqi).symm.trans (hmem j hqj)
  choose d hd' _ using fun t : T => exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (G := G) (x := x t) (continuous_id.smul continuous_const))
  have hdim (t : T) : HasCoveringDimLE (S t) (n - d t) := by
    have h := (coveringDim_quotientPointsOfType_add_orbit_le hG (x t)).trans
      (coveringDim_le_iff.mpr hd)
    rw [coveringDim_orbit, hd' t] at h
    exact coveringDim_le_iff.mp (le_natCast_sub_of_add_le h)
  obtain ⟨U, hu, hk, hw, hf⟩ := exists_open_stratified_frontier_of_metrizable S
    (fun t => isLocallyClosed_quotientPointsOfType hG (H t)) hdis _ hdim
    (isClosedMap_orbitRel_mk _ hF) (isOpenMap_quotient_mk'_mul _ ho) (image_mono hs)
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
  let E (t) := ((↑) : frontier V → X) ⁻¹' P t
  have hE : ⋃ t, E t = univ := eq_univ_of_forall fun y =>
    let i : T := ⟨orbitTypeOf G y.val, y.val, rfl⟩
    mem_iUnion.mpr ⟨i, (he i).symm⟩
  have hm (t) : MapsTo ((↑) : frontier V → X) (E t) (π ⁻¹' (frontier U ∩ S t) ∩ P t) :=
    fun y hy => ⟨⟨hp.frontier_preimage_subset U y.2, ⟨y.val, hy, rfl⟩⟩, hy⟩
  have hempty (t) (h : n ≤ d t) (y : E t) : False := by
    have h1 : HasCoveringDimLT (frontier U ∩ S t : Set _) (n - d t) := hf t
    rw [Nat.sub_eq_zero_of_le h, hasCoveringDimLT_zero_iff] at h1
    exact h1.false ⟨_, (hm t y.2).1⟩
  cases n with
  | zero =>
    refine hasCoveringDimLT_zero_iff.mpr ⟨fun y => ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hE.ge (mem_univ y))
    exact hempty t (Nat.zero_le _) ⟨y, ht⟩
  | succ n =>
    refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := E)
      (fun t => (isLocallyClosed_pointsOfType hG (H t)).preimage continuous_subtype_val) hE
      fun t => ?_
    rcases le_or_gt (n + 1) (d t) with hn | hn
    · have : IsEmpty (E t) := ⟨hempty t hn⟩
      exact hasCoveringDimLT_of_isEmpty _ _
    · let B := frontier U ∩ S t
      obtain ⟨k, hk'⟩ : ∃ k, n + 1 - d t = k + 1 := ⟨n - d t, by omega⟩
      have h : HasCoveringDimLT B (n + 1 - d t) := hf t
      rw [hk'] at h
      have hB : coveringDim B + coveringDim (G ⧸ H t) ≤ n := by
        change coveringDim B + coveringDim (G ⧸ stabilizer G (x t)) ≤ n
        rw [hd' t]
        refine (add_le_add_left (coveringDim_le_iff.mpr (show HasCoveringDimLE B k from h))
          _).trans ?_
        exact_mod_cast (by omega : k + d t ≤ n)
      exact (IsEmbedding.subtypeVal.restrict (hm t)).hasCoveringDimLE
        (coveringDim_le_iff.mp
          ((coveringDim_preimage_orbitRel_inter_pointsOfType_le hG (H t) B).trans hB))

/-- **Lemma 1.6** (p. 16). Let a compact Lie group `G` act with finitely many orbit types on a
metrizable space `X` with `dim X ≤ n`. Every invariant neighbourhood `W` of a closed set `F`
contains the closure of an invariant open set `V ⊇ F` with `dim ∂V < n`. -/
theorem lemma_1_6 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hT : (range (orbitTypeOf G : X → OrbitType G)).Finite) (hd : HasCoveringDimLE X n)
    (hF : IsClosed F) (ho : IsOpen W) (hs : F ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLT (frontier V) n :=
  lemma_1_6_countable hG hT.countable hd hF ho hs hi

end Invariant

end KushkuleyBalanov
