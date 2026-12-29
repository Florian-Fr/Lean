module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Countable partitions into closed sets, and partitions of the plane into disks

* `TopComb.exists_eq_univ_of_iUnion_isClosed`: if a connected and locally connected completely
  metrizable space is the union of countably many pairwise disjoint closed sets, then one of them is
  the whole space.
* `TopComb.mk_compl_iUnion_isClosed_eq_continuum`: if at least two members of a countable family of
  pairwise disjoint closed subsets of such a separable space are nonempty, then the union of the
  family omits exactly continuum many points. `TopComb.mk_compl_iUnion_isClosed_real` is the case of
  the real line.
* `TopComb.not_isPartition_isDisk`: the plane is not a disjoint union of disks, where a disk
  (`TopComb.IsDisk`) is a set that is homeomorphic to `[0, 1]²`.
* `TopComb.not_isPartition_cubes`: more generally, `ℝ^n` with `n ≥ 1` is not a disjoint union of
  sets that are homeomorphic to `[0, 1]^n`.

The first statement is proved with Baire's theorem on the set of all points that are not interior to
a member of the family. The omitted set is a Borel set, so that it has the cardinality of the
continuum if it is not countable, and if it is countable, then its points can be added to the
family. By invariance of domain disjoint disks in the plane have disjoint nonempty interiors.
Therefore there are only countably many of them.

## References

* J. B. Wilker, *Tiling `R³` with circles and disks*, Geom. Dedicata 32 (1989), 203–209.
-/

@[expose] public section

open Function Set TopologicalSpace Topology
open scoped Cardinal unitInterval

namespace TopComb

section CountablePartition

variable {X ι : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [ConnectedSpace X]
  [LocallyConnectedSpace X] [Countable ι] {F : ι → Set X}

/-- If a connected and locally connected completely metrizable space is the union of countably many
pairwise disjoint closed sets, then one of them is the whole space. -/
theorem exists_eq_univ_of_iUnion_isClosed (hF : ∀ i, IsClosed (F i))
    (hd : Pairwise (Disjoint on F)) (hcov : ⋃ i, F i = univ) : ∃ i, F i = univ := by
  have huniq : ∀ {i j x}, x ∈ F i → x ∈ F j → i = j := fun {i j x} hi hj => by
    by_contra h
    exact disjoint_left.1 (hd h) hi hj
  by_contra! hne
  let B : Set X := (⋃ i, interior (F i))ᶜ
  have hB : IsClosed B := (isOpen_iUnion fun i => isOpen_interior).isClosed_compl
  -- the boundary points
  have hfr : ∀ {j y}, y ∈ frontier (F j) → y ∈ B ∧ y ∈ F j := fun {j y} hy => by
    have hyj : y ∈ F j := (hF j).frontier_subset hy
    refine ⟨fun h => ?_, hyj⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain rfl := huniq (interior_subset hk) hyj
    exact hy.2 hk
  have hBne : B.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
    obtain ⟨y, hy⟩ := nonempty_frontier_iff.2 ⟨⟨x, hi⟩, hne i⟩
    exact ⟨y, (hfr hy).1⟩
  have : Nonempty B := hBne.to_subtype
  have : IsCompletelyMetrizableSpace B :=
    hB.isClosedEmbedding_subtypeVal.IsCompletelyMetrizableSpace
  obtain ⟨i, ⟨b, hbB⟩, hb⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i => ((↑) : B → X) ⁻¹' F i) (fun i => (hF i).preimage continuous_subtype_val)
    (by rw [← preimage_iUnion, hcov, preimage_univ])
  obtain ⟨V, hV, hVo, hbV⟩ := mem_interior.1 hb
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hVo
  have hOB : ∀ y ∈ O, y ∈ B → y ∈ F i := fun y hy hyB => hV (a := ⟨y, hyB⟩) hy
  have hbJ : b ∈ connectedComponentIn O b := mem_connectedComponentIn hbV
  have hJ : connectedComponentIn O b ⊆ F i := fun x hx => by
    by_contra hxi
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
    have hbj : b ∉ F j := fun h => hxi (huniq h (hOB b hbV hbB) ▸ hj)
    have hsub : connectedComponentIn O b ⊆ interior (F j) ∪ (F j)ᶜ := fun y hy => by
      by_contra h
      rw [mem_union, not_or, notMem_compl_iff] at h
      obtain ⟨hyB, hyj⟩ := hfr ⟨subset_closure h.2, h.1⟩
      exact hxi (huniq hyj (hOB y (connectedComponentIn_subset _ _ hy) hyB) ▸ hj)
    refine hbj (interior_subset (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isOpen_interior (hF j).isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsub
      ⟨x, hx, (hsub hx).resolve_right (not_not_intro hj)⟩ hbJ))
  exact hbB (mem_iUnion.2 ⟨i, mem_interior.2 ⟨_, hJ, hO.connectedComponentIn, hbJ⟩⟩)

/-- **The points omitted by countably many disjoint closed sets**: if at least two members of a
countable family of pairwise disjoint closed subsets of a connected and locally connected Polish
space are nonempty, then the complement of the union has the cardinality of the continuum. -/
theorem mk_compl_iUnion_isClosed_eq_continuum [SecondCountableTopology X]
    (hF : ∀ i, IsClosed (F i)) (hd : Pairwise (Disjoint on F)) {i j : ι} (hij : i ≠ j)
    (hi : (F i).Nonempty) (hj : (F j).Nonempty) : #((⋃ i, F i)ᶜ : Set X) = 𝔠 := by
  borelize X
  have : PolishSpace X := {}
  have : StandardBorelSpace ((⋃ i, F i)ᶜ : Set X) :=
    (MeasurableSet.iUnion fun i => (hF i).measurableSet).compl.standardBorel
  suffices hc : ¬ Countable ((⋃ i, F i)ᶜ : Set X) by
    simpa using Cardinal.lift_mk_eq'.2
      ⟨(PolishSpace.measurableEquivNatBoolOfNotCountable hc).toEquiv⟩
  intro hc
  have hproper : ∀ k, F k ≠ univ := fun k hk => by
    obtain ⟨l, hl, x, hx⟩ : ∃ l, l ≠ k ∧ (F l).Nonempty := by
      by_cases h : i = k
      · exact ⟨j, fun h' => hij (h.trans h'.symm), hj⟩
      · exact ⟨i, h, hi⟩
    exact disjoint_left.1 (hd hl) hx (hk ▸ mem_univ x)
  let G : ι ⊕ ((⋃ i, F i)ᶜ : Set X) → Set X := Sum.elim F fun x => {x.1}
  obtain ⟨i | x, h⟩ := exists_eq_univ_of_iUnion_isClosed (F := G)
    (Sum.forall.2 ⟨hF, fun x => isClosed_singleton⟩) (by
      rintro (i | x) (k | y) hik
      · exact hd fun h => hik (h ▸ rfl)
      · exact disjoint_singleton_right.2 fun h => y.2 (mem_iUnion.2 ⟨_, h⟩)
      · exact disjoint_singleton_left.2 fun h => x.2 (mem_iUnion.2 ⟨_, h⟩)
      · exact disjoint_singleton.2 fun h => hik (congrArg _ (Subtype.ext h)))
    (univ_subset_iff.1 fun x _ => by
      by_cases hx : x ∈ ⋃ i, F i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨.inl i, hi⟩
      · exact mem_iUnion.2 ⟨.inr ⟨x, hx⟩, rfl⟩)
  · exact hproper i h
  · obtain ⟨y, hy⟩ := hi
    have h1 : y ∈ ({x.1} : Set X) := h.symm.subset (mem_univ y)
    exact x.2 (mem_iUnion.2 ⟨i, by rwa [← mem_singleton_iff.1 h1]⟩)

end CountablePartition

/-- **The points of a line omitted by countably many disjoint closed sets** (J. B. Wilker, *Tiling
`R³` with circles and disks*, Geom. Dedicata 32 (1989), 203–209, Lemma): the union of countably
many pairwise disjoint nonempty closed subsets of the real line omits exactly continuum many points,
if there are at least two of them. -/
theorem mk_compl_iUnion_isClosed_real {ι : Type*} [Countable ι] [Nontrivial ι] {F : ι → Set ℝ}
    (hF : ∀ i, IsClosed (F i)) (hne : ∀ i, (F i).Nonempty) (hd : Pairwise (Disjoint on F)) :
    #((⋃ i, F i)ᶜ : Set ℝ) = 𝔠 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact mk_compl_iUnion_isClosed_eq_continuum hF hd hij (hne i) (hne j)

/-! ### Partitions into disks -/

/-- A finite-dimensional real vector space of positive dimension is not a disjoint union of compact
sets with nonempty interior. -/
theorem not_isPartition_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {𝒟 : Set (Set E)}
    (h : ∀ D ∈ 𝒟, IsCompact D ∧ (interior D).Nonempty) : ¬ Setoid.IsPartition 𝒟 := by
  intro hp
  have hdisj : 𝒟.PairwiseDisjoint id := hp.pairwiseDisjoint
  have hc : 𝒟.Countable := hdisj.countable_of_nonempty_interior fun D hD => (h D hD).2
  have : Countable 𝒟 := hc.to_subtype
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : LocallyConnectedSpace E := inferInstance
  obtain ⟨D, hD⟩ := exists_eq_univ_of_iUnion_isClosed (F := fun D : 𝒟 => D.1)
    (fun D => (h D D.2).1.isClosed)
    (fun D D' hDD' => hdisj D.2 D'.2 (Subtype.coe_injective.ne hDD'))
    (by rw [← sUnion_eq_iUnion, hp.sUnion_eq_univ])
  exact noncompact_univ E (hD ▸ (h D D.2).1)

/-- A **disk** in a topological space: a set that is homeomorphic to the square `[0, 1]²`. -/
def IsDisk {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  Nonempty (I × I ≃ₜ D)

/-- `ℝ^n` with `n ≥ 1` is not a disjoint union of sets that are homeomorphic to `[0, 1]^n`. -/
theorem not_isPartition_cubes {n : ℕ} (hn : n ≠ 0) {𝒟 : Set (Set (EuclideanSpace ℝ (Fin n)))}
    (h : ∀ D ∈ 𝒟, Nonempty ((Fin n → I) ≃ₜ D)) : ¬ Setoid.IsPartition 𝒟 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine not_isPartition_isCompact fun D hD => ?_
  obtain ⟨e⟩ := h D hD
  refine ⟨isCompact_iff_compactSpace.2 e.compactSpace, ?_⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => e fun i => projIcc 0 1 zero_le_one (x i)
  have hg : Continuous g := by
    refine continuous_subtype_val.comp (e.continuous.comp (continuous_pi fun i => ?_))
    exact continuous_projIcc.comp (by fun_prop)
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i, {x | x i ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hinj : InjOn g U := fun x hx y hy hxy => by
    ext i
    have h1 := congrFun (e.injective (Subtype.coe_injective hxy)) i
    have hx' := Ioo_subset_Icc_self (mem_iInter.1 hx i)
    have hy' := Ioo_subset_Icc_self (mem_iInter.1 hy i)
    simpa [projIcc_of_mem _ hx', projIcc_of_mem _ hy'] using h1
  refine ⟨g (WithLp.toLp 2 fun _ => 1 / 2), mem_interior.2 ⟨g '' U, ?_,
    hU.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) hg.continuousOn hinj rfl, mem_image_of_mem _ ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Subtype.coe_prop _
  · exact mem_iInter.2 fun i => by norm_num

/-- **The plane is not a disjoint union of disks** (J. B. Wilker, *Tiling `R³` with circles and
disks*, Geom. Dedicata 32 (1989), 203–209, Theorem 1): there is no partition of `ℝ²` into sets that
are homeomorphic to `[0, 1]²`. -/
theorem not_isPartition_isDisk {𝒟 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : ∀ D ∈ 𝒟, IsDisk D) : ¬ Setoid.IsPartition 𝒟 :=
  not_isPartition_cubes two_ne_zero fun D hD =>
    (h D hD).map fun e => Homeomorph.finTwoArrow.trans e

end TopComb
