module

public import TopComb.ConfigurationIndex.TupleAction
public import TopComb.ConfigurationCohomology.Equivariance
public import TopComb.ElementaryAbelianIndex.InducedModules

/-!
# The partitions that are not invariant, and partitions into pairs

Let a group `G` act on a finite set `ι` and let `V` be a real vector space of dimension `d ≥ 2`. The
cohomology of the configuration space `F(V, ι)` in degree `(d - 1) (n - j)`, `n = |ι|`, is the
direct sum of summands for the partitions of `ι` with `j` blocks, and `G` permutes the summands.

* `nonInvariantPart`: the sum of the summands of the partitions that are not invariant under `G`;
  this subrepresentation is properly induced (`isProperlyInduced_nonInvariantPart`);
* `mem_nonInvariantPart`: it contains the classes whose components at the invariant partitions are
  zero;
* `finrank_cohomology_blockConfiguration_le_one`: if the blocks of a partition `π` with `j` blocks
  have at most two elements, the summand of `π` in degree `(d - 1) (n - j)` has rank at most one.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
-/

@[expose] public section

noncomputable section

open Set Function CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing
  TopComb.JoinBorel
open scoped TopComb.ConfigurationIndex

namespace TopComb

/-- A subrepresentation that is the sum of independent submodules which the group permutes without a
fixed summand is properly induced. -/
theorem isProperlyInduced_toRepresentation {k G M : Type} [CommRing k] [Group G] [AddCommGroup M]
    [Module k M] {ρ : Representation k G M} {I : Type} [Finite I] [MulAction G I]
    {N : I → Submodule k M} (h : iSupIndep N) (hN : ∀ g i, (N i).map (ρ g) ≤ N (g • i))
    (hf : ∀ i : I, ∃ g : G, g • i ≠ i) (L : Subrepresentation ρ) (hL : L.toSubmodule = iSup N) :
    IsProperlyInduced L.toRepresentation := by
  have hle (i : I) : N i ≤ L.toSubmodule := hL ▸ le_iSup N i
  have hmap (i : I) : ((N i).comap L.toSubmodule.subtype).map L.toSubmodule.subtype = N i := by
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.2 (hle i)
  refine ⟨I, inferInstance, inferInstance, fun i ↦ (N i).comap L.toSubmodule.subtype, hf,
    fun i ↦ ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    refine Subtype.ext (Submodule.disjoint_def.1 (h i) x.1 hx ?_)
    have h₁ := Submodule.mem_map_of_mem (f := L.toSubmodule.subtype) hx'
    simp only [Submodule.map_iSup, hmap] at h₁
    exact h₁
  · refine Submodule.map_injective_of_injective L.toSubmodule.injective_subtype ?_
    simp only [Submodule.map_iSup, hmap, Submodule.map_top, Submodule.range_subtype]
    exact hL.symm
  · rintro g i _ ⟨x, hx, rfl⟩
    exact hN g i (Submodule.mem_map_of_mem hx)

namespace ConfigurationCohomology

variable (R : Type) [CommRing R] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}

/-! ### The sum of the summands of the partitions that are not invariant -/

section NonInvariant

variable (G ι) [Group G] [MulAction G ι] (j : ℕ)

/-- The partitions of the `G`-set `ι` with `j` blocks that are not invariant under `G`. -/
def NonInvariantBlocks : Type :=
  {B : Blocks ι j // ∃ g : G, MulAction.toPermHom G ι g • B.1 ≠ B.1}

variable {G ι j}

instance [Finite ι] : Finite (NonInvariantBlocks ι G j) := inferInstanceAs (Finite (Subtype _))

/-- The action of `G` on the partitions that are not invariant. -/
instance nonInvariantBlocksAction : MulAction G (NonInvariantBlocks ι G j) where
  smul g B := ⟨MulAction.toPermHom G ι g • B.1, by
    obtain ⟨h, hh⟩ := B.2
    refine ⟨g * h * g⁻¹, fun h' ↦ hh ?_⟩
    have h₁ : MulAction.toPermHom G ι g • MulAction.toPermHom G ι h • B.1.1 =
        MulAction.toPermHom G ι g • B.1.1 := by
      refine Eq.trans ?_ h'
      change _ = MulAction.toPermHom G ι (g * h * g⁻¹) • MulAction.toPermHom G ι g • B.1.1
      rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    exact smul_left_cancel _ h₁⟩
  one_smul B := Subtype.ext ((congrArg (· • B.1) (map_one _)).trans (one_smul _ _))
  mul_smul g h B := Subtype.ext ((congrArg (· • B.1) (map_mul _ g h)).trans (mul_smul _ _ _))

theorem coe_smul_nonInvariantBlocks (g : G) (B : NonInvariantBlocks ι G j) :
    (g • B).1.1 = MulAction.toPermHom G ι g • B.1.1 := rfl

theorem exists_smul_ne_nonInvariantBlocks (B : NonInvariantBlocks ι G j) : ∃ g : G, g • B ≠ B := by
  obtain ⟨g, hg⟩ := B.2
  exact ⟨g, fun h ↦ hg (congrArg (fun C ↦ C.1.1) h)⟩

variable {V}

omit [NormedSpace ℝ V] in
theorem map_cohomologyRepresentation_partitionSummand (i : ℕ) (g : G)
    (B : NonInvariantBlocks ι G j) :
    (partitionSummand R V B.1.1 i).map (cohomologyRepresentation G R (InjTuple V ι) i g) =
      partitionSummand R V (g • B).1.1 i := by
  rw [ConfigurationIndex.cohomologyRepresentation_injTuple]
  exact map_permuteRep_partitionSummand R i _ _

variable (V G ι j)

/-- **The sum of the summands of the partitions with `j` blocks that are not invariant** under `G`,
as a subrepresentation of the cohomology of the configuration space `F(V, ι)` in the degree
`(d - 1) (n - j)`. -/
def nonInvariantPart (d : ℕ) : Subrepresentation
    (cohomologyRepresentation G R (InjTuple V ι) ((d - 1) * (Nat.card ι - j))) where
  toSubmodule := ⨆ B : NonInvariantBlocks ι G j, partitionSummand R V B.1.1 _
  apply_mem_toSubmodule g u hu := by
    have h := Submodule.mem_map_of_mem
      (f := cohomologyRepresentation G R (InjTuple V ι) ((d - 1) * (Nat.card ι - j)) g) hu
    rw [Submodule.map_iSup] at h
    refine (iSup_le fun B ↦ ?_ : _ ≤ ⨆ B : NonInvariantBlocks ι G j, partitionSummand R V B.1.1 _) h
    rw [map_cohomologyRepresentation_partitionSummand]
    exact le_iSup (fun B : NonInvariantBlocks ι G j ↦ partitionSummand R V B.1.1 _) (g • B)

variable {V G ι j} [Finite ι] {d : ℕ} (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
  (hj : j ≤ Nat.card ι)
include hd hV hj

/-- The sum of the summands of the partitions that are not invariant is properly induced. -/
theorem isProperlyInduced_nonInvariantPart :
    IsProperlyInduced (nonInvariantPart R V ι G j d).toRepresentation := by
  classical
  have h := (isInternal_partitionSummand R hd hV hj).submodule_iSupIndep
  exact isProperlyInduced_toRepresentation (h.comp (f := fun B : NonInvariantBlocks ι G j ↦ B.1)
    Subtype.val_injective) (fun g B ↦ (map_cohomologyRepresentation_partitionSummand R _ g B).le)
      exists_smul_ne_nonInvariantBlocks _ rfl

/-- Every class of degree `(d - 1) (n - j)` is a sum of classes of the summands of the partitions
with `j` blocks. -/
theorem exists_sum_partitionSummand [Fintype (Blocks ι j)]
    (u : CohomologyGroup R (TopCat.of (InjTuple V ι)) ((d - 1) * (Nat.card ι - j))) :
    ∃ x : ∀ B : Blocks ι j, partitionSummand R V B.1 ((d - 1) * (Nat.card ι - j)),
      ∑ B, (x B).1 = u := by
  classical
  have h : u ∈ ⨆ B : Blocks ι j, partitionSummand R V B.1 ((d - 1) * (Nat.card ι - j)) := by
    rw [(isInternal_partitionSummand R hd hV hj).submodule_iSup_eq_top]
    trivial
  obtain ⟨x, hx⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ u).1 h
  refine ⟨x, ?_⟩
  rw [← hx, DFinsupp.sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun B _ hB ↦ ?_).symm
  rw [DFinsupp.notMem_support_iff.1 hB]
  rfl

omit [NormedSpace ℝ V] [Finite ι] hd hV hj in
/-- A class whose components at the invariant partitions are zero lies in the sum of the summands of
the other partitions. -/
theorem mem_nonInvariantPart [Fintype (Blocks ι j)]
    (x : ∀ B : Blocks ι j, partitionSummand R V B.1 ((d - 1) * (Nat.card ι - j)))
    (hx : ∀ B : Blocks ι j, (∀ g : G, MulAction.toPermHom G ι g • B.1 = B.1) → x B = 0) :
    ∑ B, (x B).1 ∈ (nonInvariantPart R V ι G j d).toSubmodule := by
  refine sum_mem fun B _ ↦ ?_
  by_cases hB : ∀ g : G, MulAction.toPermHom G ι g • B.1 = B.1
  · rw [hx B hB]
    exact zero_mem _
  · push Not at hB
    exact le_iSup (fun B : NonInvariantBlocks ι G j ↦ partitionSummand R V B.1.1 _) ⟨B, hB⟩ (x B).2

end NonInvariant

/-! ### Partitions into pairs -/

section Pairs

/-- A forest is determined by its components if they have at most two elements. -/
theorem eq_of_forestPartition_eq {n : ℕ} {g g' : Fin n → Fin n} (hg : ∀ i, i ≤ g i)
    (hg' : ∀ i, i ≤ g' i) (h : forestPartition g = forestPartition g')
    (h₂ : ∀ a b c, forestPartition g a b → forestPartition g a c → a = b ∨ a = c ∨ b = c) :
    g = g' := by
  -- if `g` has no edge at `i`, no greater vertex lies in the component of `i`
  have key {f f' : Fin n → Fin n} (hf : ∀ i, i ≤ f i) (hf' : ∀ i, i ≤ f' i)
      (h : forestPartition f = forestPartition f') {i : Fin n} (hi : f i = i) : f' i = i := by
    have h₁ : forestPartition f i (f' i) := h ▸ (forestPartition_le_iff hf').1 le_rfl i
    have h₃ : forestRoot f i = forestRoot f (f' i) := h₁
    rw [forestRoot_of_apply_eq hi] at h₃
    refine le_antisymm ?_ (hf' i)
    conv_rhs => rw [h₃]
    exact id_le_iterate_of_id_le hf n (f' i)
  funext i
  by_cases hi : g i = i
  · rw [hi, key hg hg' h hi]
  · have hi' : g' i ≠ i := fun h' ↦ hi (key hg' hg h.symm h')
    rcases h₂ i (g i) (g' i) ((forestPartition_le_iff hg).1 le_rfl i)
      (h ▸ (forestPartition_le_iff hg').1 le_rfl i) with h₁ | h₁ | h₁
    · exact absurd h₁.symm hi
    · exact absurd h₁.symm hi'
    · exact h₁

variable {V} [Finite ι] {d : ℕ}

/-- **Partitions into pairs.** Let `π` be a partition with `j` blocks which have at most two
elements. The cohomology of the space of `π` in the degree `(d - 1) (n - j)`, the top degree of this
product of spheres and points up to homotopy, has rank at most one. -/
theorem finrank_cohomology_blockConfiguration_le_one [Nontrivial R] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {π : Setoid ι}
    (h₂ : ∀ a b c, π a b → π a c → a = b ∨ a = c ∨ b = c) {j : ℕ}
    (hj : Nat.card (Quotient π) = j) :
    Module.finrank R (CohomologyGroup R (TopCat.of (blockConfiguration V π))
      ((d - 1) * (Nat.card ι - j))) ≤ 1 := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  let f := (Finite.equivFin ι).symm
  obtain ⟨b, -⟩ := exists_basis_blockConfiguration R φ f π ((e + 1) * (Nat.card ι - j))
  have hle : j ≤ Nat.card ι := hj ▸ Nat.card_le_card_of_surjective (Quotient.mk π)
    Quotient.mk_surjective
  have h₁ (g : DegreeForest f e π ((e + 1) * (Nat.card ι - j))) :
      forestPartition g.1.1 = π.comap f := by
    refine setoid_eq_of_le_of_card_eq ((forestPartition_le_iff g.1.2.1).2 g.1.2.2) ?_
    have h₁ := card_quotient_forestPartition_add_edgeCount g.1.2.1
    have h₂ := Nat.eq_of_mul_eq_mul_left e.succ_pos g.2
    rw [card_quotient_comap, hj]
    omega
  have : Subsingleton (DegreeForest f e π ((e + 1) * (Nat.card ι - j))) := by
    refine ⟨fun g g' ↦ Subtype.ext (Subtype.ext ?_)⟩
    refine eq_of_forestPartition_eq g.1.2.1 g'.1.2.1 ((h₁ g).trans (h₁ g').symm) ?_
    rw [h₁ g]
    intro a b c hab hac
    simpa only [f.injective.eq_iff] using h₂ (f a) (f b) (f c) hab hac
  exact (Module.finrank_eq_nat_card_basis b).trans_le (Finite.card_le_one_iff_subsingleton.2 this)

end Pairs

end ConfigurationCohomology

end TopComb
