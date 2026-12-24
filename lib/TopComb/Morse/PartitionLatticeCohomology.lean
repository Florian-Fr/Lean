module

public import TopComb.Morse.MatchingCohomology
public import TopComb.Morse.PartitionLattice
public import TopComb.Morse.RegularComplex
public import TopComb.Trisp.EulerCharacteristic
public import TopComb.Trisp.OfComplex

/-!
# A basis of the cohomology of the partition lattice

Let `V` be a set with `n = m + 3` points, and let `v ∈ V`. The nerve of the poset of the partitions
of `V` different from `⊥` and `⊤` has the simplices `flagSimplex w` of dimension `m = n - 3`, one
for each word `w` that contains every point once: the vertices of `flagSimplex w` are the partitions
with the blocks `{w₀, …, wⱼ}`, for `1 ≤ j ≤ n - 2`, and one-element blocks.

* `TopComb.isWedgeMatching_nerve`: an acyclic matching on the faces of the order complex of a poset,
  whose critical faces are a vertex and maximal faces, as a matching on the simplices of the nerve.
* `TopComb.partitionCohomologyBasis`: for every ring `R`, for instance `ℤ`, the classes of the
  elementary cochains `(flagSimplex w)*`, for the `(n - 1)!` words `w` that begin with `v`, are a
  basis of the reduced cohomology in degree `n - 3` with coefficients in `R`.
* `TopComb.partitionSingularCohomologyBasis`: for `n ≥ 4`, the corresponding basis of the singular
  cohomology of the realization of the order complex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: pp. 196–197.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex
open scoped Simplicial Nat

namespace TopComb

/-! ### Matchings on the faces of an order complex -/

section Nerve

variable {P : Type u} [PartialOrder P]

theorem nerveNEquivFace_le_iff {σ τ : (nerve P).N} :
    nerveNEquivFace P σ ≤ nerveNEquivFace P τ ↔ σ ≤ τ := by
  refine Iff.trans ?_ (AcyclicCat.nerveNOrderIsoChains P).le_iff_le
  change (nerveNEquivFace P σ).1 ⊆ (nerveNEquivFace P τ).1 ↔ _
  rw [← Finset.coe_subset, coe_nerveNEquivFace, coe_nerveNEquivFace]
  rfl

variable (P) in
/-- The poset of the nondegenerate simplices of the nerve of a poset is the poset of the faces of
the order complex. -/
def nerveNOrderIsoFace : (nerve P).N ≃o Face (orderComplex P).toPreAbstractSimplicialComplex :=
  { nerveNEquivFace P with map_rel_iff' := nerveNEquivFace_le_iff }

/-- An acyclic matching on the faces of the order complex of a poset, whose critical faces are a
vertex `v` and a set `T` of maximal faces, as a matching on the simplices of the nerve. -/
theorem isWedgeMatching_nerve
    {M : PosetMatching (Face (orderComplex P).toPreAbstractSimplicialComplex)} (hM : M.IsAcyclic)
    {v : Face (orderComplex P).toPreAbstractSimplicialComplex}
    {T : Set (Face (orderComplex P).toPreAbstractSimplicialComplex)}
    (hcrit : M.critical = insert v T) (hv : v.1.card = 1) (hvT : v ∉ T)
    (hmax : ∀ σ ∈ T, IsMax σ) :
    IsWedgeMatching (M.comap (nerveNOrderIsoFace P).toOrderEmbedding)
      ((nerveNOrderIsoFace P).symm v) (nerveNOrderIsoFace P ⁻¹' T) where
  isAcyclic := hM.comap _
  critical_eq := by
    ext σ
    rw [PosetMatching.mem_critical_comap_orderIso, hcrit, Set.mem_insert_iff, Set.mem_insert_iff,
      OrderIso.eq_symm_apply]
    rfl
  dim_eq_zero := by
    have h : ((nerveNOrderIsoFace P) ((nerveNOrderIsoFace P).symm v)).1.card = _ :=
      card_nerveNEquivFace _
    rw [OrderIso.apply_symm_apply, hv] at h
    omega
  notMem h := hvT (by simpa using h)
  isMax σ hσ := (nerveNOrderIsoFace P).isMax_apply.1 (hmax _ hσ)

end Nerve

/-! ### The simplices of the words -/

section Partition

variable {V : Type u} {m : ℕ}

/-- The simplex of dimension `m` of the nerve of the poset of the proper partitions of `V` that is
given by a word `w` with `m + 3` letters. Its vertices are the partitions with the blocks
`{w₀, …, wⱼ₊₁}`, for `0 ≤ j ≤ m`, and one-element blocks. -/
def flagSimplex (w : Fin (m + 3) ≃ V) : (nerve (ProperPartition V)) _⦋m⦌ :=
  (flagEmbedding w).monotone.functor

theorem flagSimplex_obj (w : Fin (m + 3) ≃ V) (j : Fin (m + 1)) :
    (flagSimplex w).obj j = flagPartition w j := rfl

theorem flagSimplex_mem_nonDegenerate (w : Fin (m + 3) ≃ V) :
    flagSimplex w ∈ (nerve (ProperPartition V)).nonDegenerate m :=
  (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 (flagEmbedding w).strictMono

theorem coe_nerveNOrderIsoFace_flagSimplex (w : Fin (m + 3) ≃ V) :
    (nerveNOrderIsoFace (ProperPartition V)
      (N.mk (flagSimplex w) (flagSimplex_mem_nonDegenerate w))).1 = flagChain w := by
  refine Finset.coe_injective ((coe_nerveNEquivFace _).trans ?_)
  ext r
  rw [Finset.mem_coe, mem_flagChain]
  rfl

/-- The chain `flagChain w`, as a face of the order complex. -/
def flagFace (w : Fin (m + 3) ≃ V) :
    Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex :=
  ⟨flagChain w, flagChain_mem_orderComplex w⟩

variable [Finite V]

theorem isMax_flagFace (w : Fin (m + 3) ≃ V) : IsMax (flagFace w) := fun τ hτ => by
  have hV : Nat.card V = m + 3 := by rw [← Nat.card_congr w, Nat.card_fin]
  refine (Finset.eq_of_subset_of_card_le hτ ?_).ge
  exact (card_le_of_isChain_properPartition hV (mem_orderComplex_iff.1 τ.2).2).trans
    (card_flagChain w).ge

open Classical in
/-- The matching on the chains of the partition lattice, as a matching on the simplices of the
nerve: its critical simplices are a vertex and the simplices `flagSimplex w`, for the words `w` that
begin with `v`. -/
theorem exists_isWedgeMatching_properPartition (hV : Nat.card V = m + 3) (v : V) :
    ∃ (A : PosetMatching (nerve (ProperPartition V)).N) (c : (nerve (ProperPartition V)).N),
      IsWedgeMatching A c (Set.range fun w : PointedWord V m v =>
        N.mk (flagSimplex w.1) (flagSimplex_mem_nonDegenerate w.1)) := by
  let v₀ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex :=
    ⟨{splitVertex hV v}, mem_orderComplex_iff.2 ⟨Finset.singleton_nonempty _, by
      rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.isChain⟩⟩
  have h := isWedgeMatching_nerve (isAcyclic_partitionChainMatching v) (v := v₀)
    (T := Set.range fun w : PointedWord V m v => flagFace w.1) (by
      ext σ
      rw [mem_critical_partitionChainMatching hV, Set.mem_insert_iff, Set.mem_range]
      refine or_congr (Subtype.ext_iff (a1 := σ) (a2 := v₀)).symm ⟨?_, ?_⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨⟨w, hw⟩, Subtype.ext h⟩
      · rintro ⟨w, h⟩
        exact ⟨w.1, w.2, congrArg Subtype.val h⟩) (Finset.card_singleton _) (by
      rintro ⟨w, h⟩
      refine flagChain_ne_splitVertex hV w.1 ((congrArg Subtype.val h).trans ?_)
      rw [w.2]) (by
      rintro _ ⟨w, rfl⟩
      exact isMax_flagFace w.1)
  refine ⟨_, _, Eq.subst (motive := IsWedgeMatching _ _) (Set.ext fun σ => ?_) h⟩
  refine exists_congr fun w => ?_
  rw [← (nerveNOrderIsoFace (ProperPartition V)).injective.eq_iff]
  exact (Eq.congr_left (Subtype.ext (coe_nerveNOrderIsoFace_flagSimplex w.1))).symm

/-- The simplices of the words that begin with `v`. -/
def pointedWordEquiv (v : V) : PointedWord V m v ≃
    CriticalSimplex (Set.range fun w : PointedWord V m v =>
      N.mk (flagSimplex w.1) (flagSimplex_mem_nonDegenerate w.1)) m :=
  Equiv.ofBijective (fun w => ⟨⟨flagSimplex w.1, flagSimplex_mem_nonDegenerate w.1⟩, ⟨w, rfl⟩⟩)
    ⟨fun w w' h => Subtype.ext (flagChain_injective (w.2.trans w'.2.symm) (by
        have h : flagSimplex w.1 = flagSimplex w'.1 := congrArg (fun σ => σ.1.1) h
        rw [← coe_nerveNOrderIsoFace_flagSimplex, ← coe_nerveNOrderIsoFace_flagSimplex]
        exact congrArg (fun σ => (nerveNOrderIsoFace (ProperPartition V) σ).1)
          (nMk_eq_nMk_iff.2 h))),
      fun ⟨⟨σ, hσ⟩, ⟨w, hw⟩⟩ => ⟨w, Subtype.ext (Subtype.ext (nMk_eq_nMk_iff.1 hw))⟩⟩

section Basis

variable (R : Type u) [Ring R]

/-- The elementary cochain of a simplex `flagSimplex w` is a cocycle. -/
theorem elementaryCochain_flagSimplex_mem (w : Fin (m + 3) ≃ V) :
    elementaryCochain R (flagSimplex w) ∈ cellCocycles R R (nerve (ProperPartition V)) m := by
  have hV : Nat.card V = m + 3 := by rw [← Nat.card_congr w, Nat.card_fin]
  obtain ⟨A, c, h⟩ := exists_isWedgeMatching_properPartition hV (w 0)
  exact h.elementaryCochain_mem R (pointedWordEquiv (w 0) ⟨w, rfl⟩)

theorem finite_nerve_properPartition : Finite (nerve (ProperPartition V)).N :=
  .of_equiv _ (nerveNEquivFace _).symm

/-- **A basis of the cohomology of the partition lattice.** Let `V` have `n = m + 3` points, and let
`v ∈ V`. The classes of the elementary cochains of the simplices `flagSimplex w`, for the `(n - 1)!`
words `w` that begin with `v`, are a basis of the reduced cohomology in degree `n - 3 = m` of the
poset of the partitions different from `⊥` and `⊤`, with coefficients in any ring. -/
def partitionCohomologyBasis (hV : Nat.card V = m + 3) (v : V) :
    Module.Basis (PointedWord V m v) R (reducedCellCohomology R R (nerve (ProperPartition V)) m) :=
  have := finite_nerve_properPartition (V := V)
  ((exists_isWedgeMatching_properPartition hV v).choose_spec.choose_spec.criticalCohomologyBasis R
    m).reindex (pointedWordEquiv v).symm

theorem partitionCohomologyBasis_apply (hV : Nat.card V = m + 3) (v : V) (w : PointedWord V m v) :
    partitionCohomologyBasis R hV v w = (pointClasses R R (nerve (ProperPartition V)) m).mkQ
      (cellClass R R (nerve (ProperPartition V)) m
        ⟨elementaryCochain R (flagSimplex w.1), elementaryCochain_flagSimplex_mem R w.1⟩) := by
  have := finite_nerve_properPartition (V := V)
  rw [partitionCohomologyBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    IsWedgeMatching.criticalCohomologyBasis_apply]
  rfl

/-- The rank of the reduced cohomology of the partition lattice in degree `n - 3` is `(n - 1)!`. -/
theorem finrank_reducedCellCohomology_properPartition [StrongRankCondition R]
    (hV : Nat.card V = m + 3) :
    Module.finrank R (reducedCellCohomology R R (nerve (ProperPartition V)) m) = (m + 2)! := by
  obtain ⟨v⟩ : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  rw [Module.finrank_eq_nat_card_basis (partitionCohomologyBasis R hV v), natCard_pointedWords hV]

/-- The reduced cohomology of the partition lattice is zero in the degrees different from
`n - 3`. -/
theorem subsingleton_reducedCellCohomology_properPartition (M : Type u) [AddCommGroup M]
    [Module R M] (hV : Nat.card V = m + 3) {d : ℕ} (hd : d ≠ m) :
    Subsingleton (reducedCellCohomology R M (nerve (ProperPartition V)) d) := by
  have := finite_nerve_properPartition (V := V)
  obtain ⟨v⟩ : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨A, c, h⟩ := exists_isWedgeMatching_properPartition hV v
  have : IsEmpty (CriticalSimplex (Set.range fun w : PointedWord V m v =>
      N.mk (flagSimplex w.1) (flagSimplex_mem_nonDegenerate w.1)) d) :=
    ⟨fun ⟨_, w, hw⟩ => hd (congrArg (fun σ : (nerve (ProperPartition V)).N => σ.dim) hw).symm⟩
  exact (h.criticalCohomologyEquiv (R := R) (M := M) d).symm.toEquiv.subsingleton

end Basis

section Singular

variable (R : Type u) [CommRing R]

/-- For a poset `P`, the cohomology of the cellular cochains of the nerve is the singular cohomology
of the realization of the order complex. -/
def nerveCohomologyOrderComplexEquiv (P : Type u) [PartialOrder P] (n : ℕ) :
    (cellCochains R R (nerve P) ⊥).homology n ≃ₗ[R]
      (TopCat.of (orderComplex P).Realization).singularCohomology (ModuleCat.of R R) R
        (ModuleCat.of R R) n :=
  cellCochainsHomologySingularEquiv R R (nerve P) n ≪≫ₗ
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) n).mapIso
      (TopCat.isoOfHomeo (posetNerveRealizationHomeomorph P).symm).op).toLinearEquiv

/-- **A basis of the singular cohomology of the partition lattice.** For a set `V` with
`n = m + 4` points and `v ∈ V`, the basis `partitionCohomologyBasis` gives a basis of the singular
cohomology in degree `n - 3 = m + 1` of the realization of the order complex of the partitions
different from `⊥` and `⊤`. -/
def partitionSingularCohomologyBasis (hV : Nat.card V = m + 4) (v : V) :
    Module.Basis (PointedWord V (m + 1) v) R
      ((TopCat.of (orderComplex (ProperPartition V)).Realization).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1)) :=
  (partitionCohomologyBasis R hV v).map
    ((Submodule.quotEquivOfEqBot _ (pointClasses_succ R R _ m)).trans
      (nerveCohomologyOrderComplexEquiv R _ (m + 1)))

theorem partitionSingularCohomologyBasis_apply (hV : Nat.card V = m + 4) (v : V)
    (w : PointedWord V (m + 1) v) :
    partitionSingularCohomologyBasis R hV v w = nerveCohomologyOrderComplexEquiv R _ (m + 1)
      (cellClass R R (nerve (ProperPartition V)) (m + 1)
        ⟨elementaryCochain R (flagSimplex w.1), elementaryCochain_flagSimplex_mem R w.1⟩) := by
  rw [partitionSingularCohomologyBasis, Module.Basis.map_apply, partitionCohomologyBasis_apply]
  rfl

end Singular

end Partition

end TopComb
