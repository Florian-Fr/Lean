module

public import TopComb.CompactClassifyingFiltration.FreeStages
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
public import TopComb.EquivariantHomotopy.LocalizationFamilies.NumerableComplexes
public import TopComb.FiniteSkeletonModels.SequentialUnion

/-!
# Contractible free complexes with finite skeleta for compact Lie groups

Let `G` be a compact Lie group.

* `exists_contractible_free_complex_lie`: there is a contractible free `G`-complex `E` with finitely
  many cells in each dimension. Its skeleta are compact, and all maps `S^{k-1} → E_n`, `k ≤ n`, are
  null-homotopic. This is III.(1.19), Exercise 2 of T. tom Dieck, *Transformation Groups*, p. 182.
* `GCWComplex.isFamilyClassifying_of_free`: for every topological group `G`, a contractible free
  `G`-complex is a classifying space for the family of the trivial subgroup, that is, a universal
  numerable free `G`-space.
* `SequentialUnion.continuousSMul_of_locallyCompact`: the action of a locally compact group on the
  union of a sequence of closed embeddings is continuous.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

universe u

/-- Compatible continuous actions of a locally compact group on the spaces of a sequence give a
continuous action on the union. -/
theorem SequentialUnion.continuousSMul_of_locallyCompact {X : ℕ → Type*}
    (i : ∀ n, X n → X (n + 1)) {G : Type*} [Group G] [∀ n, MulAction G (X n)]
    [∀ n, TopologicalSpace (X n)] [TopologicalSpace G] [LocallyCompactSpace G]
    [∀ n, ContinuousSMul G (X n)] (hG : ∀ n (g : G) (x : X n), i n (g • x) = g • i n x) :
    letI := SequentialUnion.mulAction i hG
    ContinuousSMul G (SequentialUnion i) := by
  let _ := SequentialUnion.mulAction i hG
  refine ⟨?_⟩
  have hq : IsQuotientMap (fun a : Σ n, X n ↦ SequentialUnion.of i a.1 a.2) :=
    isQuotientMap_quotient_mk'
  refine hq.continuous_lift_prod_right (g := fun p : G × SequentialUnion i ↦ p.1 • p.2)
    (continuous_prod_sigma_iff.2 fun n ↦ ?_)
  exact (SequentialUnion.continuous_of i n).comp continuous_smul

/-- **A contractible free `G`-complex with finite skeleta.** For every compact Lie group `G` there
is a contractible `G`-complex `E` on which `G` acts freely, with finitely many cells in every
dimension and compact skeleta. The maps of the boundaries of the cubes of dimension at most `n` to
the skeleton `E_n` are null-homotopic in `E_n`. -/
theorem exists_contractible_free_complex_lie (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (univ : Set E)), ContractibleSpace E ∧
        (∀ (g : G) (x : E), g • x = x → g = 1) ∧ (∀ n j, K.isotropy n j = ⊥) ∧
          (∀ n, Finite (K.cell n) ∧ IsCompact (K.skeleton n)) ∧
            ∀ n, ∀ k ≤ n, SpheresNull (K.skeleton n) k := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  choose next step using fun n (X : FreeStage G n) ↦ X.exists_next hG
  let X : ∀ n, FreeStage G n := fun n ↦
    Nat.rec (motive := FreeStage G) (FreeStage.nonempty_zero (G := G)).some (fun n Y ↦ next n Y) n
  let s : ∀ n, (X n).Step (X (n + 1)) := fun n ↦ (step n (X n)).some
  let i : ∀ n, (X n).carrier → (X (n + 1)).carrier := fun n ↦ (s n).incl
  have hi : ∀ n, IsClosedEmbedding (i n) := fun n ↦ (s n).isClosedEmbedding_incl
  have hiG : ∀ n (g : G) x, i n (g • x) = g • i n x := fun n ↦ (s n).incl_smul
  let _ : MulAction G (SequentialUnion i) := SequentialUnion.mulAction i hiG
  have hcts : ContinuousSMul G (SequentialUnion i) :=
    SequentialUnion.continuousSMul_of_locallyCompact i hiG
  have hof := SequentialUnion.isClosedEmbedding_of hi
  have hrange : ∀ n, SequentialUnion.of i (n + 1) '' range (i n) = range (SequentialUnion.of i n) :=
    fun n ↦ by
      rw [← range_comp]
      exact congrArg range (funext (SequentialUnion.of_succ i n))
  have hempty : IsEmpty (X 0).carrier := by
    have h := (X 0).skeletonLT_eq
    rw [(X 0).complex.skeletonLT_zero] at h
    exact univ_eq_empty_iff.1 h.symm
  let K : GCWComplex G (univ : Set (SequentialUnion i)) :=
    { skeletonLT := fun n ↦ range (SequentialUnion.of i n)
      skeletonLT_zero := range_eq_empty_iff.2 hempty
      isGCellAttachment := fun n ↦ by
        have c := (s n).cells.mapEmbedding (hof (n + 1)) fun g x ↦ rfl
        have key : ∀ {A B : Set (SequentialUnion i)}, A = range (SequentialUnion.of i n) →
            B = range (SequentialUnion.of i (n + 1)) → GCellAttachment G A B n →
              IsGCellAttachment G (range (SequentialUnion.of i n))
                (range (SequentialUnion.of i (n + 1))) n := by
          rintro _ _ rfl rfl c
          exact ⟨c⟩
        exact key (hrange n) image_univ c
      isClosed_base := isClosed_empty
      iUnion_skeletonLT := eq_univ_of_forall fun z ↦ by
        obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
        exact mem_iUnion.2 ⟨n, x, rfl⟩
      isClosed_of_inter := fun S _ hS ↦ (SequentialUnion.isClosed_iff i).2 fun n ↦ by
        convert (hS n).preimage (SequentialUnion.continuous_of i n) using 1
        ext x
        exact ⟨fun h ↦ ⟨h, x, rfl⟩, fun h ↦ h.1⟩ }
  have hfree : ∀ (g : G) (z : SequentialUnion i), g • z = z → g = 1 := fun g z h ↦ by
    obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
    exact (X n).free g x (SequentialUnion.of_injective hi n h)
  have hnull : ∀ n, ∀ k < n, SpheresNull (range (SequentialUnion.of i n)) k := fun n k hk a ↦ by
    let r : (X n).carrier ≃ₜ range (SequentialUnion.of i n) := (hof n).isEmbedding.toHomeomorph
    have h := ((X n).spheresNull k hk ((r.symm : C(range (SequentialUnion.of i n),
      (X n).carrier)).comp a)).comp_right (r : C((X n).carrier, range (SequentialUnion.of i n)))
    convert h using 1
    ext y
    exact congrArg Subtype.val (r.apply_symm_apply (a y)).symm
  refine ⟨SequentialUnion i, inferInstance, inferInstance, hcts, K, ?_, hfree, fun n j ↦ ?_,
    fun n ↦ ?_, fun n k hk ↦ hnull (n + 1) k (Nat.lt_succ_iff.2 hk)⟩
  · refine K.contractibleSpace_of_free hG hfree fun k a ↦ ?_
    obtain ⟨M, hM⟩ := K.exists_subset_skeletonLT_of_isCompact (isCompact_range a.continuous)
      (subset_univ _)
    have hM' : ∀ y, a y ∈ K.skeletonLT (max M (k + 1)) := fun y ↦
      K.skeletonLT_mono (le_max_left _ _) (hM (mem_range_self y))
    exact (hnull (max M (k + 1)) k (lt_of_lt_of_le k.lt_succ_self (le_max_right _ _))
      ⟨fun y ↦ ⟨a y, hM' y⟩, by fun_prop⟩).comp_right (ContinuousMap.subtypeVal _)
  · refine (Subgroup.eq_bot_iff_forall _).2 fun h hh ↦ ?_
    exact hfree h _ ((K.cells n).smul_charMap j h hh (CubeDisk.center n))
  · have hcpt : IsCompact (K.skeleton n) :=
      isCompact_range (SequentialUnion.continuous_of i (n + 1))
    exact ⟨(K.cells n).finite_index_of_isCompact hcpt, hcpt⟩

/-- **Contractible free complexes are classifying spaces.** For a topological group `G`, a
contractible free `G`-complex is a classifying space for the family of the trivial subgroup. -/
theorem GCWComplex.isFamilyClassifying_of_free {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    [ContractibleSpace E] (K : GCWComplex G (univ : Set E))
    (hfree : ∀ (g : G) (x : E), g • x = x → g = 1) :
    IsFamilyClassifying ({⊥} : Set (Subgroup G)) E := by
  have hK : ∀ n j, K.isotropy n j = ⊥ := K.isotropy_eq_bot_of_free fun x _ _ ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hfree g x hg
  let U : SubMulAction G E := ⊤
  have hU : IsFamilyNumerable ({⊥} : Set (Subgroup G)) U :=
    K.isFamilyNumerable_compl (fun n j ↦ ⟨⊥, rfl, (hK n j).le⟩) U fun x ↦
      iff_of_true trivial (notMem_empty x)
  have hE : IsFamilyNumerable ({⊥} : Set (Subgroup G)) E :=
    hU.comap ⟨⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩, fun _ _ ↦ rfl⟩
  refine (isFamilyClassifying_iff_contractible hE).2 fun H hH ↦ ?_
  obtain rfl : H = ⊥ := hH
  obtain ⟨x₀, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic E).1 inferInstance
  refine ⟨x₀, F.toContinuousMap, fun t a ha y ↦ ?_, F.apply_zero, F.apply_one⟩
  rw [Subgroup.mem_bot.1 ha, one_smul, one_smul]

end TopComb
