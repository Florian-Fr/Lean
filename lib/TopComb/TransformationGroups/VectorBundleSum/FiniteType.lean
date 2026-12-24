module

public import TopComb.TransformationGroups.VectorBundle.LocalObject
public import TopComb.TransformationGroups.InvariantPartitions

/-!
# Equivariant vector bundles which are numerable of finite type

A `G`-vector bundle over `X` is numerable of finite type if it is trivial over the sets of a finite
open covering of `X` by `G`-sets which has a partition of unity by invariant functions
(`EquivariantVectorBundle.IsNumerableFiniteType`; T. tom Dieck, *Transformation Groups*, Definition
I.(9.1) and Proposition I.(9.7)).

* This property implies that the bundle is numerable and of finite type. Conversely, for a compact
  group `G` and a paracompact Hausdorff space `X`, every bundle of finite type has this property
  (`isNumerableFiniteType_iff_isFiniteType`).
* It is invariant under isomorphisms, and it passes to induced bundles
  (`IsNumerableFiniteType.induced`).
* For a compact group `G`, a locally trivial `G`-vector bundle over a paracompact Hausdorff space is
  numerable, and over a compact Hausdorff space it is numerable of finite type.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Function

namespace TopComb

universe u u' v w t

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G]

section Induced

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {Y : Type u'}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The preimage of a `G`-subset under a `G`-map. -/
def preimageSubset (f : EquivariantMap G Y X) (U : SubMulAction G X) : SubMulAction G Y where
  carrier := f ⁻¹' U
  smul_mem' g y hy := by
    change f (g • y) ∈ U
    rw [f.map_smul]
    exact U.smul_mem g hy

/-- If `E` is trivial over `U`, then the bundle induced along `f` is trivial over `f⁻¹ U`. -/
theorem IsTrivialOver.induced {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    {U : SubMulAction G X} (hE : E.IsTrivialOver U) (f : EquivariantMap G Y X) :
    (E.induced f).IsTrivialOver (preimageSubset f U) := by
  obtain ⟨H, hH, hc, E₀, h, ⟨i⟩⟩ := hE
  let f' : EquivariantMap G (preimageSubset f U) U :=
    ⟨⟨fun y => ⟨f y, y.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun g y => Subtype.ext (f.map_smul g y)⟩
  let k : EquivariantMap G (preimageSubset f U) X := f.comp (subspaceInclusion _)
  exact ⟨H, hH, hc, E₀, h.comp f',
    ⟨inducedInduced f (subspaceInclusion _) k (fun _ => rfl) E ≪≫
      (inducedInduced (subspaceInclusion U) f' k (fun _ => rfl) E).symm ≪≫ inducedIso f' i ≪≫
        inducedInduced h f' _ (fun _ => rfl) E₀⟩⟩

end Induced

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Numerable of finite type**: the `G`-vector bundle `E` over `X` is trivial over the sets of a
finite `G`-numerable covering of `X`, that is of a finite open covering `(U_j)` by `G`-subsets with
a partition of unity `(t_j)` by `G`-invariant functions such that `t_j⁻¹ ]0, 1] ⊆ U_j` (tom Dieck,
*Transformation Groups*, Definition I.(9.1) and Proposition I.(9.7)). -/
def IsNumerableFiniteType (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) : Prop :=
  ∃ (n : ℕ) (U : Fin n → SubMulAction G X) (s : PartitionOfUnity (Fin n) X),
    (∀ j, IsOpen (U j : Set X)) ∧ (∀ j, support (s j) ⊆ U j) ∧
      (∀ j (g : G) (x : X), s j (g • x) = s j x) ∧ ∀ j, E.IsTrivialOver (U j)

variable {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}

/-- A bundle which is numerable of finite type is numerable. -/
theorem IsNumerableFiniteType.isNumerable (h : E.IsNumerableFiniteType) : E.IsNumerable := by
  obtain ⟨n, U, s, hU, hs, hinv, ht⟩ := h
  have hsum : ∀ x, ∑ᶠ j : ULift.{u} (Fin n), s j.down x = 1 := fun x =>
    (finsum_comp_equiv (f := fun j => s j x) Equiv.ulift).trans (s.sum_eq_one (mem_univ x))
  exact ⟨ULift.{u} (Fin n), fun j => U j.down,
    { toFun := fun j => s j.down
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun j x => s.nonneg j.down x
      sum_eq_one' := fun x _ => hsum x
      sum_le_one' := fun x => (hsum x).le },
    fun j => hU j.down, fun j => hs j.down, fun j => hinv j.down, fun j => ht j.down⟩

/-- A bundle which is numerable of finite type is of finite type. -/
theorem IsNumerableFiniteType.isFiniteType (h : E.IsNumerableFiniteType) : E.IsFiniteType := by
  obtain ⟨n, U, s, hU, hs, -, ht⟩ := h
  refine ⟨n, U, hU, eq_univ_of_forall fun x => ?_, ht⟩
  obtain ⟨j, hj⟩ := s.exists_pos (mem_univ x)
  exact mem_iUnion.2 ⟨j, hs j hj.ne'⟩

theorem IsNumerableFiniteType.of_iso {E' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (i : E ≅ E')
    (h : E.IsNumerableFiniteType) : E'.IsNumerableFiniteType := by
  obtain ⟨n, U, s, hU, hs, hinv, ht⟩ := h
  exact ⟨n, U, s, hU, hs, hinv, fun j => (ht j).of_iso i⟩

/-- Bundles induced from a bundle which is numerable of finite type are numerable of finite
type. -/
theorem IsNumerableFiniteType.induced {Y : Type u'} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (h : E.IsNumerableFiniteType) (f : EquivariantMap G Y X) :
    (E.induced f).IsNumerableFiniteType := by
  obtain ⟨n, U, s, hU, hs, hinv, ht⟩ := h
  have hsum : ∀ y, ∑ᶠ j, s j (f y) = 1 := fun y => s.sum_eq_one (mem_univ (f y))
  refine ⟨n, fun j => preimageSubset f (U j),
    { toFun := fun j => (s j).comp f.toContinuousMap
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun j y => s.nonneg j (f y)
      sum_eq_one' := fun y _ => hsum y
      sum_le_one' := fun y => (hsum y).le },
    fun j => (hU j).preimage f.continuous, fun j y hy => hs j hy, fun j g y => ?_,
    fun j => (ht j).induced f⟩
  change s j (f (g • y)) = s j (f y)
  rw [f.map_smul, hinv]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X]

/-- For a compact group `G` and a paracompact Hausdorff space `X`, bundles of finite type are
numerable of finite type. -/
theorem IsFiniteType.isNumerableFiniteType [ParacompactSpace X] (h : E.IsFiniteType) :
    E.IsNumerableFiniteType := by
  obtain ⟨n, U, hU, hcov, ht⟩ := h
  obtain ⟨s, hs, hinv⟩ := exists_invariant_partitionOfUnity_isSubordinate (G := G)
    (fun j => (U j : Set X)) hU (fun j g x hx => (U j).smul_mem g hx) hcov
  exact ⟨n, U, s, hU, fun j => (subset_tsupport _).trans (hs j), hinv, ht⟩

/-- For a compact group `G` and a paracompact Hausdorff space `X`, a `G`-vector bundle over `X` is
numerable of finite type if and only if it is of finite type. -/
theorem isNumerableFiniteType_iff_isFiniteType [ParacompactSpace X] :
    E.IsNumerableFiniteType ↔ E.IsFiniteType :=
  ⟨fun h => h.isFiniteType, fun h => h.isNumerableFiniteType⟩

omit [T2Space X] [IsTopologicalGroup G] [CompactSpace G] in
/-- A locally trivial bundle is trivial over open neighbourhoods. -/
theorem IsLocallyTrivial.exists_isOpen (h : E.IsLocallyTrivial) (x : X) :
    ∃ U : SubMulAction G X, IsOpen (U : Set X) ∧ x ∈ U ∧ E.IsTrivialOver U := by
  obtain ⟨U, hU, ht⟩ := h x
  let V : SubMulAction G X :=
    { carrier := interior (U : Set X)
      smul_mem' := fun g y hy => by
        have h1 : (fun y => g⁻¹ • y) ⁻¹' interior (U : Set X) ⊆ interior (U : Set X) := by
          refine interior_maximal (fun z hz => ?_)
            (isOpen_interior.preimage (continuous_const_smul g⁻¹))
          have h2 := U.smul_mem g (interior_subset hz)
          rwa [smul_inv_smul] at h2
        exact h1 (by rwa [mem_preimage, inv_smul_smul]) }
  have hVU : V ≤ U := fun _ hy => interior_subset hy
  exact ⟨V, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, ht.mono hVU⟩

/-- For a compact group `G`, a locally trivial `G`-vector bundle over a paracompact Hausdorff space
is numerable. -/
theorem IsLocallyTrivial.isNumerable [ParacompactSpace X] (h : E.IsLocallyTrivial) :
    E.IsNumerable := by
  choose U hU hx ht using h.exists_isOpen
  obtain ⟨s, hs, hinv⟩ := exists_invariant_partitionOfUnity_isSubordinate (G := G)
    (fun x => (U x : Set X)) hU (fun x g y hy => (U x).smul_mem g hy)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hx x⟩)
  exact ⟨X, U, s, hU, fun j => (subset_tsupport _).trans (hs j), hinv, ht⟩

/-- For a compact group `G`, a locally trivial `G`-vector bundle over a compact Hausdorff space is
numerable of finite type. -/
theorem IsLocallyTrivial.isNumerableFiniteType [CompactSpace X] (h : E.IsLocallyTrivial) :
    E.IsNumerableFiniteType := by
  choose U hU hx ht using h.exists_isOpen
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X)) hU
    fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  refine IsFiniteType.isNumerableFiniteType ⟨F.card, fun j => U (F.equivFin.symm j),
    fun j => hU _, eq_univ_of_forall fun x => ?_, fun j => ht _⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF (mem_univ x))
  exact mem_iUnion.2 ⟨F.equivFin ⟨y, hy⟩, by
    beta_reduce
    rwa [Equiv.symm_apply_apply]⟩

end EquivariantVectorBundle

end TopComb
