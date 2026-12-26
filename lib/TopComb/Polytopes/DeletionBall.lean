module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Star
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Removing a vertex from a combinatorial sphere

* `TopComb.Polytopes.isCombinatorialBall_deletion`: **removing a vertex from a combinatorial
  `k`-sphere**, `k ≥ 1`, **leaves a combinatorial `k`-ball**. This is a special case of Newman's
  theorem, which is in PaperLib.
* `TopComb.Polytopes.contractibleSpace_orderComplex_ne`: if the order complex of a poset is a
  combinatorial sphere of dimension at least one, then the order complex of the poset without one
  element is contractible.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.Polytopes

/-- **Removing a vertex from a combinatorial `k`-sphere** leaves a combinatorial `k`-ball. -/
theorem isCombinatorialBall_deletion {ι : Type*} [DecidableEq ι] {S : PreAbstractSimplicialComplex ι}
    {k : ℕ} (hk : 1 ≤ k) (hS : IsCombinatorialSphere S k) {v : ι} (hv : ({v} : Finset ι) ∈ S) :
    IsCombinatorialBall (deletion S {v}) k := by
  have hball : IsCombinatorialBall (closedStar S {v}) k :=
    (isCombinatorialBall_map_iff (TauCeti.partitionEmbedding (· ∈ ({v} : Finset ι))).injective).1
      (hS.isCombinatorialManifold.isCombinatorialBall_map_closedStar hv)
  have hle : closedStar S {v} ≤ S := fun σ hσ => (mem_closedStar.1 hσ).1
  have h := hS.isCombinatorialBall_eraseFacets hk hball hle
  convert h using 1
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, PaperLib.PreAbstractSimplicialComplex.mem_sdiffFacets_iff,
    Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hσ, hvσ⟩
    refine ⟨(S.isRelLowerSet_faces hσ).1, ?_⟩
    obtain ⟨F, hF, hσF, hFc, hvF⟩ : ∃ F ∈ S, σ ⊆ F ∧ F.card = k + 1 ∧ v ∉ F := by
      obtain ⟨F, hF, hσF, hFc⟩ := hS.isPure.exists_coface hσ
      by_cases hvF : v ∈ F
      · obtain ⟨x, hx, hxF⟩ :=
          IsClosedWeakPseudomanifold.exists_other_facet hk hS.isClosedWeakPseudomanifold hF hFc hvF
        refine ⟨_, hxF, fun i hi => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hσF hi⟩), ?_, ?_⟩
        · rintro rfl
          exact hvσ hi
        · rw [Finset.card_insert_of_notMem fun h => hx (Finset.mem_of_mem_erase h),
            Finset.card_erase_of_mem hvF, hFc, Nat.add_sub_cancel]
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun h => hx (h ▸ hvF), Finset.notMem_erase v F⟩
      · exact ⟨F, hF, hσF, hFc, hvF⟩
    refine ⟨F, hF, hFc, fun h => ?_, hσF⟩
    have h1 := hS.isPure.card_le (mem_closedStar.1 h).2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hvF), hFc,
      Finset.card_singleton] at h1
    omega
  · rintro ⟨hne, F, hF, -, hFs, hσF⟩
    refine ⟨(S.isRelLowerSet_faces hF).2 hσF hne, fun hvσ => hFs (mem_closedStar.2 ⟨hF, ?_⟩)⟩
    rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 (hσF hvσ))]

/-- If the order complex of `X` is a combinatorial sphere of dimension at least one, then the order
complex of `X` without the element `T` is contractible. -/
theorem contractibleSpace_orderComplex_ne {X : Type*} [PartialOrder X] [DecidableEq X] {k : ℕ}
    (hk : 1 ≤ k) (hX : IsCombinatorialSphere (orderComplex X).toPreAbstractSimplicialComplex k)
    (T : X) : ContractibleSpace (orderComplex {x : X // x ≠ T}).Realization := by
  have h := isCombinatorialBall_deletion hk hX (v := T) ((orderComplex X).singleton_mem T)
  have hmap : (orderComplex {x : X // x ≠ T}).toPreAbstractSimplicialComplex.map Subtype.val =
      deletion (orderComplex X).toPreAbstractSimplicialComplex {T} := by
    refine SetLike.ext fun σ => ?_
    rw [mem_map_iff, mem_deletion, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have hτ' := mem_orderComplex_iff.1 hτ
      refine ⟨mem_orderComplex_iff.2 ⟨hτ'.1.image _, ?_⟩, fun hT => ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact hτ'.2 hx hy fun h => hxy (congrArg Subtype.val h)
      · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hT
        exact x.2 hx
    · rintro ⟨hσ, hT⟩
      have hσ' := mem_orderComplex_iff.1 hσ
      refine ⟨σ.subtype (· ≠ T), mem_orderComplex_iff.2 ⟨?_, fun x hx y hy hxy => ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hσ'.1
        exact ⟨⟨x, fun h => hT (h ▸ hx)⟩, Finset.mem_subtype.2 hx⟩
      · exact hσ'.2 (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy) fun h => hxy (Subtype.ext h)
      · ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact Finset.mem_subtype.1 hy
        · exact fun hx => ⟨⟨x, fun h => hT (h ▸ hx)⟩, Finset.mem_subtype.2 hx, rfl⟩
  rw [← hmap] at h
  have h' := (isCombinatorialBall_map_iff Subtype.val_injective).1 h
  have hc := h'.contractibleSpace le_rfl
  let e : {x : (orderComplex {x : X // x ≠ T}).Realization // x.1.support ∈
      (orderComplex {x : X // x ≠ T}).toPreAbstractSimplicialComplex} ≃ₜ
      (orderComplex {x : X // x ≠ T}).Realization :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, AbstractSimplicialComplex.support_mem _ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact e.symm.contractibleSpace

end TopComb.Polytopes
