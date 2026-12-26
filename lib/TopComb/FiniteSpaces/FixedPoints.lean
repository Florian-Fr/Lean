module

public import TopComb.FiniteSpaces.StrongTypes
public import TopComb.Smith.GComplex

/-!
# Fixed points of automorphisms of contractible finite spaces

* `TopComb.FiniteSpaces.exists_forall_orderIso_apply_eq` and
  `TopComb.FiniteSpaces.exists_forall_homeomorph_apply_eq`: **Stong's fixed point theorem.** A
  contractible finite `T₀` space has a point that is fixed by all its homeomorphisms.
* `TopComb.FiniteSpaces.exists_invariant_face_of_isStronglyCollapsible`: a group that acts on a
  finite strongly collapsible complex by simplicial maps leaves a face invariant. No condition on
  the group is needed; compare `TopComb.exists_invariant_mem_of_collapsible` for collapsible
  complexes, where the group is an extension of a cyclic group by a `p`-group.
* `TopComb.FiniteSpaces.univ_mem_of_isStronglyCollapsible`: **a strongly collapsible complex with a
  group action that is transitive on the vertices is a simplex.**

The proof of Stong's theorem removes an orbit of beat points from the space. The elements of an
orbit are pairwise incomparable, so they can be removed one after the other.

## References

* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954,
  Section 6.
* R. E. Stong, *Group actions on finite spaces*, Discrete Math. 49 (1984), 95–100.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Smith TopComb.Nerve

namespace TopComb.FiniteSpaces

section Stong

variable {X : Type*} [PartialOrder X] {S : Set X}

/-- An automorphism of a finite poset does not move a point to a comparable point. -/
theorem orderIso_apply_eq_of_le [Finite X] (f : X ≃o X) {x : X} (h : f x ≤ x) : f x = x := by
  by_contra hne
  have hlt : Iic (f x) ⊂ Iic x := Iic_ssubset_Iic.2 (lt_of_le_of_ne h hne)
  have hcard : (Iic (f x)).ncard = (Iic x).ncard := by
    rw [← f.image_Iic, ncard_image_of_injective _ f.injective]
  exact (ncard_lt_ncard hlt (toFinite _)).ne hcard

/-- Pairwise incomparable down beat points can be removed one after the other. -/
theorem strongCollapsesTo_diff_of_isDownBeatPoint {A : Set X} (hA : A.Finite)
    (hbeat : ∀ x ∈ A, IsDownBeatPoint S x) (hanti : ∀ x ∈ A, ∀ y ∈ A, ¬ x < y) :
    StrongCollapsesTo S (S \ A) := by
  induction A, hA using Set.Finite.induction_on with
  | empty => simpa using StrongCollapsesTo.refl S
  | @insert a A haA _ ih =>
    refine (ih (fun x hx => hbeat x (Or.inr hx)) fun x hx y hy =>
      hanti x (Or.inr hx) y (Or.inr hy)).trans ?_
    have hbeat' : IsBeatPoint (S \ A) a := by
      obtain ⟨haS, b, ⟨hbS, hba⟩, hb⟩ := hbeat a (Or.inl rfl)
      exact Or.inl ⟨⟨haS, haA⟩, b,
        ⟨⟨hbS, fun h => hanti b (Or.inr h) a (Or.inl rfl) hba⟩, hba⟩,
        fun y hy => hb ⟨hy.1.1, hy.2⟩⟩
    rw [insert_eq, union_comm, ← Set.sdiff_sdiff]
    exact .single hbeat'

/-- An automorphism that preserves `S` preserves the down beat points of `S`. -/
theorem IsDownBeatPoint.map_orderIso {x : X} (h : IsDownBeatPoint S x) (f : X ≃o X)
    (hf : f '' S = S) : IsDownBeatPoint S (f x) := by
  rw [← hf]
  exact (isDownBeatPoint_image f.toOrderEmbedding).2 h

/-- An invariant dismantlable set with a down beat point contains a smaller one. -/
theorem exists_ssubset_isDismantlable [Finite X] (hS : IsDismantlable S)
    (hinv : ∀ f : X ≃o X, f '' S = S) {x : X} (hx : IsDownBeatPoint S x) :
    ∃ T ⊂ S, IsDismantlable T ∧ ∀ f : X ≃o X, f '' T = T := by
  let O : Set X := range fun f : X ≃o X => f x
  have hO : ∀ y ∈ O, IsDownBeatPoint S y := by
    rintro _ ⟨f, rfl⟩
    exact hx.map_orderIso f (hinv f)
  have hanti : ∀ y ∈ O, ∀ z ∈ O, ¬ y < z := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ h
    refine h.ne ?_
    have := orderIso_apply_eq_of_le (g.symm.trans f) (x := g x) (by simpa using h.le)
    simpa using this
  have hOinv : ∀ f : X ≃o X, f '' O = O := fun f => by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g.trans f, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g.trans f.symm, rfl⟩, by simp⟩
  have hcoll := strongCollapsesTo_diff_of_isDownBeatPoint (toFinite O) hO hanti
  refine ⟨S \ O, ⟨sdiff_subset, fun h => (h hx.1).2 ⟨OrderIso.refl X, rfl⟩⟩,
    (hcoll.isDismantlable_iff (toFinite S)).1 hS, fun f => ?_⟩
  rw [image_sdiff f.injective, hinv, hOinv]

/-- **Stong's fixed point theorem** for subsets that are invariant under all automorphisms. -/
theorem exists_mem_forall_orderIso_apply_eq [Finite X] (hS : IsDismantlable S)
    (hinv : ∀ f : X ≃o X, f '' S = S) : ∃ x ∈ S, ∀ f : X ≃o X, f x = x := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨x, hx⟩ := hS
    rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨_, ⟨y, hy, -⟩, -⟩
    · exact ⟨x, rfl, fun f => by simpa using hinv f⟩
    have hS : IsDismantlable S := ⟨x, hx⟩
    obtain ⟨T, hT, hTd, hTinv⟩ : ∃ T ⊂ S, IsDismantlable T ∧ ∀ f : X ≃o X, f '' T = T := by
      rcases hy with hy | hy
      · exact exists_ssubset_isDismantlable hS hinv hy
      · obtain ⟨T, hT, hTd, hTinv⟩ := exists_ssubset_isDismantlable (X := Xᵒᵈ)
          (S := OrderDual.ofDual ⁻¹' S) (isDismantlable_orderDual_iff.2 hS) (fun f => hinv f.dual)
          (x := OrderDual.toDual y) hy
        exact ⟨OrderDual.toDual ⁻¹' T, hT, isDismantlable_orderDual_iff.1 hTd,
          fun f => hTinv f.dual⟩
    obtain ⟨z, hz, h⟩ := ih _ (hn ▸ ncard_lt_ncard hT (toFinite S)) hTd hTinv rfl
    exact ⟨z, hT.subset hz, h⟩

variable [TopologicalSpace X] [Topology.IsLowerSet X]

/-- **Stong's fixed point theorem** (arXiv:0907.2954, Theorem 6.1): a contractible finite poset has
a point that is fixed by all automorphisms. -/
theorem exists_forall_orderIso_apply_eq [Finite X] [ContractibleSpace X] :
    ∃ x : X, ∀ f : X ≃o X, f x = x := by
  have h : ContractibleSpace (univ : Set X) := (Homeomorph.Set.univ X).contractibleSpace
  obtain ⟨x, -, hx⟩ := exists_mem_forall_orderIso_apply_eq
    ((isDismantlable_iff_contractibleSpace (toFinite univ)).2 h) fun f => by simp
  exact ⟨x, hx⟩

end Stong

/-- **Stong's fixed point theorem** (arXiv:0907.2954, Theorem 6.1): a contractible finite `T₀` space
has a point that is fixed by all homeomorphisms. -/
theorem exists_forall_homeomorph_apply_eq {X : Type*} [TopologicalSpace X] [T0Space X] [Finite X]
    [ContractibleSpace X] : ∃ x : X, ∀ f : X ≃ₜ X, f x = x := by
  let _ := specializationOrder X
  have := isLowerSet_specializationOrder X
  obtain ⟨x, hx⟩ := exists_forall_orderIso_apply_eq (X := X)
  exact ⟨x, fun f => hx (homeomorphOrderIso f)⟩

section Action

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {G : Type*} [Group G]
  [MulAction G ι] [IsInvariant K G]

/-- The automorphism of the poset of faces given by an element of the group. -/
def faceOrderIsoOfSMul (K : PreAbstractSimplicialComplex ι) [IsInvariant K G] (g : G) :
    Face K ≃o Face K where
  toFun σ := ⟨σ.1.map ⟨(g • ·), MulAction.injective g⟩, IsInvariant.smul_mem g σ.2⟩
  invFun σ := ⟨σ.1.map ⟨(g⁻¹ • ·), MulAction.injective g⁻¹⟩, IsInvariant.smul_mem g⁻¹ σ.2⟩
  left_inv σ := Subtype.ext <| by
    ext x
    simp [Finset.mem_map]
  right_inv σ := Subtype.ext <| by
    ext x
    simp [Finset.mem_map]
  map_rel_iff' := Finset.map_subset_map

/-- **Invariant faces of strongly collapsible complexes** (arXiv:0907.2954, Theorem 6.2). If a group
acts on a finite strongly collapsible complex, some face is a union of orbits. -/
theorem exists_invariant_face_of_isStronglyCollapsible (hfin : K.faces.Finite)
    (hK : K.IsStronglyCollapsible) (G : Type*) [Group G] [MulAction G ι] [IsInvariant K G] :
    ∃ σ ∈ K, ∀ g : G, ∀ v ∈ σ, g • v ∈ σ := by
  have := finite_face hfin
  let _ : TopologicalSpace (Face K) := Topology.lowerSet (Face K)
  have : Topology.IsLowerSet (Face K) := ⟨rfl⟩
  have := isStronglyCollapsible_iff_contractibleSpace_face.1 hK
  obtain ⟨σ, hσ⟩ := exists_forall_orderIso_apply_eq (X := Face K)
  refine ⟨σ.1, σ.2, fun g v hv => ?_⟩
  have h : (faceOrderIsoOfSMul K g σ).1 = σ.1 := congrArg Subtype.val (hσ _)
  rw [← h]
  exact Finset.mem_map_of_mem _ hv

/-- **Strongly collapsible complexes with a vertex-transitive group action are simplices**
(arXiv:0907.2954, Corollary 6.4). -/
theorem univ_mem_of_isStronglyCollapsible [Fintype ι] (hK : K.IsStronglyCollapsible) (G : Type*)
    [Group G] [MulAction G ι] [IsInvariant K G] [MulAction.IsPretransitive G ι] :
    Finset.univ ∈ K := by
  obtain ⟨σ, hσ, hinv⟩ := exists_invariant_face_of_isStronglyCollapsible (toFinite _) hK G
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  rwa [show σ = Finset.univ from Finset.eq_univ_iff_forall.2 fun w => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
    exact hinv g v hv] at hσ

end Action

end TopComb.FiniteSpaces
