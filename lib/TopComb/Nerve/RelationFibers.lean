module

public import TopComb.Nerve.LowerFiniteFiber

/-!
# Relations between posets with contractible fibers

Let `R` be a relation between two posets `P` and `Q` that is closed under passing to smaller
elements. If for every `p` the order complex of the elements of `Q` related to `p` is contractible,
and the same holds with `P` and `Q` interchanged, then the order complexes of `P` and `Q` are
homotopy equivalent (`TopComb.Nerve.nonempty_homotopyEquiv_of_relation`). The posets may be
infinite. This is a form of Dowker's theorem and of the fiber lemma of D. Quillen, *Homotopy
properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978), 101–128,
Proposition 1.7.

The proof compares both posets with the poset of the pairs of a finite chain of `P` and a finite
chain of `Q` that contain related elements. A finite chain has only finitely many subchains, so that
the fiber lemma for posets with finite lower sets applies.

`TopComb.Nerve.nonempty_homotopyEquiv_realization_of_relation` is the statement for simplicial
complexes and a relation between their vertices.
-/

@[expose] public section

open Set AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.Nerve

universe u v

attribute [local instance] Classical.decEq Classical.propDecidable

section Transfer

variable {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B]

private theorem contractibleSpace_of_homotopic (f : A →o B) (g : B →o A)
    [ContractibleSpace (Realization (orderComplex A))]
    (h : ((orderComplexMap (f.comp g)).realizationMap).Homotopic
      (orderComplexMap (OrderHom.id : B →o B)).realizationMap) :
    ContractibleSpace (Realization (orderComplex B)) := by
  rw [contractible_iff_id_nullhomotopic]
  have h1 : (orderComplexMap (OrderHom.id : B →o B)).realizationMap = ContinuousMap.id _ := by
    rw [orderComplexMap_id, SimplicialMap.realizationMap_id]
  rw [h1, orderComplexMap_comp, SimplicialMap.realizationMap_comp] at h
  obtain ⟨y, hy⟩ := (id_nullhomotopic (Realization (orderComplex A)))
  refine ⟨(orderComplexMap f).realizationMap y, h.symm.trans ?_⟩
  exact (ContinuousMap.Homotopic.refl (orderComplexMap f).realizationMap).comp
    (hy.comp (ContinuousMap.Homotopic.refl (orderComplexMap g).realizationMap))

/-- If `f ∘ g` lies above the identity, the contractibility of the source of `f` implies that of its
target. -/
theorem contractibleSpace_orderComplex_of_le (f : A →o B) (g : B →o A) (h : ∀ b, b ≤ f (g b))
    [ContractibleSpace (Realization (orderComplex A))] :
    ContractibleSpace (Realization (orderComplex B)) :=
  contractibleSpace_of_homotopic f g
    (PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le (f := OrderHom.id)
      (g := f.comp g) h).symm

/-- If `f ∘ g` lies below the identity, the contractibility of the source of `f` implies that of its
target. -/
theorem contractibleSpace_orderComplex_of_ge (f : A →o B) (g : B →o A) (h : ∀ b, f (g b) ≤ b)
    [ContractibleSpace (Realization (orderComplex A))] :
    ContractibleSpace (Realization (orderComplex B)) :=
  contractibleSpace_of_homotopic f g
    (PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le (f := f.comp g)
      (g := OrderHom.id) h)

end Transfer

/-! ### Chains with related elements -/

section Relation

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- The poset of the finite chains of a poset. -/
abbrev Chains (P : Type*) [PartialOrder P] : Type _ := Face (orderComplex P)

/-- The order complex of the poset of finite chains is the barycentric subdivision of the order
complex. -/
noncomputable def chainsHomeomorph (P : Type*) [PartialOrder P] :
    Realization (orderComplex (Chains P)) ≃ₜ Realization (orderComplex P) :=
  barycentricSubdivisionRealizationHomeomorph (orderComplex P)

theorem finite_Iic_chains (C : Chains P) : (Iic C).Finite := by
  refine Set.Finite.of_injOn (f := fun D : Chains P ↦ D.1) (t := (C.1.powerset : Set (Finset P)))
    (fun D hD ↦ ?_) (fun D _ D' _ h ↦ Subtype.ext h) (Finset.finite_toSet _)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 hD)

/-- A nonempty finite chain has a least element. -/
theorem exists_least_of_chains (C : Chains P) : ∃ m ∈ C.1, ∀ c ∈ C.1, m ≤ c := by
  have hC := C.2
  rw [mem_orderComplex_iff'] at hC
  obtain ⟨m, hm⟩ := Finset.exists_minimal hC.1
  refine ⟨m, hm.prop, fun c hc ↦ ?_⟩
  rcases hC.2 m hm.prop c hc with h | h
  · exact h
  · exact hm.le_of_le hc h

variable (R : P → Q → Prop)

/-- The poset of the pairs of finite chains that contain related elements. -/
abbrev RelatedChains : Type _ :=
  {w : Chains P × Chains Q // ∃ p ∈ w.1.1, ∃ q ∈ w.2.1, R p q}

/-- The finite chains with an element that is related to an element of the chain `C`. -/
abbrev ChainsRelatedTo (C : Chains P) : Type _ := {D : Chains Q // ∃ p ∈ C.1, ∃ q ∈ D.1, R p q}

variable {R}

private theorem contractibleSpace_chainsRelatedTo (hR : ∀ {p p' q}, p' ≤ p → R p q → R p' q)
    (h : ∀ p, ContractibleSpace (Realization (orderComplex {q // R p q}))) (C : Chains P) :
    ContractibleSpace (Realization (orderComplex (ChainsRelatedTo R C))) := by
  obtain ⟨m, hm, hmin⟩ := exists_least_of_chains C
  have := h m
  have : ContractibleSpace (Realization (orderComplex (Chains {q // R m q}))) :=
    (chainsHomeomorph {q // R m q}).contractibleSpace
  let f : Chains {q // R m q} →o ChainsRelatedTo R C :=
    { toFun := fun E ↦ ⟨⟨E.1.map (Function.Embedding.subtype _), by
          have hE := E.2
          rw [mem_orderComplex_iff'] at hE ⊢
          refine ⟨hE.1.map, fun a ha b hb ↦ ?_⟩
          obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
          exact hE.2 a' ha' b' hb'⟩, by
        have hE := E.2
        rw [mem_orderComplex_iff'] at hE
        obtain ⟨q, hq⟩ := hE.1
        exact ⟨m, hm, q.1, Finset.mem_map_of_mem _ hq, q.2⟩⟩
      monotone' := fun _ _ h ↦ Finset.map_subset_map.2 h }
  let g : ChainsRelatedTo R C →o Chains {q // R m q} :=
    { toFun := fun D ↦ ⟨D.1.1.subtype (R m), by
        have hD := D.1.2
        rw [mem_orderComplex_iff'] at hD ⊢
        obtain ⟨p, hp, q, hq, hpq⟩ := D.2
        refine ⟨⟨⟨q, hR (hmin p hp) hpq⟩, Finset.mem_subtype.2 hq⟩, fun a ha b hb ↦ ?_⟩
        exact hD.2 a.1 (Finset.mem_subtype.1 ha) b.1 (Finset.mem_subtype.1 hb)⟩
      monotone' := fun D D' h a ha ↦ Finset.mem_subtype.2 (h (Finset.mem_subtype.1 ha)) }
  refine contractibleSpace_orderComplex_of_ge f g fun D ↦ ?_
  intro q hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hq
  exact Finset.mem_subtype.1 ha

/-- The projection of the related chains to the first chain. -/
def relatedChainsFst (R : P → Q → Prop) : RelatedChains R →o Chains P :=
  ⟨fun w ↦ w.1.1, fun _ _ h ↦ h.1⟩

private theorem nonempty_homotopyEquiv_relatedChains (hR : ∀ {p p' q}, p' ≤ p → R p q → R p' q)
    (h : ∀ p, ContractibleSpace (Realization (orderComplex {q // R p q}))) :
    Nonempty (Realization (orderComplex (RelatedChains R)) ≃ₕ Realization (orderComplex P)) := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_finite_Iic finite_Iic_chains
    (relatedChainsFst R) fun C ↦ by
      have := contractibleSpace_chainsRelatedTo (R := R) hR h C
      let f : ChainsRelatedTo R C →o {w : RelatedChains R // relatedChainsFst R w ≤ C} :=
        ⟨fun D ↦ ⟨⟨(C, D.1), D.2⟩, le_rfl⟩, fun _ _ h ↦ ⟨le_rfl, h⟩⟩
      let g : {w : RelatedChains R // relatedChainsFst R w ≤ C} →o ChainsRelatedTo R C :=
        ⟨fun w ↦ ⟨w.1.1.2, by
          obtain ⟨p, hp, q, hq, hpq⟩ := w.1.2
          exact ⟨p, w.2 hp, q, hq, hpq⟩⟩, fun _ _ h ↦ h.2⟩
      exact contractibleSpace_orderComplex_of_le f g fun w ↦ ⟨w.2, le_rfl⟩
  exact ⟨e.trans (chainsHomeomorph P).toHomotopyEquiv⟩

/-- **Relations with contractible fibers.** Let `R` be a relation between two posets that is closed
under passing to smaller elements. If the elements of `Q` that are related to `p` have a
contractible order complex for every `p`, and the elements of `P` that are related to `q` have a
contractible order complex for every `q`, then the order complexes of `P` and `Q` are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_of_relation (hR : ∀ {p p' q q'}, p' ≤ p → q' ≤ q → R p q → R p' q')
    (hP : ∀ p, ContractibleSpace (Realization (orderComplex {q // R p q})))
    (hQ : ∀ q, ContractibleSpace (Realization (orderComplex {p // R p q}))) :
    Nonempty (Realization (orderComplex P) ≃ₕ Realization (orderComplex Q)) := by
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_relatedChains (R := R) (fun h ↦ hR h le_rfl) hP
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_relatedChains (R := fun q p ↦ R p q)
    (fun h ↦ hR le_rfl h) hQ
  let i : RelatedChains R ≃o RelatedChains fun q p ↦ R p q :=
    { toFun := fun w ↦ ⟨(w.1.2, w.1.1), by
        obtain ⟨p, hp, q, hq, h⟩ := w.2
        exact ⟨q, hq, p, hp, h⟩⟩
      invFun := fun w ↦ ⟨(w.1.2, w.1.1), by
        obtain ⟨q, hq, p, hp, h⟩ := w.2
        exact ⟨p, hp, q, hq, h⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ and_comm }
  exact ⟨e₁.symm.trans ((orderComplexHomeomorphOfOrderIso i).toHomotopyEquiv.trans e₂)⟩

end Relation

/-! ### Simplicial complexes -/

section Complexes

variable {α : Type u} {β : Type v}

/-- The faces of `K` with vertices in `S` are the faces of the induced complex on `S`. -/
theorem contractibleSpace_faces_subset {K : AbstractSimplicialComplex α} {S : Set α}
    {L : AbstractSimplicialComplex S}
    (hL : ∀ ρ : Finset S, ρ ∈ L ↔ ρ.map (Function.Embedding.subtype _) ∈ K)
    [ContractibleSpace (Realization L)] {p : Face K → Prop} (hp : ∀ σ, p σ ↔ ∀ a ∈ σ.1, a ∈ S) :
    ContractibleSpace (Realization (orderComplex {σ : Face K // p σ})) := by
  let i : Face L ≃o {σ : Face K // p σ} :=
    { toFun := fun ρ ↦ ⟨⟨ρ.1.map (Function.Embedding.subtype _), (hL _).1 ρ.2⟩,
          (hp _).2 fun a ha ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
        exact b.2⟩
      invFun := fun σ ↦ ⟨σ.1.1.subtype (· ∈ S), (hL _).2 (by
        rw [Finset.subtype_map_of_mem ((hp _).1 σ.2)]
        exact σ.1.2)⟩
      left_inv := fun ρ ↦ Subtype.ext (by
        ext a
        simp)
      right_inv := fun σ ↦ Subtype.ext (Subtype.ext (Finset.subtype_map_of_mem ((hp _).1 σ.2)))
      map_rel_iff' := fun {_ _} ↦ Finset.map_subset_map }
  exact ((orderComplexHomeomorphOfOrderIso i).symm.trans
    (barycentricSubdivisionRealizationHomeomorph L)).contractibleSpace

/-- Let `r` be a relation between the vertices of two simplicial complexes `K` and `L`. If for every
face of one complex the faces of the other complex whose vertices are related to all its vertices
form a contractible complex, then `K` and `L` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_realization_of_relation {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (r : α → β → Prop)
    (hK : ∀ σ : Face K, ContractibleSpace
      (Realization (orderComplex {τ : Face L // ∀ a ∈ σ.1, ∀ b ∈ τ.1, r a b})))
    (hL : ∀ τ : Face L, ContractibleSpace
      (Realization (orderComplex {σ : Face K // ∀ a ∈ σ.1, ∀ b ∈ τ.1, r a b}))) :
    Nonempty (K.Realization ≃ₕ L.Realization) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_relation
    (R := fun (σ : Face K) (τ : Face L) ↦ ∀ a ∈ σ.1, ∀ b ∈ τ.1, r a b)
    (fun {σ σ' τ τ'} (h : σ'.1 ⊆ σ.1) (h' : τ'.1 ⊆ τ.1) hr a ha b hb ↦
      hr a (h ha) b (h' hb)) hK hL
  exact ⟨(barycentricSubdivisionRealizationHomeomorph K).symm.toHomotopyEquiv.trans
    (e.trans (barycentricSubdivisionRealizationHomeomorph L).toHomotopyEquiv)⟩

end Complexes

end TopComb.Nerve
