module

public import TopComb.Evasive.PrimePower
public import TopComb.Nerve.FiniteSubcomplexes

/-!
# Section 2: evasive graph properties

A. Björner, *Topological methods*, Section 2, pp. 1822–1823.

A graph property on a finite vertex set `V` is a set `𝒢` of simple graphs on `V` that contains with
a graph all isomorphic graphs (`IsGraphProperty 𝒢`). It is monotone, that is closed under the
deletion of edges, if it is a lower set (`IsLowerSet 𝒢`), see `section_2_monotone`. The type
`PotentialEdge V` consists of the pairs of distinct vertices. The property is evasive
(`IsEvasiveGraphProperty 𝒢`) if every strategy that decides by questions "is `{x, y}` an edge?"
whether a graph belongs to `𝒢` has to ask about all pairs in the worst case.

A monotone property is a simplicial complex: `graphPropertyComplex 𝒢 h` has the pairs of vertices as
points, and its simplices are the nonempty sets of pairs that are the edges of a graph in `𝒢`.
The empty simplex of the chapter is not a simplex here. `Nerve.Poly K` is the geometric realization
of a complex `K`, and `IsNonevasive K` is the recursive notion of the chapter, item (11.1).
-/

public section

open TopComb TopComb.Smith TauCeti AbstractSimplicialComplex

namespace TopologicalMethods

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

universe u

variable {V : Type u} {𝒢 : Set (SimpleGraph V)}

/-- **Section 2, monotone properties** (p. 1822): for graphs on a finite vertex set, a set of graphs
is a lower set if and only if it is preserved under the deletion of an edge. -/
theorem section_2_monotone [Finite V] :
    IsLowerSet 𝒢 ↔ ∀ G ∈ 𝒢, ∀ e ∈ G.edgeSet, G.deleteEdges {e} ∈ 𝒢 :=
  isLowerSet_iff_deleteEdges

/-- **Theorem 2.1** (p. 1823; J. Kahn, M. Saks, D. Sturtevant): let the number of the vertices be a
power of a prime. Then every monotone graph property that is not trivial is evasive. -/
theorem theorem_2_1 {p k : ℕ} (hp : p.Prime) (hV : Nat.card V = p ^ k) (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) (hne : 𝒢 ≠ ∅) (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 :=
  isEvasiveGraphProperty_of_card_eq_prime_pow hp hV h𝒢 h (Set.nonempty_iff_ne_empty.2 hne) huniv

/-- **Section 2, the two notions of evasiveness** (p. 1823): a nonempty monotone set of graphs with
at least two vertices is not evasive if and only if, as a simplicial complex, it is nonevasive in
the recursive sense. The isomorphism invariance is not needed. -/
theorem section_2_nonevasive_iff [Finite V] [Nontrivial V] (h : IsLowerSet 𝒢) (hne : 𝒢 ≠ ∅) :
    ¬IsEvasiveGraphProperty 𝒢 ↔ IsNonevasive (graphPropertyComplex 𝒢 h) :=
  not_isEvasiveGraphProperty_iff_isNonevasive h (Set.nonempty_iff_ne_empty.2 hne)

/-- **2.2** (p. 1823): if a nonempty monotone property of graphs with at least two vertices is not
evasive, then the realization of its complex is contractible. The isomorphism invariance is not
needed. -/
theorem item_2_2 [Finite V] [Nontrivial V] (h : IsLowerSet 𝒢) (hne : 𝒢 ≠ ∅)
    (hev : ¬IsEvasiveGraphProperty 𝒢) :
    ContractibleSpace (Nerve.Poly (graphPropertyComplex 𝒢 h)) := by
  classical
  exact Nerve.contractibleSpace_poly_of_collapsible
    ((section_2_nonevasive_iff h hne).1 hev).collapsible

/-- **2.3** (p. 1823): let the number of the vertices be a power of a prime `p`, and let `𝒢` be a
monotone graph property. There is a group `Γ` of permutations of `V` that acts by simplicial
automorphisms on the complex of `𝒢`, is transitive on the pairs of distinct vertices, and has a
normal `p`-subgroup `Γ₁` with cyclic quotient `Γ/Γ₁`. -/
theorem item_2_3 {p k : ℕ} (hp : p.Prime) (hV : Nat.card V = p ^ k) (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) :
    ∃ Γ : Subgroup (Equiv.Perm V),
      (∀ γ : Γ, ∀ S : Finset (PotentialEdge V),
        S.map (MulAction.toPerm γ : Equiv.Perm (PotentialEdge V)).toEmbedding ∈
          graphPropertyComplex 𝒢 h ↔ S ∈ graphPropertyComplex 𝒢 h) ∧
      (∀ e e' : PotentialEdge V, ∃ γ : Γ, γ • e = e') ∧
      ∃ (Γ₁ : Subgroup Γ) (_ : Γ₁.Normal), IsPGroup p Γ₁ ∧ IsCyclic (Γ ⧸ Γ₁) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ pow_ne_zero _ hp.ne_zero)
  -- the first property holds for every group of permutations
  have key : ∀ (γ : Equiv.Perm V) (S : Finset (PotentialEdge V)), S ∈ graphPropertyComplex 𝒢 h →
      S.map (MulAction.toPerm γ : Equiv.Perm (PotentialEdge V)).toEmbedding ∈
        graphPropertyComplex 𝒢 h := by
    intro γ S hS
    rw [mem_graphPropertyComplex] at hS ⊢
    refine ⟨hS.1.map, ?_⟩
    have h1 : ((S.map (MulAction.toPerm γ : Equiv.Perm (PotentialEdge V)).toEmbedding :
        Finset (PotentialEdge V)) : Set (PotentialEdge V)) = potentialEdgeEquiv γ '' S := by
      rw [Finset.coe_map]
      rfl
    rw [h1, graphOfEdges_image]
    exact isGraphProperty_iff_perm.1 h𝒢 γ _ hS.2
  have key' : ∀ (γ : Equiv.Perm V) (S : Finset (PotentialEdge V)),
      S.map (MulAction.toPerm γ : Equiv.Perm (PotentialEdge V)).toEmbedding ∈
        graphPropertyComplex 𝒢 h ↔ S ∈ graphPropertyComplex 𝒢 h := by
    refine fun γ S => ⟨fun hS => ?_, key γ S⟩
    have h1 := key γ⁻¹ _ hS
    rw [Finset.map_map] at h1
    convert h1
    rw [eq_comm]
    convert Finset.map_refl
    ext x : 1
    exact inv_smul_smul γ x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton V := (Nat.card_eq_one_iff_unique.1 (hV.trans (pow_zero p))).1
    have : IsEmpty (PotentialEdge V) := ⟨fun e => by
      obtain ⟨e, he⟩ := e
      induction e with
      | _ x y => exact he (Subsingleton.elim x y)⟩
    refine ⟨⊥, fun γ S => key' γ S, fun e => isEmptyElim e, ⊤, inferInstance,
      IsPGroup.of_card (n := 0) (by simp), ?_⟩
    have : Subsingleton ((⊥ : Subgroup (Equiv.Perm V)) ⧸
        (⊤ : Subgroup (⊥ : Subgroup (Equiv.Perm V)))) := QuotientGroup.subsingleton_quotient_top
    exact isCyclic_of_subsingleton
  · have hF : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk.ne'
    have : Finite (GaloisField p k) := Nat.finite_of_card_ne_zero (hF ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨e⟩ := Finite.card_eq.1 (hF.trans hV.symm)
    let φ : Equiv.Perm (GaloisField p k) ≃* Equiv.Perm V := e.permCongrHom
    let ψ := φ.subgroupMap (affinePerms (GaloisField p k))
    let Λ := (affinePermsSlope (GaloisField p k)).ker
    have hN : (Λ.map (ψ : affinePerms (GaloisField p k) →*
        (affinePerms (GaloisField p k)).map (φ : _ →* Equiv.Perm V))).Normal :=
      Subgroup.Normal.map (H := Λ) inferInstance _ ψ.surjective
    refine ⟨(affinePerms (GaloisField p k)).map (φ : _ →* Equiv.Perm V), fun γ S => key' γ S,
      fun x y => ?_,
      _, hN, (isPGroup_ker_affinePermsSlope hF).map _, ?_⟩
    · obtain ⟨g, hg⟩ := (isPretransitive_potentialEdge
        (G := affinePerms (GaloisField p k)) (V := GaloisField p k)).exists_smul_eq
        (potentialEdgeEquiv e.symm x) (potentialEdgeEquiv e.symm y)
      refine ⟨ψ g, (potentialEdgeEquiv e.symm).injective (Eq.trans ?_ hg)⟩
      obtain ⟨x, hx⟩ := x
      refine Subtype.ext ?_
      induction x with
      | _ a b =>
        change s(e.symm (e (g.1 (e.symm a))), e.symm (e (g.1 (e.symm b)))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        rfl
    · exact isCyclic_of_surjective (QuotientGroup.congr Λ _ ψ rfl)
        (QuotientGroup.congr Λ _ ψ rfl).surjective

/-- **Section 2, the theorem of Oliver** (p. 1823; R. Oliver, 1975): let `Γ` be a finite group with
a normal `p`-subgroup `Γ₁` such that `Γ/Γ₁` is cyclic. Every action of `Γ` by simplicial maps on a
finite complex that is acyclic over the field with `p` elements has a point of the realization that
is fixed by `Γ`. -/
theorem section_2_oliver {W : Type} [Finite W] (K : AbstractSimplicialComplex W) {Γ : Type}
    [Group Γ] [Finite Γ] [MulAction Γ W] [K.IsSimplicialAction Γ] {p : ℕ} [Fact p.Prime]
    (Γ₁ : Subgroup Γ) [Γ₁.Normal] (hΓ₁ : IsPGroup p Γ₁) [IsCyclic (Γ ⧸ Γ₁)]
    (hK : IsSingularModAcyclic p K.Realization) : ∃ x : K.Realization, ∀ γ : Γ, γ • x = x :=
  nonempty_fixedPoints_realization K Γ₁ hΓ₁ hK

end TopologicalMethods
