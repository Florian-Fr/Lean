module

public import NeuralCodes.Decide
public import NeuralCodes.Mandatory
public import TopComb.Simplicial.EdgePathPresentation
public import TopComb.Simplicial.VertexComponents
public import TopComb.Connectivity.Polyhedron
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization

/-!
# Proposition 4.4: contractible graphs are collapsible

The links of the nonempty faces of the complex of a `3`-sparse code are graphs (complexes whose
faces have at most two vertices). A contractible graph is a tree, and trees are collapsible
(remove a leaf). So for `3`-sparse codes the mandatory faces are exactly the nonempty faces whose
link is not collapsible, local goodness agrees with local greatness, and both are decided by
`NeuralCodes.locallyGreatDecide` (Proposition 4.4).

A contractible complex is connected and has trivial fundamental group. Through the edge-path
group, the first makes every vertex reachable along edges from a base vertex, and the second
(by the presentation of the edge-path group from a breadth-first spanning tree, in which a graph
has no relations) makes every edge a tree edge. A vertex at maximal distance from the base vertex
is then a leaf.

## Main results

* `NeuralCodes.collapsible_of_isContractible_of_card_le_two`: contractible graphs are collapsible.
* `NeuralCodes.proposition_4_4`: for `3`-sparse codes, local goodness and local greatness agree.
* `NeuralCodes.locallyGreatDecide_eq_true_iff_locallyGood`: the decision procedure.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb

namespace NeuralCodes

/-! ### Connectivity and trivial fundamental group, combinatorially -/

section Abstract

variable {V : Type*} (A : AbstractSimplicialComplex V)

theorem edgeReachable_of_eqvGen [DecidableEq V] {a b : V}
    (h : Relation.EqvGen (fun v w : V => ({v, w} : Finset V) ∈ A) a b) : EdgeReachable A a b := by
  induction h with
  | rel v w hvw =>
    exact (EdgeReachable.refl v).of_isEdge
      ((AbstractSimplicialComplex.isEdge_iff A).mpr ⟨{v, w}, hvw, by simp, by simp⟩)
  | refl v => exact EdgeReachable.refl v
  | symm v w _ ih => exact ih.elim fun p => ⟨p.reverse⟩
  | trans u v w _ _ ih₁ ih₂ => exact ih₂.elim fun q => ih₁.of_path q

/-- In a complex with path-connected realization, all vertices are joined by edge paths. -/
theorem edgeReachable_of_contractible [DecidableEq V] [ContractibleSpace A.Realization]
    (a b : V) : EdgeReachable A a b := by
  have h := VertexComponents.component_of_joined A
    (PathConnectedSpace.joined (A.vertex a) (A.vertex b))
  rw [VertexComponents.component_on_star A (VertexComponents.vertex_mem_star A a),
    VertexComponents.component_on_star A (VertexComponents.vertex_mem_star A b)] at h
  exact edgeReachable_of_eqvGen A (Quot.eqvGen_exact h)

/-- In a graph with simply connected realization, every edge of the component of `v₀` is an edge
of the breadth-first tree: an edge outside it would be a free generator of the edge-path group. -/
theorem isBfsTreeEdge_of_contractible [LinearOrder V] [ContractibleSpace A.Realization]
    (hA : ∀ σ ∈ A, σ.card ≤ 2) {v₀ a b : V} (hab : a < b) (h : A.IsEdge a b)
    (ha : EdgeReachable A v₀ a) : IsBfsTreeEdge A v₀ a b := by
  by_contra hne
  let g : EdgeGen A v₀ := ⟨(a, b), hab, h, ha, hne⟩
  let f : EdgeGen A v₀ → Multiplicative ℤ := fun x => if x = g then Multiplicative.ofAdd 1 else 1
  have hrels : ∀ r ∈ edgeRels A v₀, FreeGroup.lift f r = 1 := by
    rintro r ⟨a', b', c', hab', hbc', htri, -, -⟩
    obtain ⟨σ, hσ, ha', hb', hc'⟩ := (AbstractSimplicialComplex.isTriangle_iff A).mp htri
    have hsub : ({a', b', c'} : Finset V) ⊆ σ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({a', b', c'} : Finset V).card = 3 :=
      card_eq_three.mpr ⟨a', b', c', hab'.ne, (hab'.trans hbc').ne, hbc'.ne, rfl⟩
    have := card_le_card hsub
    have := hA σ hσ
    omega
  have : Subsingleton (PresentedGroup (edgeRels A v₀)) :=
    ((edgePresentationEquiv A v₀).trans
      (A.edgePathGroupMulEquivFundamentalGroup v₀)).toEquiv.subsingleton
  have key := congrArg (PresentedGroup.toGroup hrels) (Subsingleton.elim (PresentedGroup.of g) 1)
  rw [PresentedGroup.toGroup.of, map_one] at key
  simp [f] at key

/-- In a graph whose vertices are all reachable from `v₀` and whose edges are all tree edges, a
vertex at maximal distance from `v₀` is a leaf: its only neighbour is its parent. -/
theorem exists_leaf [Finite V] [LinearOrder V] {v₀ : V} (hreach : ∀ a, EdgeReachable A v₀ a)
    (htree : ∀ a b, a < b → A.IsEdge a b → IsBfsTreeEdge A v₀ a b) {a₁ : V} (ha₁ : a₁ ≠ v₀) :
    ∃ a, a ≠ v₀ ∧ bfsParent A v₀ a ≠ a ∧ A.IsEdge (bfsParent A v₀ a) a ∧
      ∀ b, b ≠ a → A.IsEdge a b → b = bfsParent A v₀ a := by
  have : Nonempty V := ⟨a₁⟩
  obtain ⟨a, ha⟩ := Finite.exists_max (edgeDist A v₀)
  have hpos : edgeDist A v₀ a₁ ≠ 0 := fun h => ha₁ (eq_of_edgeDist_eq_zero (hreach a₁) h).symm
  have hav : a ≠ v₀ := by
    rintro rfl
    have := ha a₁
    rw [edgeDist_self] at this
    omega
  obtain ⟨-, hedge, -⟩ := bfsParent_spec (hreach a) hav
  refine ⟨a, hav, bfsParent_ne (hreach a) hav, hedge, fun b hba hab => ?_⟩
  have ht : IsBfsTreeEdge A v₀ a b := by
    rcases lt_or_gt_of_ne hba.symm with h | h
    · exact htree a b h hab
    · exact (htree b a h hab.symm).symm
  rcases ht with ⟨hb, hbv, hpb⟩ | ⟨-, -, hpa⟩
  · have := (bfsParent_spec hb hbv).2.2
    rw [hpb] at this
    have := ha b
    omega
  · exact hpa.symm

end Abstract

/-! ### Contractible graphs -/

section Graph

variable {ι : Type*} {L : _root_.PreAbstractSimplicialComplex ι}

theorem pair_mem_of_isEdge_toCx [DecidableEq ι] {a b : {x : ι // ({x} : Finset ι) ∈ L}}
    (h : (PreCx.toCx L).IsEdge a b) : ({a.1, b.1} : Finset ι) ∈ L := by
  obtain ⟨σ, hσ, ha, hb⟩ := (AbstractSimplicialComplex.isEdge_iff _).mp h
  refine (L.isRelLowerSet_faces (PreCx.mem_toCx L |>.mp hσ)).2 ?_ (insert_nonempty _ _)
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_map_of_mem _ ha
  · exact mem_map_of_mem _ hb

theorem isEdge_toCx_of_pair_mem [DecidableEq ι] {a b : {x : ι // ({x} : Finset ι) ∈ L}}
    (h : ({a.1, b.1} : Finset ι) ∈ L) : (PreCx.toCx L).IsEdge a b := by
  refine (AbstractSimplicialComplex.isEdge_iff _).mpr ⟨{a, b}, ?_, by simp, by simp⟩
  rw [PreCx.mem_toCx]
  simpa [map_insert] using h

theorem contractibleSpace_toCx (h : IsContractible L) :
    ContractibleSpace (PreCx.toCx L).Realization :=
  (PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex ι) (le_top L)).contractibleSpace_iff.mpr h

/-- **Contractible graphs are collapsible.** A contractible complex whose faces have at most two
vertices collapses to a point, by removing leaves. -/
theorem collapsible_of_isContractible_of_card_le_two [Finite ι] [LinearOrder ι]
    (L : _root_.PreAbstractSimplicialComplex ι) (hL : ∀ σ ∈ L, σ.card ≤ 2)
    (hc : IsContractible L) : Collapsible L := by
  induction h : L.faces.ncard using Nat.strong_induction_on generalizing L with
  | _ N ih =>
  have := contractibleSpace_toCx hc
  set A := PreCx.toCx L
  have hgr : ∀ σ ∈ A, σ.card ≤ 2 := fun σ hσ => by
    rw [← card_map (Function.Embedding.subtype _)]
    exact hL _ ((PreCx.mem_toCx L).mp hσ)
  let v₀ := VertexComponents.supportVertex A (Classical.arbitrary A.Realization)
  by_cases hpt : ∀ a, a = v₀
  · have hLp : L = point v₀.1 := by
      refine SetLike.ext fun ρ => ?_
      rw [mem_point]
      constructor
      · intro hρ
        obtain ⟨hne, -⟩ := L.isRelLowerSet_faces hρ
        refine (hne.subset_singleton_iff.mp fun x hx => ?_)
        have hx' : ({x} : Finset ι) ∈ L :=
          (L.isRelLowerSet_faces hρ).2 (singleton_subset_iff.mpr hx) (singleton_nonempty x)
        exact mem_singleton.mpr (congrArg Subtype.val (hpt ⟨x, hx'⟩))
      · rintro rfl
        exact v₀.2
    rw [hLp]
    exact Collapsible.point _
  push Not at hpt
  obtain ⟨a₁, ha₁⟩ := hpt
  obtain ⟨a, -, hpa, hedge, hleaf⟩ := exists_leaf A
    (fun a => edgeReachable_of_contractible A v₀ a)
    (fun a b hab h => isBfsTreeEdge_of_contractible A hgr hab h
      (edgeReachable_of_contractible A v₀ a)) ha₁
  set p := bfsParent A v₀ a
  have hpa' : p.1 ≠ a.1 := fun e => hpa (Subtype.ext e)
  have hfree : IsFreePair L {a.1} {p.1, a.1} := by
    refine ⟨a.2, pair_mem_of_isEdge_toCx hedge, ssubset_insert (by simpa using hpa'), ?_⟩
    intro ω hω hsub
    have hall : ∀ z ∈ ω, z = a.1 ∨ z = p.1 := by
      intro z hz
      by_cases hza : z = a.1
      · exact Or.inl hza
      right
      have hpair : ({a.1, z} : Finset ι) ∈ L := by
        refine (L.isRelLowerSet_faces hω).2 ?_ (insert_nonempty _ _)
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hsub (mem_singleton_self _)
        · exact hz
      have hz' : ({z} : Finset ι) ∈ L :=
        (L.isRelLowerSet_faces hω).2 (singleton_subset_iff.mpr hz) (singleton_nonempty z)
      have := hleaf ⟨z, hz'⟩ (fun e => hza (congrArg Subtype.val e))
        (isEdge_toCx_of_pair_mem hpair)
      exact congrArg Subtype.val this
    by_cases hp : p.1 ∈ ω
    · right
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rcases hall z hz with rfl | rfl <;> simp
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hp
        · exact hsub (mem_singleton_self _)
    · left
      refine Subset.antisymm (fun z hz => ?_) hsub
      rcases hall z hz with rfl | rfl
      · exact mem_singleton_self _
      · exact absurd hz hp
  have hcol : ElementaryCollapsesTo L (deletion L {a.1}) :=
    ElementaryCollapsesTo.of_isFreePair hfree rfl
  have hc' : IsContractible (deletion L {a.1}) :=
    (nonempty_homotopyEquiv_of_collapsesTo (CollapsesTo.single hcol)).some.contractibleSpace_iff.mpr
      hc
  have hlt : (deletion L {a.1}).faces.ncard < N := by
    rw [← h]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨fun ω hω => ((mem_deletion).mp hω).1, fun hsub => ?_⟩
    exact ((mem_deletion).mp (hsub a.2)).2 subset_rfl
  exact Collapsible.of_elementaryCollapsesTo hcol
    (ih _ hlt _ (fun σ hσ => hL σ ((mem_deletion).mp hσ).1) hc' rfl)

end Graph

/-! ### Proposition 4.4 -/

/-- The links of the nonempty faces of the complex of a `3`-sparse code are graphs. -/
theorem card_le_two_of_mem_link {n : ℕ} {C : Code n} (hC : C.IsSparse 3) {σ : Finset (Fin n)}
    (hσ : σ ∈ C.complex) {τ : Finset (Fin n)} (hτ : τ ∈ link C.complex σ) : τ.card ≤ 2 := by
  obtain ⟨-, hdisj, hu⟩ := mem_link.mp hτ
  obtain ⟨-, c, hc, huc⟩ := Code.mem_complex.mp hu
  have h1 := card_le_card huc
  have h2 := hC c hc
  rw [card_union_of_disjoint hdisj] at h1
  have h3 := (Code.mem_complex.mp hσ).1.card_pos
  omega

/-- Proposition 4.4 in terms of mandatory faces: for a `3`-sparse code, containing every mandatory
face is equivalent to local greatness. The links are graphs, and contractible graphs are
collapsible. -/
theorem proposition_4_4_containsMandatory {n : ℕ} {C : Code n} (hC : C.IsSparse 3) :
    C.ContainsMandatory ↔ C.LocallyGreat := by
  constructor
  · intro h σ hσ hσC
    rw [proposition_B_2]
    refine collapsible_of_isContractible_of_card_le_two _
      (fun τ hτ => card_le_two_of_mem_link hC hσ hτ) ?_
    by_contra hnc
    exact hσC (h ⟨hσ, hnc⟩)
  · intro h σ hσ
    by_contra hσC
    exact hσ.2 (lemma_5_5_contractible (h σ hσ.1 hσC))

/-- **Proposition 4.4.** For a `3`-sparse code, local goodness is equivalent to local greatness
(the remark of Section 6 on `3`-sparse codes). -/
theorem proposition_4_4 {n : ℕ} {C : Code n} (hC : C.IsSparse 3) :
    C.LocallyGood ↔ C.LocallyGreat :=
  proposition_2_18.trans (proposition_4_4_containsMandatory hC)

/-- The decision procedure of Proposition 4.4 in terms of mandatory faces. -/
theorem locallyGreatDecide_eq_true_iff_containsMandatory {n : ℕ} {C : Code n}
    (hC : C.IsSparse 3) : locallyGreatDecide C = true ↔ C.ContainsMandatory :=
  (locallyGreatDecide_eq_true_iff C).trans (proposition_4_4_containsMandatory hC).symm

/-- **Proposition 4.4**, the decision procedure: for `3`-sparse codes, `locallyGreatDecide` decides
local goodness. -/
theorem locallyGreatDecide_eq_true_iff_locallyGood {n : ℕ} {C : Code n}
    (hC : C.IsSparse 3) : locallyGreatDecide C = true ↔ C.LocallyGood :=
  (locallyGreatDecide_eq_true_iff C).trans (proposition_4_4 hC).symm

end NeuralCodes
