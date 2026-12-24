module

public import TopComb.Evasive.GraphProperty
public import TopComb.Smith.GComplex
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Permutations of the vertices of graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.1, pp. 225 and 228–229.

A group that acts on the vertices acts on the potential edges, on the graphs and on the complex of a
monotone graph property. A bijection of the sets of vertices carries graph properties to graph
properties, with the same number of questions.

* `potentialEdgeEquiv e`: the bijection of the potential edges that belongs to a bijection `e` of
  the vertices;
* `potentialEdgeMulAction`: the action of a group on the potential edges;
* `isPretransitive_potentialEdge`: the action is transitive if the group acts doubly transitively
  on the vertices;
* `isInvariant_graphPropertyComplex`: the complex of a family of graphs is invariant under every
  group that preserves the family;
* `transferProperty e 𝒢`: the family of graphs on `W` that corresponds to the family `𝒢` of graphs
  on `V` under a bijection `e : V ≃ W`;
* `isEvasiveGraphProperty_transferProperty_iff`: it is evasive if and only if `𝒢` is.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Smith

namespace TopComb

universe u v w

/-! ### Decision trees with renamed questions -/

namespace DecisionTree

variable {ι : Type u} {κ : Type v} {α : Type w}

/-- The decision tree that asks about `f v` where the given tree asks about `v`. -/
def mapQuestions (f : ι → κ) : DecisionTree ι α → DecisionTree κ α
  | answer a => answer a
  | query v no yes => query (f v) (no.mapQuestions f) (yes.mapQuestions f)

theorem run_mapQuestions (f : ι → κ) (T : DecisionTree ι α) (S : Set κ) :
    (T.mapQuestions f).run S = T.run (f ⁻¹' S) := by
  induction T with
  | answer a => rfl
  | query v no yes ih₀ ih₁ =>
    by_cases h : f v ∈ S
    · rw [mapQuestions, run_query_of_mem h, run_query_of_mem (Set.mem_preimage.2 h), ih₁]
    · rw [mapQuestions, run_query_of_notMem h, run_query_of_notMem (mt Set.mem_preimage.1 h), ih₀]

theorem queries_mapQuestions (f : ι → κ) (T : DecisionTree ι α) (S : Set κ) :
    (T.mapQuestions f).queries S = T.queries (f ⁻¹' S) := by
  induction T with
  | answer a => rfl
  | query v no yes ih₀ ih₁ =>
    by_cases h : f v ∈ S
    · rw [mapQuestions, queries_query_of_mem h, queries_query_of_mem (Set.mem_preimage.2 h), ih₁]
    · rw [mapQuestions, queries_query_of_notMem h,
        queries_query_of_notMem (mt Set.mem_preimage.1 h), ih₀]

end DecisionTree

section Rename

variable {ι : Type u} {κ : Type v} {X : Type*} {ask : X → Set κ} {P : Set X}

/-- **Renaming the questions** along a bijection does not change the number of questions that are
needed. -/
theorem decidedWithin_preimage_equiv_iff (e : ι ≃ κ) {k : ℕ} :
    DecidedWithin (fun x => e ⁻¹' ask x) P k ↔ DecidedWithin ask P k := by
  constructor
  · rintro ⟨T, hT, hk⟩
    exact ⟨T.mapQuestions e, fun x => by rw [T.run_mapQuestions]; exact hT x,
      fun x => by rw [T.queries_mapQuestions]; exact hk x⟩
  · rintro ⟨T, hT, hk⟩
    have h : ∀ x, e.symm ⁻¹' (e ⁻¹' ask x) = ask x := fun x => by
      rw [← Set.preimage_comp, e.self_comp_symm, Set.preimage_id]
    exact ⟨T.mapQuestions e.symm, fun x => by rw [T.run_mapQuestions, h]; exact hT x,
      fun x => by rw [T.queries_mapQuestions, h]; exact hk x⟩

/-- Renaming the questions along a bijection does not change whether a problem is evasive. -/
theorem isEvasiveProblem_preimage_equiv_iff (e : ι ≃ κ) :
    IsEvasiveProblem (fun x => e ⁻¹' ask x) P ↔ IsEvasiveProblem ask P := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h₁ : ∀ (T : DecisionTree ι Bool), T.Decides (fun x => e ⁻¹' ask x) P :=
      fun _ x => hX.elim x
    have h₂ : ∀ (T : DecisionTree κ Bool), T.Decides ask P := fun _ x => hX.elim x
    exact iff_of_false (fun h => hX.elim (h (.answer true) (h₁ _)).choose)
      fun h => hX.elim (h (.answer true) (h₂ _)).choose
  · rw [isEvasiveProblem_iff_forall_lt, isEvasiveProblem_iff_forall_lt, Nat.card_congr e]
    simp only [decidedWithin_preimage_equiv_iff]

end Rename

/-! ### Bijections of the vertices -/

section Equiv

variable {V : Type u} {W : Type v}

/-- The bijection of the potential edges that belongs to a bijection of the vertices. -/
def potentialEdgeEquiv (e : V ≃ W) : PotentialEdge V ≃ PotentialEdge W where
  toFun x := ⟨Sym2.map e x.1, fun h => x.2 ((Sym2.isDiag_map e.injective).1 h)⟩
  invFun x := ⟨Sym2.map e.symm x.1, fun h => x.2 ((Sym2.isDiag_map e.symm.injective).1 h)⟩
  left_inv x := Subtype.ext (by
    change Sym2.map e.symm (Sym2.map e x.1) = x.1
    rw [Sym2.map_map, e.symm_comp_self, Sym2.map_id, id])
  right_inv x := Subtype.ext (by
    change Sym2.map e (Sym2.map e.symm x.1) = x.1
    rw [Sym2.map_map, e.self_comp_symm, Sym2.map_id, id])

theorem coe_potentialEdgeEquiv (e : V ≃ W) (x : PotentialEdge V) :
    (potentialEdgeEquiv e x : Sym2 W) = Sym2.map e x.1 := rfl

theorem potentialEdgeEquiv_potentialEdge (e : V ≃ W) {x y : V} (h : x ≠ y) :
    potentialEdgeEquiv e (potentialEdge h) = potentialEdge (e.injective.ne h) := rfl

/-- The edges of the graph on `V` that corresponds to a graph `H` on `W`. -/
theorem edgeOracle_comap (e : V ≃ W) (H : SimpleGraph W) :
    edgeOracle (H.comap e) = potentialEdgeEquiv e ⁻¹' edgeOracle H := by
  ext ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ a b => exact Iff.rfl

/-- The edges of the graph on `W` that corresponds to a graph `G` on `V`. -/
theorem edgeOracle_map (e : V ≃ W) (G : SimpleGraph V) :
    edgeOracle (G.map e.toEmbedding) = potentialEdgeEquiv e '' edgeOracle G := by
  rw [← (potentialEdgeEquiv e).preimage_eq_iff_eq_image, ← edgeOracle_comap]
  exact congrArg edgeOracle (SimpleGraph.comap_map_eq e.toEmbedding G)

/-- The graph with the renamed edges. -/
theorem graphOfEdges_image (e : V ≃ W) (S : Set (PotentialEdge V)) :
    graphOfEdges (potentialEdgeEquiv e '' S) = (graphOfEdges S).map e.toEmbedding :=
  edgeOracle_injective (by rw [edgeOracle_map, edgeOracle_graphOfEdges, edgeOracle_graphOfEdges])

/-- **Transfer along a bijection of the vertices**: the family of the graphs on `W` that correspond
under `e : V ≃ W` to the graphs in `𝒢`. -/
def transferProperty (e : V ≃ W) (𝒢 : Set (SimpleGraph V)) : Set (SimpleGraph W) :=
  {H | H.comap e ∈ 𝒢}

variable {e : V ≃ W} {𝒢 : Set (SimpleGraph V)}

theorem mem_transferProperty {H : SimpleGraph W} : H ∈ transferProperty e 𝒢 ↔ H.comap e ∈ 𝒢 :=
  Iff.rfl

theorem map_mem_transferProperty_iff {G : SimpleGraph V} :
    G.map e.toEmbedding ∈ transferProperty e 𝒢 ↔ G ∈ 𝒢 := by
  rw [mem_transferProperty]
  exact iff_of_eq (congrArg (· ∈ 𝒢) (SimpleGraph.comap_map_eq e.toEmbedding G))

theorem comap_equiv_surjective (e : V ≃ W) :
    Function.Surjective fun H : SimpleGraph W => H.comap e :=
  fun G => ⟨G.map e.toEmbedding, SimpleGraph.comap_map_eq e.toEmbedding G⟩

/-- The transferred family of a graph property is a graph property. -/
theorem IsGraphProperty.transferProperty (h : IsGraphProperty 𝒢) :
    IsGraphProperty (transferProperty e 𝒢) := by
  rintro H H' ⟨f⟩ hH
  exact h ⟨((SimpleGraph.Iso.comap e H).trans f).trans (SimpleGraph.Iso.comap e H').symm⟩ hH

/-- For a graph property the transferred family does not depend on the bijection: it consists of the
graphs that are isomorphic to a graph in `𝒢`. -/
theorem IsGraphProperty.mem_transferProperty_iff (h : IsGraphProperty 𝒢) {H : SimpleGraph W} :
    H ∈ TopComb.transferProperty e 𝒢 ↔ ∃ G ∈ 𝒢, Nonempty (G ≃g H) := by
  constructor
  · exact fun hH => ⟨_, hH, ⟨SimpleGraph.Iso.comap e H⟩⟩
  · rintro ⟨G, hG, ⟨f⟩⟩
    exact h ⟨f.trans (SimpleGraph.Iso.comap e H).symm⟩ hG

theorem isLowerSet_transferProperty (h : IsLowerSet 𝒢) : IsLowerSet (transferProperty e 𝒢) :=
  fun _ _ hle hG => h (SimpleGraph.comap_monotone e.toEmbedding hle) hG

theorem transferProperty_nonempty_iff : (transferProperty e 𝒢).Nonempty ↔ 𝒢.Nonempty :=
  ⟨fun ⟨_, hH⟩ => ⟨_, hH⟩, fun ⟨_, hG⟩ => ⟨_, map_mem_transferProperty_iff.2 hG⟩⟩

theorem transferProperty_eq_univ_iff : transferProperty e 𝒢 = Set.univ ↔ 𝒢 = Set.univ := by
  rw [Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
  exact ((comap_equiv_surjective e).forall (p := (· ∈ 𝒢))).symm

/-- **Evasiveness does not depend on the names of the vertices.** -/
theorem isEvasiveGraphProperty_transferProperty_iff :
    IsEvasiveGraphProperty (transferProperty e 𝒢) ↔ IsEvasiveGraphProperty 𝒢 := by
  rw [IsEvasiveGraphProperty, IsEvasiveGraphProperty,
    ← isEvasiveProblem_preimage_iff (comap_equiv_surjective e),
    ← isEvasiveProblem_preimage_equiv_iff (potentialEdgeEquiv e)]
  refine iff_of_eq (congrArg₂ IsEvasiveProblem (funext fun H => ?_) rfl)
  exact (edgeOracle_comap e H).symm

/-- The complex of the transferred family is the complex of `𝒢` with renamed points. -/
theorem graphPropertyComplex_transferProperty [DecidableEq (PotentialEdge W)] (h : IsLowerSet 𝒢) :
    graphPropertyComplex (transferProperty e 𝒢) (isLowerSet_transferProperty h) =
      (graphPropertyComplex 𝒢 h).map (potentialEdgeEquiv e) := by
  have := Classical.decEq (PotentialEdge V)
  have key : ∀ S : Finset (PotentialEdge V), S.image (potentialEdgeEquiv e) ∈
      graphPropertyComplex (transferProperty e 𝒢) (isLowerSet_transferProperty h) ↔
        S ∈ graphPropertyComplex 𝒢 h := fun S => by
    rw [mem_graphPropertyComplex, mem_graphPropertyComplex, Finset.image_nonempty,
      Finset.coe_image, graphOfEdges_image, map_mem_transferProperty_iff]
  refine SetLike.ext fun T => ⟨fun hT => ?_, ?_⟩
  · have hT' : (T.image (potentialEdgeEquiv e).symm).image (potentialEdgeEquiv e) = T := by
      rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    exact ⟨_, (key _).1 (hT'.symm ▸ hT), hT'⟩
  · rintro ⟨S, hS, rfl⟩
    exact (key S).2 hS

end Equiv

/-! ### Groups that act on the vertices -/

section Action

variable {V : Type u} {G : Type v} [Group G] [MulAction G V]

/-- **The action on the potential edges**: `g • {x, y} = {g • x, g • y}`. -/
instance potentialEdgeMulAction : MulAction G (PotentialEdge V) where
  smul g := potentialEdgeEquiv (MulAction.toPerm g)
  one_smul x := Subtype.ext (by
    change Sym2.map (fun v => (1 : G) • v) x.1 = x.1
    simp only [one_smul, Sym2.map_id', id])
  mul_smul g h x := Subtype.ext (by
    change Sym2.map (fun v => (g * h) • v) x.1 = Sym2.map (g • ·) (Sym2.map (h • ·) x.1)
    rw [Sym2.map_map]
    exact congrArg (fun f => Sym2.map f x.1) (funext fun v => mul_smul g h v))

theorem smul_eq_potentialEdgeEquiv (g : G) (x : PotentialEdge V) :
    g • x = potentialEdgeEquiv (MulAction.toPerm g) x := rfl

theorem smul_potentialEdge (g : G) {x y : V} (h : x ≠ y) :
    g • potentialEdge h = potentialEdge ((MulAction.injective g).ne h) := rfl

/-- **Doubly transitive actions are transitive on the potential edges** (Kozlov, p. 229). -/
instance isPretransitive_potentialEdge [h : MulAction.IsMultiplyPretransitive G V 2] :
    MulAction.IsPretransitive G (PotentialEdge V) := by
  refine ⟨?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  induction x using Sym2.ind with | _ a b => ?_
  induction y using Sym2.ind with | _ c d => ?_
  obtain ⟨g, hc, hd⟩ := MulAction.is_two_pretransitive_iff.1 h (by simpa using hx : a ≠ b)
    (by simpa using hy : c ≠ d)
  exact ⟨g, Subtype.ext (congrArg₂ (fun x y => s(x, y)) hc hd)⟩

variable {𝒢 : Set (SimpleGraph V)}

/-- **The complex of an invariant family of graphs is invariant**: if a group acts on the vertices
and maps the graphs in `𝒢` to graphs in `𝒢`, then it acts by simplicial maps on the complex. -/
theorem isInvariant_graphPropertyComplex (h : IsLowerSet 𝒢)
    (hinv : ∀ g : G, ∀ Γ ∈ 𝒢, Γ.map (MulAction.toPerm g : Equiv.Perm V).toEmbedding ∈ 𝒢) :
    IsInvariant (graphPropertyComplex 𝒢 h) G := by
  refine ⟨fun g S hS => ⟨hS.1.map, ?_⟩⟩
  rw [Finset.coe_map]
  have := hinv g _ hS.2
  rwa [← graphOfEdges_image] at this

/-- The complex of a monotone graph property is invariant under every group that acts on the
vertices. -/
theorem IsGraphProperty.isInvariant_graphPropertyComplex (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) : IsInvariant (graphPropertyComplex 𝒢 h) G :=
  TopComb.isInvariant_graphPropertyComplex h fun g =>
    isGraphProperty_iff_perm.1 h𝒢 (MulAction.toPerm g)

end Action

end TopComb
