module

public import TopComb.Nerve.ContractibleUnions
public import TopComb.Nerve.FiberLemma
public import TopComb.StarClusters.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual

/-!
# Suspensions of graphs and independence complexes

The suspension `S(G, H)` of a graph `G` over a subgraph `H` is obtained from `G` as follows: the
edges of `H` are removed, a vertex `v` and a vertex `v_M` for each maximal independent set `M` of
`H` are added, `v` is joined to all the vertices `v_M`, and `v_M` is joined to the vertices of `H`
outside `M` (`TopComb.graphSuspension`). Its independence complex is homotopy equivalent to the
suspension of the independence complex of `G`
(`TopComb.nonempty_homotopyEquiv_graphSuspension`, J. A. Barmak). The statement is proved for the
more general graphs `TopComb.starExtension`. Consequences:

* `TopComb.nonempty_homotopyEquiv_subdivideFour`: the replacement of an edge by a path with four
  edges suspends the independence complex (P. Csorba);
* `TopComb.exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three`: for every finite complex
  there is a graph with maximum degree at most `3` whose independence complex is homotopy
  equivalent to an iterated suspension of the complex (J. A. Barmak).

The subdivision of all edges of a graph corresponds to the suspension of the Alexander dual
(`TopComb.nonempty_homotopyEquiv_edgeSubdivision`, P. Csorba).

## References

* J. A. Barmak, *Star clusters in independence complexes of graphs*, arXiv:1007.0418, Sections 4
  and 7.
* P. Csorba, *Subdivision yields Alexander duality on independence complexes*.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike (Face)
open scoped ContinuousMap

namespace TopComb

universe u

variable {V : Type u}

/-! ### Extensions by a star -/

/-- The graph that consists of a graph `G₀`, a star with center `none` and leaves `some j`, and the
edges between the leaf `some j` and the vertices in `D j`. -/
def starExtension (G₀ : SimpleGraph V) {J : Type u} (D : J → Set V) :
    SimpleGraph (V ⊕ Option J) where
  Adj
    | .inl x, .inl y => G₀.Adj x y
    | .inl x, .inr (some j) => x ∈ D j
    | .inr (some j), .inl x => x ∈ D j
    | .inr none, .inr (some _) => True
    | .inr (some _), .inr none => True
    | _, _ => False
  symm := ⟨by
    rintro (x | _ | i) (y | _ | j) h
    · exact G₀.symm.symm _ _ h
    all_goals exact h⟩
  loopless := ⟨by
    rintro (x | _ | i) h
    · exact G₀.irrefl h
    all_goals exact h⟩

/-- Let `G` be a graph such that a finite set is independent in `G` if and only if it is independent
in `G₀` and disjoint from some `D j`. Then the independence complex of the extension of `G₀` by the
star is homotopy equivalent to the suspension of the independence complex of `G`. -/
theorem nonempty_homotopyEquiv_starExtension {G G₀ : SimpleGraph V} {J : Type u} [Finite J]
    [Nonempty J] {D : J → Set V} (h : ∀ σ : Finset V, σ ∈ indepComplex G.Adj ↔
      σ ∈ indepComplex G₀.Adj ∧ ∃ j, ∀ x ∈ σ, x ∉ D j) :
    Nonempty (Poly (indepComplex (starExtension G₀ D).Adj) ≃ₕ
      Poly (suspension (indepComplex G.Adj))) := by
  classical
  have := Fintype.ofFinite J
  let S := starExtension G₀ D
  let v : V ⊕ Option J := .inr none
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hN : ∀ y, S.Adj v y ↔ ∃ j, y = .inr (some j) := by
    rintro (x | _ | j)
    · exact ⟨False.elim, by rintro ⟨j, hj⟩; simp at hj⟩
    · exact ⟨False.elim, by rintro ⟨j, hj⟩; simp at hj⟩
    · exact ⟨fun _ => ⟨j, rfl⟩, fun _ => trivial⟩
  have : Fintype (S.neighborSet v) :=
    ((Set.finite_range fun j : J => (.inr (some j) : V ⊕ Option J)).subset
      fun y hy => ((hN y).mp hy).imp fun j hj => hj.symm).fintype
  obtain ⟨-, ⟨e₁⟩⟩ := nonempty_homotopyEquiv_suspension_neighborFinset (G := S) (v := v)
    ⟨_, (hN _).mpr ⟨j₀, rfl⟩⟩ fun a b ha hb hab => by
      obtain ⟨i, rfl⟩ := (hN a).mp ha
      obtain ⟨j, rfl⟩ := (hN b).mp hb
      exact hab
  have hinf : (indepComplex S.Adj).closedStar {v} ⊓
      starCluster (indepComplex S.Adj) (S.neighborFinset v) =
        (indepComplex G.Adj).map Function.Embedding.inl := by
    refine SetLike.ext fun τ => ?_
    change τ ∈ (indepComplex S.Adj).closedStar {v} ∧
      τ ∈ starCluster (indepComplex S.Adj) (S.neighborFinset v) ↔ _
    rw [mem_map_iff, mem_starCluster_iff, mem_closedStar_singleton_iff]
    constructor
    · rintro ⟨⟨hne, hv⟩, -, w, hw, hwτ⟩
      obtain ⟨j, rfl⟩ := (hN w).mp ((S.mem_neighborFinset v w).mp hw)
      have hsub : ∀ x ∈ τ, ∃ a, Sum.inl a = x := by
        rintro (x | _ | i) hx
        · exact ⟨x, rfl⟩
        · exact (hwτ.2 _ (mem_insert_of_mem hx) _ (mem_insert_self _ _) trivial).elim
        · exact (hv.2 _ (mem_insert_of_mem hx) _ (mem_insert_self _ _) trivial).elim
      have hτ : τ ⊆ (τ.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl := fun x hx => by
        obtain ⟨a, rfl⟩ := hsub x hx
        exact mem_image_of_mem _ (mem_preimage.mpr hx)
      refine ⟨τ.preimage Sum.inl Sum.inl_injective.injOn, (h _).mpr ⟨⟨?_, ?_⟩, j, ?_⟩,
        (image_subset_iff.mpr fun x hx => mem_preimage.mp hx).antisymm hτ⟩
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨a, rfl⟩ := hsub x hx
        exact ⟨a, mem_preimage.mpr hx⟩
      · intro a ha b hb
        exact hv.2 _ (mem_insert_of_mem (mem_preimage.mp ha)) _
          (mem_insert_of_mem (mem_preimage.mp hb))
      · intro x hx
        exact hwτ.2 _ (mem_insert_of_mem (mem_preimage.mp hx)) _ (mem_insert_self _ _)
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hσ₀, j, hj⟩ := (h σ).mp hσ
      have hne : (σ.image (Sum.inl : V → V ⊕ Option J)).Nonempty := hσ₀.1.image _
      have hmem : σ.image (Sum.inl : V → V ⊕ Option J) ∈ indepComplex S.Adj := by
        refine ⟨hne, ?_⟩
        intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        exact hσ₀.2 x hx y hy
      refine ⟨⟨hne, (insert_mem_indepComplex_iff hne).mpr ⟨hmem, fun w hw => ?_⟩⟩, hne,
        .inr (some j), (S.mem_neighborFinset _ _).mpr trivial,
        (insert_mem_indepComplex_iff hne).mpr ⟨hmem, fun w hw => ?_⟩⟩
      · obtain ⟨x, -, rfl⟩ := mem_image.mp hw
        exact id
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
        exact hj x hx
  rw [hinf] at e₁
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv
    (polyRelabelHomeomorph (indepComplex G.Adj) Function.Embedding.inl
      (K := (⊤ : AbstractSimplicialComplex V))
      (L := (⊤ : AbstractSimplicialComplex (V ⊕ Option J)))
      (PreAbstractSimplicialComplex.le_top _)
      (PreAbstractSimplicialComplex.le_top _)).toHomotopyEquiv
  exact ⟨e₁.trans e₂.symm⟩

/-! ### The suspension over a subgraph -/

variable {G : SimpleGraph V}

/-- The set `M` of vertices of the subgraph `H` contains no edge of `H`. -/
def IsSubgraphIndep (H : G.Subgraph) (M : Set V) : Prop :=
  M ⊆ H.verts ∧ ∀ x ∈ M, ∀ y ∈ M, ¬ H.Adj x y

/-- **Definition 7.1 of arXiv:1007.0418** (J. A. Barmak). The suspension `S(G, H)` of `G` over the
subgraph `H`: the vertices are those of `G`, a vertex `v` and a vertex `v_M` for each maximal
independent set `M` of `H`; the edges are the edges of `G` that are not edges of `H`, the pairs
`v v_M`, and the pairs `w v_M` with `w` a vertex of `H` outside `M`. -/
def graphSuspension (H : G.Subgraph) :
    SimpleGraph (V ⊕ Option {M : Set V // Maximal (IsSubgraphIndep H) M}) :=
  starExtension (G.deleteEdges H.edgeSet) fun M => H.verts \ M.1

/-- **Proposition 7.2 of arXiv:1007.0418** (J. A. Barmak). The independence complex of the
suspension of a finite graph `G` over a subgraph is homotopy equivalent to the suspension of the
independence complex of `G`. -/
theorem nonempty_homotopyEquiv_graphSuspension [Finite V] (H : G.Subgraph) :
    Nonempty (Poly (indepComplex (graphSuspension H).Adj) ≃ₕ
      Poly (suspension (indepComplex G.Adj))) := by
  have hmax : ∀ M, IsSubgraphIndep H M → ∃ M', M ⊆ M' ∧ Maximal (IsSubgraphIndep H) M' :=
    fun M hM => (Set.toFinite {M | IsSubgraphIndep H M}).exists_le_maximal hM
  have : Nonempty {M : Set V // Maximal (IsSubgraphIndep H) M} := by
    obtain ⟨M, -, hM⟩ := hmax ∅ ⟨Set.empty_subset _, by simp⟩
    exact ⟨⟨M, hM⟩⟩
  refine nonempty_homotopyEquiv_starExtension fun σ => ⟨fun hσ => ?_, fun ⟨hσ, M, hM⟩ => ?_⟩
  · refine ⟨⟨hσ.1, fun x hx y hy h => hσ.2 x hx y hy (G.deleteEdges_le _ h)⟩, ?_⟩
    obtain ⟨M, hσM, hM⟩ := hmax (↑σ ∩ H.verts) ⟨Set.inter_subset_right,
      fun x hx y hy h => hσ.2 x hx.1 y hy.1 h.adj_sub⟩
    exact ⟨⟨M, hM⟩, fun x hx h => h.2 (hσM ⟨hx, h.1⟩)⟩
  · refine ⟨hσ.1, fun x hx y hy h => ?_⟩
    by_cases hH : H.Adj x y
    · exact M.2.prop.2 x (not_not.mp fun h' => hM x hx ⟨hH.fst_mem, h'⟩) y
        (not_not.mp fun h' => hM y hy ⟨hH.snd_mem, h'⟩) hH
    · exact hσ.2 x hx y hy ((G.deleteEdges_adj).mpr ⟨h, fun h' => hH (H.mem_edgeSet.mp h')⟩)

/-! ### The subdivision of an edge into four parts -/

/-- The graph obtained from `G` by the replacement of the edge `ab` by a path with four edges
`a, some true, none, some false, b`. -/
def subdivideFour (G : SimpleGraph V) (a b : V) : SimpleGraph (V ⊕ Option (ULift.{u} Bool)) :=
  starExtension (G.deleteEdges {s(a, b)}) fun j => {bif j.down then a else b}

/-- **Proposition 4.9 of arXiv:1007.0418** (P. Csorba). If an edge of a graph `G` is subdivided into
four parts, then the independence complex of the resulting graph is homotopy equivalent to the
suspension of the independence complex of `G`. -/
theorem nonempty_homotopyEquiv_subdivideFour {a b : V} (hab : G.Adj a b) :
    Nonempty (Poly (indepComplex (subdivideFour G a b).Adj) ≃ₕ
      Poly (suspension (indepComplex G.Adj))) := by
  refine nonempty_homotopyEquiv_starExtension fun σ => ⟨fun hσ => ?_, fun ⟨hσ, ⟨j⟩, hj⟩ => ?_⟩
  · refine ⟨⟨hσ.1, fun x hx y hy h => hσ.2 x hx y hy (G.deleteEdges_le _ h)⟩, ?_⟩
    by_cases ha : a ∈ σ
    · exact ⟨⟨false⟩, fun x hx h => hσ.2 a ha x hx (Set.mem_singleton_iff.mp h ▸ hab)⟩
    · refine ⟨⟨true⟩, fun x hx h => ha ?_⟩
      have h' : x = a := h
      rwa [h'] at hx
  · refine ⟨hσ.1, fun x hx y hy h => hσ.2 x hx y hy (G.deleteEdges_adj.mpr ⟨h, fun h' => ?_⟩)⟩
    rcases j with _ | _
    · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h') with ⟨-, h⟩ | ⟨h, -⟩
      · exact hj y hy h
      · exact hj x hx h
    · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h') with ⟨h, -⟩ | ⟨-, h⟩
      · exact hj x hx h
      · exact hj y hy h

/-! ### The subdivision of all edges -/

/-- The graph obtained from `G` by the insertion of one vertex on each edge. -/
def edgeSubdivision (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  relationGraph fun x e => x ∈ (e : Sym2 V)

/-- **Theorem 4.8 of arXiv:1007.0418** (P. Csorba). Let `G` be a finite graph with at least one
edge. The independence complex of the graph that is obtained by the subdivision of each edge is
homotopy equivalent to the suspension of the Alexander dual of the independence complex of `G`. -/
theorem nonempty_homotopyEquiv_edgeSubdivision [Finite V] (hG : G ≠ ⊥) :
    Nonempty (Poly (indepComplex (edgeSubdivision G).Adj) ≃ₕ
      Poly (suspension (indepComplex G.Adj).alexanderDual)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
    by_contra! h
    exact hG (by ext a b; simpa using h a b)
  have : Nonempty V := ⟨a⟩
  have : Nonempty G.edgeSet := ⟨⟨s(a, b), hab⟩⟩
  refine nonempty_homotopyEquiv_relationGraph _ fun σ => ?_
  rw [mem_alexanderDual_iff, ← coe_compl, coe_mem_faceIdeal_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · push Not at h
    by_contra! hcon
    refine h.2 ⟨h.1, fun x hx y hy hxy => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hcon ⟨s(x, y), hxy⟩
    rcases Sym2.mem_iff.mp hz' with rfl | rfl
    · exact mem_compl.mp hx hz
    · exact mem_compl.mp hy hz
  · rintro ⟨⟨e, he⟩, hσ⟩ h
    induction e with
    | h x y =>
      have hx : x ∈ σᶜ := mem_compl.mpr fun h => hσ x h (Sym2.mem_mk_left x y)
      have hy : y ∈ σᶜ := mem_compl.mpr fun h => hσ y h (Sym2.mem_mk_right x y)
      rcases h with h | h
      · exact notMem_empty x (h ▸ hx)
      · exact h.2 x hx y hy he

/-! ### Graphs of maximum degree at most three -/

/-- The extension of the graph without the edges `w a` and `w b` by a star with two leaves, one of
which is joined to `a` and `b` and the other one to `w`. -/
private def split (G : SimpleGraph V) (w a b : V) : SimpleGraph (V ⊕ Option (ULift.{u} Bool)) :=
  starExtension (G.deleteEdges {s(w, a), s(w, b)}) fun j => bif j.down then {a, b} else {w}

private theorem nonempty_homotopyEquiv_split {w a b : V} (ha : G.Adj w a) (hb : G.Adj w b) :
    Nonempty (Poly (indepComplex (split G w a b).Adj) ≃ₕ
      Poly (suspension (indepComplex G.Adj))) := by
  refine nonempty_homotopyEquiv_starExtension fun σ => ⟨fun hσ => ?_, fun ⟨hσ, ⟨j⟩, hj⟩ => ?_⟩
  · refine ⟨⟨hσ.1, fun x hx y hy h => hσ.2 x hx y hy (G.deleteEdges_le _ h)⟩, ?_⟩
    by_cases hw : w ∈ σ
    · refine ⟨⟨true⟩, fun x hx h => ?_⟩
      rcases h with rfl | rfl
      · exact hσ.2 w hw x hx ha
      · exact hσ.2 w hw x hx hb
    · exact ⟨⟨false⟩, fun x hx h => hw (Set.mem_singleton_iff.mp h ▸ hx)⟩
  · refine ⟨hσ.1, fun x hx y hy h => hσ.2 x hx y hy (G.deleteEdges_adj.mpr ⟨h, fun h' => ?_⟩)⟩
    have h₁ : (x = w ∧ (y = a ∨ y = b)) ∨ (y = w ∧ (x = a ∨ x = b)) := by
      rcases h' with h' | h' <;> rcases Sym2.eq_iff.mp h' with h | h <;> tauto
    rcases j with _ | _
    · rcases h₁ with h | h
      · exact hj x hx h.1
      · exact hj y hy h.1
    · rcases h₁ with h | h
      · exact hj y hy h.2
      · exact hj x hx h.2

/-- The degree of a vertex if it is greater than `3`, and otherwise `0`. -/
private def excess (n : ℕ) : ℕ := if 3 < n then n else 0

private theorem excess_mono {m n : ℕ} (h : m ≤ n) : excess m ≤ excess n := by
  unfold excess
  split_ifs <;> omega

private theorem excess_eq_zero {n : ℕ} (h : n ≤ 3) : excess n = 0 := ite_eq_right (by omega)

private theorem ncard_inl_le [Finite V] {G₀ : SimpleGraph V} {J : Type u} [Finite J]
    (D : J → Set V) (x : V) : ((starExtension G₀ D).neighborSet (.inl x)).ncard ≤
      (G₀.neighborSet x).ncard + {j | x ∈ D j}.ncard := by
  have h : (starExtension G₀ D).neighborSet (.inl x) ⊆
      Sum.inl '' G₀.neighborSet x ∪ (fun j => Sum.inr (some j)) '' {j | x ∈ D j} := by
    rintro (y | _ | j) hy
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact hy.elim
    · exact Or.inr ⟨j, hy, rfl⟩
  exact (Set.ncard_le_ncard h).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_image_le) (Set.ncard_image_le)))

private theorem ncard_split_inr [Finite V] (G : SimpleGraph V) (w a b : V)
    (o : Option (ULift.{u} Bool)) : ((split G w a b).neighborSet (.inr o)).ncard ≤ 3 := by
  have h : ∃ p q r, (split G w a b).neighborSet (.inr o) ⊆ {p, q, r} := by
    rcases o with _ | ⟨_ | _⟩
    · refine ⟨.inr (some ⟨true⟩), .inr (some ⟨false⟩), .inr none, ?_⟩
      rintro (y | _ | ⟨_ | _⟩) hy
      · exact hy.elim
      all_goals simp
    · refine ⟨.inl w, .inr none, .inr none, ?_⟩
      rintro (y | _ | j) hy
      · have : y = w := hy
        simp [this]
      · simp
      · exact hy.elim
    · refine ⟨.inl a, .inl b, .inr none, ?_⟩
      rintro (y | _ | j) hy
      · have : y = a ∨ y = b := hy
        simpa using this
      · simp
      · exact hy.elim
  obtain ⟨p, q, r, h⟩ := h
  classical
  refine (Set.ncard_le_ncard h).trans ?_
  rw [← coe_singleton, ← coe_insert, ← coe_insert, Set.ncard_coe_finset]
  exact card_le_three

private theorem ncard_split_inl [Finite V] {w a b : V} (ha : G.Adj w a) (hb : G.Adj w b)
    (hab : a ≠ b) (x : V) : ((split G w a b).neighborSet (.inl x)).ncard ≤
      (G.neighborSet x).ncard ∧ ((split G w a b).neighborSet (.inl w)).ncard <
      (G.neighborSet w).ncard := by
  have hle : ∀ y z, ((G.deleteEdges {s(w, a), s(w, b)}).neighborSet y) ⊆ G.neighborSet z →
      ((G.deleteEdges {s(w, a), s(w, b)}).neighborSet y).ncard ≤ (G.neighborSet z).ncard :=
    fun y z h => Set.ncard_le_ncard h
  have hdel : ∀ y z, (G.deleteEdges {s(w, a), s(w, b)}).Adj y z →
      G.Adj y z ∧ s(y, z) ≠ s(w, a) ∧ s(y, z) ≠ s(w, b) := fun y z h => by
    simpa using G.deleteEdges_adj.mp h
  have hw : ((split G w a b).neighborSet (.inl w)).ncard < (G.neighborSet w).ncard := by
    refine (ncard_inl_le _ w).trans_lt ?_
    have h₁ : (G.deleteEdges {s(w, a), s(w, b)}).neighborSet w ⊆ G.neighborSet w \ {a, b} :=
      fun y hy => ⟨(hdel w y hy).1, by
        rintro (rfl | rfl)
        · exact (hdel w y hy).2.1 rfl
        · exact (hdel w y hy).2.2 rfl⟩
    have h₂ := Set.ncard_le_ncard h₁
    have h₃ := Set.ncard_sdiff_add_ncard_of_subset (s := {a, b}) (t := G.neighborSet w)
      (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
    rw [Set.ncard_pair hab] at h₃
    have h₄ : {j : ULift.{u} Bool | w ∈ (bif j.down then {a, b} else {w} : Set V)} ⊆
        {⟨false⟩} := by
      rintro ⟨_ | _⟩ hj
      · rfl
      · rcases hj with h | h
        · exact (ha.ne h).elim
        · exact (hb.ne h).elim
    have h₅ := Set.ncard_le_ncard h₄
    rw [Set.ncard_singleton] at h₅
    omega
  refine ⟨?_, hw⟩
  by_cases hxw : x = w
  · subst hxw
    exact hw.le
  refine (ncard_inl_le _ x).trans ?_
  by_cases hx : x = a ∨ x = b
  · have hxw' : G.Adj x w := by rcases hx with rfl | rfl <;> [exact ha.symm; exact hb.symm]
    have h₁ : (G.deleteEdges {s(w, a), s(w, b)}).neighborSet x ⊆ G.neighborSet x \ {w} :=
      fun y hy => ⟨(hdel x y hy).1, by
        rintro rfl
        rcases hx with rfl | rfl
        · exact (hdel x y hy).2.1 Sym2.eq_swap
        · exact (hdel x y hy).2.2 Sym2.eq_swap⟩
    have h₂ := Set.ncard_le_ncard h₁
    have h₃ := Set.ncard_sdiff_add_ncard_of_subset (s := {w}) (t := G.neighborSet x)
      (Set.singleton_subset_iff.mpr hxw')
    rw [Set.ncard_singleton] at h₃
    have h₄ : {j : ULift.{u} Bool | x ∈ (bif j.down then {a, b} else {w} : Set V)} ⊆
        {⟨true⟩} := by
      rintro ⟨_ | _⟩ hj
      · exact (hxw hj).elim
      · rfl
    have h₅ := Set.ncard_le_ncard h₄
    rw [Set.ncard_singleton] at h₅
    omega
  · have h₁ := hle x x fun y hy => (hdel x y hy).1
    have h₄ : {j : ULift.{u} Bool | x ∈ (bif j.down then {a, b} else {w} : Set V)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro ⟨_ | _⟩ hj
      · exact hxw hj
      · exact hx hj
    rw [h₄, Set.ncard_empty]
    exact h₁

private theorem exists_iterSuspension_of_sum_le (n : ℕ) : ∀ (W : Type u) (_ : Fintype W)
    (G : SimpleGraph W), ∑ x, excess (G.neighborSet x).ncard ≤ n →
      ∃ (W' : Type u) (_ : Fintype W') (G' : SimpleGraph W') (r : ℕ),
        (∀ x, (G'.neighborSet x).ncard ≤ 3) ∧ Nonempty (Poly (indepComplex G'.Adj) ≃ₕ
          Poly (iterSuspension (indepComplex G.Adj) r)) := by
  classical
  induction n with
  | zero =>
    intro W _ G h
    refine ⟨W, inferInstance, G, 0, fun x => ?_, ⟨.refl _⟩⟩
    by_contra hx
    have h₁ := (sum_eq_zero_iff.mp (Nat.le_zero.mp h)) x (mem_univ x)
    rw [excess, ite_eq_left (by omega)] at h₁
    omega
  | succ n ih =>
    intro W _ G h
    by_cases hG : ∀ x, (G.neighborSet x).ncard ≤ 3
    · exact ⟨W, inferInstance, G, 0, hG, ⟨.refl _⟩⟩
    push Not at hG
    obtain ⟨w, hw⟩ := hG
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard).mp (show 1 < (G.neighborSet w).ncard by omega)
    have hlt : ∑ x, excess ((split G w a b).neighborSet x).ncard <
        ∑ x, excess (G.neighborSet x).ncard := by
      rw [Fintype.sum_sum_type, sum_eq_zero fun o _ => excess_eq_zero (ncard_split_inr G w a b o),
        add_zero]
      refine sum_lt_sum (fun x _ => excess_mono (ncard_split_inl ha hb hab x).1)
        ⟨w, mem_univ w, ?_⟩
      have h₁ := (ncard_split_inl ha hb hab w).2
      unfold excess
      split_ifs <;> omega
    obtain ⟨W', h₁, G', r, hG', ⟨e⟩⟩ := ih _ inferInstance (split G w a b) (by omega)
    obtain ⟨e₁⟩ := nonempty_homotopyEquiv_split ha hb
    obtain ⟨e₂⟩ := nonempty_homotopyEquiv_iterSuspension e₁ r
    obtain ⟨e₃⟩ := nonempty_homotopyEquiv_iterSuspension_add (indepComplex G.Adj) 1 r
    exact ⟨W', h₁, G', 1 + r, hG', ⟨e.trans (e₂.trans e₃)⟩⟩

/-- Every finite complex is homotopy equivalent (indeed homeomorphic) to the independence complex of
a finite graph: the vertices are the faces, and two faces are adjacent if none of them contains the
other one. -/
theorem exists_homotopyEquiv_indepComplex [Finite V] (K : PreAbstractSimplicialComplex V) :
    ∃ (W : Type u) (_ : Fintype W) (G : SimpleGraph W),
      Nonempty (Poly (indepComplex G.Adj) ≃ₕ Poly K) := by
  classical
  have : Finite (Face K) := Finite.of_injective (fun σ : Face K => σ.1) Subtype.val_injective
  let G : SimpleGraph (Face K) :=
    { Adj := fun σ τ => ¬ σ ≤ τ ∧ ¬ τ ≤ σ
      symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
      loopless := ⟨fun _ h => h.1 le_rfl⟩ }
  have hG : indepComplex G.Adj = (orderComplex (Face K)).toPreAbstractSimplicialComplex := by
    refine SetLike.ext fun σ => ?_
    refine Iff.trans ?_ mem_orderComplex_iff.symm
    refine and_congr_right fun _ => ⟨fun h x hx y hy _ => ?_, fun h x hx y hy hxy => ?_⟩
    · by_contra! hcon
      exact h x hx y hy hcon
    · rcases h.total hx hy with h | h
      · exact hxy.1 h
      · exact hxy.2 h
  refine ⟨Face K, Fintype.ofFinite _, G, ⟨?_⟩⟩
  rw [hG]
  exact ((realizationHomeomorph _).symm.trans (orderComplexFaceHomeomorph K)).toHomotopyEquiv

/-- **Theorem 7.5 of arXiv:1007.0418** (J. A. Barmak). For every finite complex `K` there is a
finite graph with maximum degree at most `3` whose independence complex is homotopy equivalent to an
iterated suspension of `K`. -/
theorem exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three [Finite V]
    (K : PreAbstractSimplicialComplex V) : ∃ (W : Type u) (_ : Fintype W) (G : SimpleGraph W)
      (_ : DecidableRel G.Adj) (r : ℕ), G.maxDegree ≤ 3 ∧
        Nonempty (Poly (indepComplex G.Adj) ≃ₕ Poly (iterSuspension K r)) := by
  classical
  obtain ⟨W, h₁, G, ⟨e⟩⟩ := exists_homotopyEquiv_indepComplex K
  obtain ⟨W', h₂, G', r, hG', ⟨e'⟩⟩ := exists_iterSuspension_of_sum_le _ W h₁ G le_rfl
  obtain ⟨e''⟩ := nonempty_homotopyEquiv_iterSuspension e r
  refine ⟨W', h₂, G', inferInstance, r, G'.maxDegree_le_of_forall_degree_le 3 fun x => ?_,
    ⟨e'.trans e''⟩⟩
  rw [← G'.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hG' x

end TopComb
