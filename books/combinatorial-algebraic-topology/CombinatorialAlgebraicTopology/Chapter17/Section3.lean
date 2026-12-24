module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TopComb.Hom.NeighborhoodInvolution
public import TopComb.Index.GIndexIntUnits
public import TopComb.Index.Relations
public import TopComb.Kneser.HypergraphChromatic
public import TopComb.Kneser.VertexCritical
public import TopComb.Nerve.NeighborhoodComplex

/-!
# Chapter 17, Section 3: The Kneser conjecture and the Lovász test

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 17.3, pp. 301–307: Items 17.21–17.27 and
17.30–17.34. Items 17.28 and 17.29 are in `Chapter17/Section3Kneser.lean`.

In Items 17.22–17.25 a graph is given by a symmetric relation `r` on a finite set, so that loops are
allowed. The neighbourhood complex is `relNeighborhoodPre r`, its barycentric subdivision
`neighborhoodSubdivision r`, the map `N` on the faces is `commonNeighborsFace r`, the simplicial map
`Δ(N)` is `commonNeighborsMap r`, and the image of `Δ(N)` in the realization is
`commonNeighborsImage r`, with the action of `ℤˣ` in which `-1` acts by `Δ(N)`. For a simple graph
`G` the complex is `neighborhoodPre G`. The set `[n]` is `Fin n`, the numbers `0, …, n - 1`.
-/

@[expose] public section

open SimpleGraph hiding commonNeighbors mem_commonNeighbors
open TopComb AbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace CombinatorialAlgebraicTopology

/-- **Theorem 17.21** (Kneser–Lovász, p. 302). `χ(KG_{n,k}) = n - 2k + 2` for `k ≥ 1` and
`n ≥ 2k`. -/
theorem theorem_17_21 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph (Fin n) k).chromaticNumber = (n - 2 * k + 2 : ℕ) :=
  chromaticNumber_kneserGraph_fin hk hn

/-! ### The common-neighbour map -/

section Neighborhood

variable {V : Type*} [Fintype V] {r : V → V → Prop} [DecidableRel r] [Std.Symm r]

/-- The text before **Example 17.22** (p. 302): `N` maps simplices of `N(G)` to simplices and
reverses inclusion. -/
theorem neighbors_antitone :
    (∀ A ∈ relNeighborhoodPre r, commonNeighbors r A ∈ relNeighborhoodPre r) ∧
      ∀ A B : Finset V, A ⊆ B → commonNeighbors r B ⊆ commonNeighbors r A :=
  ⟨fun _ => commonNeighbors_mem, fun _ _ => commonNeighbors_anti⟩

variable [DecidableEq V]

/-- **Proposition 17.23** (p. 302). `Δ(N)³ = Δ(N)`, as simplicial maps; and the map `Δ(N)` of the
realization restricts to an involution of its image. -/
theorem proposition_17_23 :
    (commonNeighborsMap r).comp ((commonNeighborsMap r).comp (commonNeighborsMap r)) =
      commonNeighborsMap r ∧
    ∀ x ∈ commonNeighborsImage r, (commonNeighborsMap r).realizationMap x ∈
        commonNeighborsImage r ∧
      (commonNeighborsMap r).realizationMap ((commonNeighborsMap r).realizationMap x) = x :=
  ⟨commonNeighborsMap_comp_comp r, by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, realizationMap_commonNeighborsMap_cube r x⟩⟩

/-- **Proposition 17.25** (p. 303). The action of `ℤ₂` on `Im(Δ(N))` induced by `Δ(N)` is free if
and only if `G` has no loops. -/
theorem proposition_17_25 :
    IsFreeAction ℤˣ (commonNeighborsImage r) ↔ ∀ v, ¬ r v v :=
  isFreeAction_commonNeighborsImage_iff

end Neighborhood

/-! ### Example 17.22 (1): complete graphs -/

/-- The faces of `N(K_n)` are the nonempty proper subsets of `[n]`: the complex is the boundary of
the simplex. -/
theorem mem_neighborhood_complete {n : ℕ} {A : Finset (Fin n)} :
    A ∈ relNeighborhoodPre (completeGraph (Fin n)).Adj ↔ A.Nonempty ∧ A ≠ Finset.univ := by
  rw [mem_relNeighborhoodPre, Ne, Finset.eq_univ_iff_forall, not_forall]
  exact and_congr_right fun _ => exists_congr fun w =>
    ⟨fun h hw => (h w hw).ne rfl, fun h a ha e => h (e ▸ ha)⟩

/-- **Example 17.22** (1) (p. 302), for `G = K_n`: `N(G)` is the boundary of the simplex with `n`
vertices, `N(A)` is the complement of `A`, and `Δ(N)` is an involution of the whole realization of
the barycentric subdivision, without fixed points. -/
theorem example_17_22_complete (n : ℕ) :
    (∀ A, A ∈ relNeighborhoodPre (completeGraph (Fin n)).Adj ↔ A.Nonempty ∧ A ≠ Finset.univ) ∧
    (∀ A : Finset (Fin n), commonNeighbors (completeGraph (Fin n)).Adj A = Aᶜ) ∧
    ∀ x, (commonNeighborsMap (completeGraph (Fin n)).Adj).realizationMap
        ((commonNeighborsMap (completeGraph (Fin n)).Adj).realizationMap x) = x ∧
      (commonNeighborsMap (completeGraph (Fin n)).Adj).realizationMap x ≠ x := by
  have hN (A : Finset (Fin n)) : commonNeighbors (completeGraph (Fin n)).Adj A = Aᶜ := by
    ext w
    rw [mem_commonNeighbors, Finset.mem_compl]
    exact ⟨fun h hw => (h w hw).ne rfl, fun h a ha e => h (e ▸ ha)⟩
  refine ⟨fun _ => mem_neighborhood_complete, hN, fun x => ⟨Subtype.ext ?_, fun hx => ?_⟩⟩
  · have h2 : (commonNeighborsMap (completeGraph (Fin n)).Adj ∘
        commonNeighborsMap (completeGraph (Fin n)).Adj) = id := by
      funext A
      refine Subtype.ext ?_
      change commonNeighbors _ (commonNeighbors _ A.1) = A.1
      rw [hN, hN, compl_compl]
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp, h2, Finsupp.mapDomain_id]
  · obtain ⟨v, hv⟩ := exists_loop_of_realizationMap_eq hx
    exact hv.ne rfl

/-- **Example 17.22** (1) (p. 302): `Δ(N)` is an antipodal map for `G = K_n`. The affine extension
`j` of `A ↦ 1_A - |A| / n`, from the subdivided boundary of the simplex to the hyperplane of
coordinate sum `0` in `ℝ^n`, satisfies `j(Δ(N)(x)) = -j(x)`. -/
theorem example_17_22_antipodal {n : ℕ}
    (x : (neighborhoodSubdivision (completeGraph (Fin n)).Adj).Realization) (v : Fin n) :
    (((commonNeighborsMap (completeGraph (Fin n)).Adj).realizationMap x).1.sum fun A t =>
        t * ((if v ∈ A.1 then 1 else 0) - (A.1.card : ℝ) / n)) =
      -(x.1.sum fun A t => t * ((if v ∈ A.1 then 1 else 0) - (A.1.card : ℝ) / n)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos v).ne'
  rw [SimplicialMap.realizationMap_val, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hA : (commonNeighborsMap (completeGraph (Fin n)).Adj A).1 = A.1ᶜ :=
    (example_17_22_complete n).2.1 A.1
  have hc : ((A.1ᶜ).card : ℝ) = n - A.1.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using A.1.card_le_univ)]
  rw [hA, hc, sub_div, div_self hn]
  by_cases hv : v ∈ A.1
  · simp only [Finset.mem_compl, hv, not_true_eq_false, ite_true, ite_false]
    ring
  · simp only [Finset.mem_compl, hv, not_false_eq_true, ite_true, ite_false]
    ring

/-- The faces of `N(K_3)` in the cyclic order of the hexagon. -/
def hexagonFace (i : Fin 6) : Face (relNeighborhoodPre (completeGraph (Fin 3)).Adj) :=
  ⟨(![{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}] : Fin 6 → Finset (Fin 3)) i,
    mem_neighborhood_complete.2 (by revert i; decide)⟩

/-- **Example 17.22** (1) (p. 302), for `G = K_3`: the barycentric subdivision of `N(K_3)` is a
hexagon, and `Δ(N)` maps every vertex to the opposite vertex. The hexagon is the cycle on `Fin 6`:
`e` is a bijection onto the vertices, two vertices span a simplex if and only if they are equal or
adjacent, and every simplex has at most two vertices. -/
theorem example_17_22_hexagon :
    ∃ e : Fin 6 ≃ Face (relNeighborhoodPre (completeGraph (Fin 3)).Adj),
      (∀ i j, {e i, e j} ∈ neighborhoodSubdivision (completeGraph (Fin 3)).Adj ↔
        i = j ∨ (cycleGraph 6).Adj i j) ∧
      (∀ s ∈ neighborhoodSubdivision (completeGraph (Fin 3)).Adj, s.card ≤ 2) ∧
      ∀ i, commonNeighborsMap (completeGraph (Fin 3)).Adj (e i) = e (i + 3) := by
  have hinj : Function.Injective hexagonFace := fun i j h => by
    have h' := congrArg Subtype.val h
    revert i j
    decide
  have hsurj : Function.Surjective hexagonFace := fun A => by
    have h : ∀ B : Finset (Fin 3), B.Nonempty → B ≠ Finset.univ →
        ∃ i, (![{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}] : Fin 6 → Finset (Fin 3)) i = B := by
      decide
    obtain ⟨hA, hA'⟩ := mem_neighborhood_complete.1 A.2
    obtain ⟨i, hi⟩ := h A.1 hA hA'
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i j => ?_, fun s hs => ?_, fun i => ?_⟩
  · refine (pair_mem_orderComplex_iff _ _).trans ?_
    change ((hexagonFace i).1 ⊆ (hexagonFace j).1 ∨ (hexagonFace j).1 ⊆ (hexagonFace i).1) ↔ _
    revert i j
    decide
  · have hcard : ∀ B : Finset (Fin 3), B.Nonempty → B ≠ Finset.univ →
        B.card ∈ ({1, 2} : Finset ℕ) := by decide
    refine (Finset.card_le_card_of_injOn (t := {1, 2}) (fun A => A.1.card) (fun A _ => ?_)
      fun A hA B hB hAB => ?_).trans (by decide)
    · obtain ⟨h1, h2⟩ := mem_neighborhood_complete.1 A.2
      exact hcard _ h1 h2
    · rcases le_or_le_of_mem_orderComplex hs hA hB with h | h
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hAB.ge)
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hAB.le).symm
  · refine Subtype.ext ?_
    change commonNeighbors (completeGraph (Fin 3)).Adj (hexagonFace i).1 = (hexagonFace (i + 3)).1
    revert i
    decide

/-! ### Example 17.22 (2): the path with three vertices -/

/-- **Example 17.22** (2) (p. 302). For the path `L_3` with the edges `0 – 1 – 2`, the complex
`N(G)` is the disjoint union of the point `1` and the interval `{0, 2}`; `N` maps the point to the
interval, that is, to its barycentre, and every face of the interval to the point. So `Δ(N)` is not
an involution of the whole complex. -/
theorem example_17_22_path :
    (∀ A : Finset (Fin 3), A ∈ relNeighborhoodPre (pathGraph 3).Adj ↔
      A = {1} ∨ A = {0} ∨ A = {2} ∨ A = {0, 2}) ∧
    commonNeighbors (pathGraph 3).Adj {1} = {0, 2} ∧
    commonNeighbors (pathGraph 3).Adj {0} = {1} ∧
    commonNeighbors (pathGraph 3).Adj {2} = {1} ∧
    commonNeighbors (pathGraph 3).Adj {0, 2} = {1} ∧
    ¬ Function.Involutive (commonNeighborsMap (pathGraph 3).Adj) := by
  refine ⟨fun A => ?_, by decide, by decide, by decide, by decide, fun h => ?_⟩
  · rw [mem_relNeighborhoodPre]
    revert A
    decide
  · have h0 : ({0} : Finset (Fin 3)) ∈ relNeighborhoodPre (pathGraph 3).Adj :=
      mem_relNeighborhoodPre.2 (by decide)
    have h1 : commonNeighbors (pathGraph 3).Adj (commonNeighbors (pathGraph 3).Adj {0}) = {0} :=
      congrArg Subtype.val (h ⟨{0}, h0⟩)
    revert h1
    decide

/-! ### Example 17.24 -/

/-- The graph of **Example 17.24** (p. 302): two vertices, a loop at the first one, and the edge
between them. The vertices `1, 2` of the book are `0, 1` here. -/
def loopEdge (i j : Fin 2) : Prop := i = 0 ∨ j = 0

instance : DecidableRel loopEdge := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance : Std.Symm loopEdge := ⟨fun _ _ h => h.symm⟩

/-- **Example 17.24** (pp. 302–303): `N(G)` is the whole `1`-simplex, and `N` maps the `1`-simplex
and the second vertex to the first vertex, and the first vertex to the `1`-simplex. -/
theorem example_17_24 :
    (∀ A : Finset (Fin 2), A ∈ relNeighborhoodPre loopEdge ↔ A.Nonempty) ∧
    commonNeighbors loopEdge {0, 1} = {0} ∧ commonNeighbors loopEdge {1} = {0} ∧
    commonNeighbors loopEdge {0} = {0, 1} := by
  refine ⟨fun A => ?_, by decide, by decide, by decide⟩
  rw [mem_relNeighborhoodPre]
  revert A
  decide

/-- The vertex `2` of the graph of **Example 17.24** as a vertex of the barycentric subdivision. -/
def loopEdgeSecond : Face (relNeighborhoodPre loopEdge) :=
  ⟨{1}, (example_17_24.1 _).2 (by decide)⟩

/-- **Example 17.24** (p. 303): the image of `Δ(N)` is the `1`-simplex spanned by the first vertex
and the barycentre of `N(G)`, that is, the set of the points whose coordinate at the second vertex
is `0`. -/
theorem example_17_24_image : commonNeighborsImage loopEdge = {x | x.1 loopEdgeSecond = 0} := by
  have hN : ∀ A : Finset (Fin 2), A.Nonempty → commonNeighbors loopEdge A ≠ {1} := by decide
  have hN2 : ∀ A : Finset (Fin 2), A.Nonempty → A ≠ {1} →
      commonNeighbors loopEdge (commonNeighbors loopEdge A) = A := by decide
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    by_contra h
    rw [Set.mem_ofPred_eq, SimplicialMap.realizationMap_val, ← Ne, ← Finsupp.mem_support_iff] at h
    obtain ⟨A, -, hA⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
    exact hN A.1 A.2.1 (congrArg Subtype.val hA)
  · intro hx
    refine ⟨(commonNeighborsMap loopEdge).realizationMap x, Subtype.ext ?_⟩
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr fun A hA => ?_).trans Finsupp.mapDomain_id
    refine Subtype.ext (hN2 A.1 A.2.1 fun h => ?_)
    rw [show A = loopEdgeSecond from Subtype.ext h] at hA
    exact (Finsupp.mem_support_iff.1 hA) hx

/-- **Example 17.24** (p. 303): the action of `ℤ₂` on the image of `Δ(N)` is not free. The action
exchanges the ends of the `1`-simplex, by `example_17_24`. -/
theorem example_17_24_not_free : ¬ IsFreeAction ℤˣ (commonNeighborsImage loopEdge) :=
  fun h => proposition_17_25.1 h 0 (Or.inl rfl)

/-! ### The Lovász test -/

/-- **Theorem 17.26** (Lovász, p. 303). If `N(G)` is `k`-connected for an integer `k ≥ -1`, then
`χ(G) ≥ k + 3`. For `k = -1` the assumption is that `N(G)` is nonempty. -/
theorem theorem_17_26 {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℤ} (hk : -1 ≤ k)
    (h : ConnGE (Nerve.Poly (neighborhoodPre G)) k) :
    (((k + 3).toNat : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
  rw [show ((m : ℤ) - 1 + 3).toNat = m + 2 by omega]
  exact NeighborhoodComplex.natCast_le_chromaticNumber G h

/-- **Lemma 17.27** (p. 304). If a `ℤ₂`-space `X` is `k`-connected, `k ≥ -1`, then there is a
`ℤ₂`-map from the sphere of dimension `d` with the antipodal action to `X`, for all `0 ≤ d ≤ k + 1`.
Here `X` is any space with a continuous involution. -/
theorem lemma_17_27 {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    {k : ℤ} (h : ConnGE X k) {d : ℕ} (hd : (d : ℤ) ≤ k + 1) :
    Nonempty (EquivariantMap ℤˣ (Examples.Sphere d) X) :=
  Z2.coindexGE_iff_nonempty_equivariantMap_sphere.1 (ConnGE.coindexGE (d := d) (h.mono (by omega)))

/-! ### Vertex-critical subgraphs -/

/-- **Definition 17.30** (p. 306), the vertices of the stable Kneser graph for `n ≥ 2`: the
`k`-subsets `S` of `[n]` such that `i ∈ S` implies `i + 1 ∉ S`, and such that `S` does not contain
the last and the first element. -/
theorem definition_17_30_vertices {n k : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    S ∈ Finset.cyclicallyStableFinsets n k ↔ S.card = k ∧
      (∀ (i : ℕ) (hi : i + 1 < n), (⟨i, by omega⟩ : Fin n) ∈ S → (⟨i + 1, hi⟩ : Fin n) ∉ S) ∧
      ((⟨n - 1, by omega⟩ : Fin n) ∈ S → (⟨0, by omega⟩ : Fin n) ∉ S) := by
  rw [Finset.mem_cyclicallyStableFinsets,
    Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn,
    Finset.isLinearlyStable_iff]
  simp only [not_and]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a b => h b a, fun h a b => h b a⟩

/-- **Definition 17.30** (p. 306), the edges: for `k ≥ 1`, two vertices of the stable Kneser graph
are adjacent if and only if they are disjoint. -/
theorem definition_17_30_edges {n k : ℕ} (hk : 1 ≤ k) (S T : Finset.cyclicallyStableFinsets n k) :
    (schrijverGraph n k).Adj S T ↔ Disjoint S.1 T.1 :=
  schrijverGraph_adj_iff_disjoint hk S T

/-- The text after **Definition 17.30** (p. 307): the stable Kneser graph is an induced subgraph of
`KG_{n,k}`. -/
theorem definition_17_30_induced (n k : ℕ) :
    ∃ e : schrijverGraph n k ↪g kneserGraph (Fin n) k, ∀ S, (e S).1 = S.1 :=
  ⟨schrijverGraphEmbeddingKneser n k, schrijverGraphEmbeddingKneser_apply_val n k⟩

/-- **Theorem 17.31** (Schrijver, p. 307). For `k ≥ 1` and `n ≥ 2k`, the stable Kneser graph is
vertex-critical, `χ(G) = χ(G - v) + 1` for every vertex `v`, and its chromatic number is
`n - 2k + 2`. -/
theorem theorem_17_31 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (∀ v, (schrijverGraph n k).chromaticNumber =
      ((schrijverGraph n k).induce {v}ᶜ).chromaticNumber + 1) ∧
    (schrijverGraph n k).chromaticNumber = (n - 2 * k + 2 : ℕ) :=
  ⟨isVertexCritical_schrijverGraph hk hn, chromaticNumber_schrijverGraph hk hn⟩

/-! ### Kneser hypergraphs -/

open scoped Hypergraph

/-- **Definition 17.32** (p. 307). The chromatic number of a hypergraph is the minimal number of
colours of a colouring of the vertices without a monochromatic hyperedge: every hyperedge contains
two vertices of different colours. If there is no such colouring, it is `⊤`. -/
theorem definition_17_32 {α : Type*} (H : Hypergraph α) : hypergraphChromaticNumber H =
    ⨅ m ∈ {m : ℕ | ∃ c : V(H) → Fin m, ∀ e ∈ E(H),
      ∃ x y : V(H), x.1 ∈ e ∧ y.1 ∈ e ∧ c x ≠ c y}, (m : ℕ∞) := rfl

/-- **Definition 17.33** (p. 307). The Kneser hypergraph `KG^r_{n,k}`: the vertices are the
`k`-subsets of `[n]`, and the hyperedges are the sets of `r` pairwise disjoint `k`-subsets. -/
theorem definition_17_33 (n k r : ℕ) :
    V(kneserHypergraph n k r) = {S : Finset (Fin n) | S.card = k} ∧
    E(kneserHypergraph n k r) =
      {e | (∀ S ∈ e, S.card = k) ∧ e.ncard = r ∧ e.PairwiseDisjoint id} := ⟨rfl, rfl⟩

/-- **Theorem 17.34** (Alon–Frankl–Lovász, p. 307). For `k ≥ 1`, `r ≥ 2` and `n ≥ rk`,
`χ(KG^r_{n,k}) = ⌈(n - rk + r) / (r - 1)⌉`. -/
theorem theorem_17_34 {n k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * k ≤ n) :
    hypergraphChromaticNumber (kneserHypergraph n k r) =
      (⌈((n : ℚ) - r * k + r) / (r - 1)⌉₊ : ℕ) :=
  hypergraphChromaticNumber_kneserHypergraph hr hk hn

end CombinatorialAlgebraicTopology
