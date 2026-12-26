module

public import TopComb.GraphComplexes.EdgeOperations
public import TopComb.GraphComplexes.MatchingZModThree
public import TopComb.GraphComplexes.NotConnected

/-!
# Graphs of bounded degree, matchings, and graphs that are not `(n - 2)`-connected

* `TopComb.GraphComplexes.boundedDegreeGraphs V d`,
  `TopComb.GraphComplexes.boundedDegreeComplex V d`: the monotone property of the graphs
  whose degrees are at most `d`, and its complex.
* `TopComb.GraphComplexes.map_boundedDegreeComplex_one`: for `d = 1` this is the matching complex
  `TopComb.MatchingConnectivity.matchingPre 2` of the complete graph.
* `TopComb.GraphComplexes.connGE_boundedDegreeComplex_one_iff`: for `n ≥ 3` vertices it is
  `k`-connected if and only if `k ≤ ⌊(n + 1) / 3⌋ - 2`.
* `TopComb.GraphComplexes.dualProperty_boundedDegreeGraphs_one`: the dual property consists of the
  graphs that are not `(n - 2)`-connected, where `n` is the number of vertices.
* `TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv`: so by Alexander duality the
  reduced cohomology of the complex of the graphs that are not `(n - 2)`-connected is the reduced
  homology of the matching complex.
* `TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod`: for `n = 3 k + 7`
  vertices this cohomology is `ℤ/3` in degree `n (n - 1) / 2 - k - 4`. For the graphs with
  `7` vertices that are not `5`-connected this is `H̃¹⁷ ≅ ℤ/3`.

## References

* E. Babson, A. Björner, S. Linusson, J. Shareshian, V. Welker, *Complexes of not `i`-connected
  graphs*, Topology 38 (1999), 271–299, arXiv:math/9705219, Section 7.
* J. Shareshian and M. L. Wachs, *Torsion in the matching complex and chessboard complex*,
  Adv. Math. 212 (2007), 525–570, arXiv:math/0409054.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb.GraphComplexes

open SetChain MatchingConnectivity

section Property

variable {V W : Type*}

variable (V) in
/-- The graphs in which every vertex has at most `d` neighbours. -/
def boundedDegreeGraphs (d : ℕ∞) : Set (SimpleGraph V) := {G | ∀ x, (G.neighborSet x).encard ≤ d}

theorem mem_boundedDegreeGraphs {d : ℕ∞} {G : SimpleGraph V} :
    G ∈ boundedDegreeGraphs V d ↔ ∀ x, (G.neighborSet x).encard ≤ d := Iff.rfl

theorem isLowerSet_boundedDegreeGraphs (d : ℕ∞) : IsLowerSet (boundedDegreeGraphs V d) :=
  fun _ _ h hG x => (Set.encard_le_encard fun _ hy => h hy).trans (hG x)

theorem isGraphProperty_boundedDegreeGraphs (d : ℕ∞) :
    IsGraphProperty (boundedDegreeGraphs V d) := by
  rintro G H ⟨e⟩ hG x
  have h : H.neighborSet x = e '' G.neighborSet (e.symm x) := by
    ext y
    constructor
    · exact fun hy => ⟨e.symm y, e.symm.map_adj_iff.2 hy, e.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using e.map_adj_iff.2 hz
  rw [h, e.injective.encard_image]
  exact hG _

variable (V) in
/-- **The complex of the graphs whose degrees are at most `d`**, with the potential edges as
points. -/
def boundedDegreeComplex (d : ℕ∞) : PreAbstractSimplicialComplex (PotentialEdge V) :=
  graphPropertyComplex (boundedDegreeGraphs V d) (isLowerSet_boundedDegreeGraphs d)

/-- Degree at most one: two edges at a vertex are equal. -/
theorem mem_boundedDegreeGraphs_one {G : SimpleGraph V} :
    G ∈ boundedDegreeGraphs V 1 ↔ ∀ x y z, G.Adj x y → G.Adj x z → y = z := by
  simp only [mem_boundedDegreeGraphs, Set.encard_le_one_iff, SimpleGraph.mem_neighborSet]

/-! ### The dual property -/

/-- **A graph with `m + 2` vertices is `m`-connected if and only if the complement has maximal
degree at most one.** -/
theorem isVertexConnected_iff_compl_mem_boundedDegreeGraphs [Finite V] {m : ℕ}
    (hV : Nat.card V = m + 2) {G : SimpleGraph V} :
    G.IsVertexConnected m ↔ Gᶜ ∈ boundedDegreeGraphs V 1 := by
  have hcard : ENat.card V = (m + 2 : ℕ) := by rw [ENat.card_eq_coe_natCard, hV]
  rw [SimpleGraph.isVertexConnected_iff, mem_boundedDegreeGraphs_one]
  constructor
  · rintro ⟨-, h⟩ x y z hy hz
    by_contra hyz
    have hs : (({x, y, z} : Set V)ᶜ).encard < m := by
      have h1 := Set.encard_add_encard_compl ({x, y, z} : Set V)
      rw [hcard, Set.encard_eq_three.2 ⟨x, y, z, hy.ne, hz.ne, hyz, rfl⟩] at h1
      obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1
        (Set.toFinite (({x, y, z} : Set V)ᶜ)).encard_lt_top.ne
      rw [← hc] at h1 ⊢
      have h4 : 3 + c = m + 2 := by exact_mod_cast h1
      exact_mod_cast (show c < m by omega)
    have hp := h hs
    rw [compl_compl] at hp
    refine hy.ne' (congrArg Subtype.val (mem_of_reachable (T := {⟨x, by simp⟩}) ?_
      (hp ⟨x, by simp⟩ ⟨y, by simp⟩) rfl))
    rintro a rfl ⟨b, hb⟩ hab
    rcases hb with rfl | rfl | rfl
    · exact (hab.ne rfl).elim
    · exact (hy.2 hab).elim
    · exact (hz.2 hab).elim
  · intro h
    refine ⟨by rw [hcard]; exact_mod_cast (by omega : m + 1 ≤ m + 2), fun s hs => ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    by_cases huv : u = v
    · subst huv; exact .rfl
    by_cases hadj : G.Adj u v
    · exact SimpleGraph.Adj.reachable (G := G.induce sᶜ) hadj
    obtain ⟨w, hw⟩ : ∃ w, w ∉ s ∪ {u, v} := by
      by_contra hall
      push Not at hall
      have h1 : (Set.univ : Set V).encard ≤ s.encard + 2 :=
        (Set.encard_le_encard fun x _ => hall x).trans ((Set.encard_union_le _ _).trans
          (add_le_add_right (Set.encard_insert_le _ _ |>.trans (by
            rw [Set.encard_singleton]; norm_num)) _))
      rw [Set.encard_univ, hcard] at h1
      obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (Set.toFinite s).encard_lt_top.ne
      rw [← hc] at h1 hs
      have h2 : m + 2 ≤ c + 2 := by exact_mod_cast h1
      have h3 : c < m := by exact_mod_cast hs
      omega
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    have huw : G.Adj u w := by
      by_contra hn
      exact hw.2.2 (h u w v ⟨Ne.symm hw.2.1, hn⟩ ⟨huv, hadj⟩)
    have hvw : G.Adj w v := by
      by_contra hn
      exact hw.2.1 (h v w u ⟨Ne.symm hw.2.2, fun h => hn h.symm⟩
        ⟨Ne.symm huv, fun h => hadj h.symm⟩)
    exact (SimpleGraph.Adj.reachable (G := G.induce sᶜ) (u := ⟨u, hu⟩) (v := ⟨w, hw.1⟩) huw).trans
      (SimpleGraph.Adj.reachable (G := G.induce sᶜ) (u := ⟨w, hw.1⟩) (v := ⟨v, hv⟩) hvw)

/-- **The dual of the property of the graphs with degrees at most one** consists of the graphs that
are not `(n - 2)`-connected, where `n = m + 2` is the number of vertices. -/
theorem dualProperty_boundedDegreeGraphs_one [Finite V] {m : ℕ} (hV : Nat.card V = m + 2) :
    dualProperty (boundedDegreeGraphs V 1) = notConnectedGraphs V m := by
  ext G
  rw [mem_dualProperty, mem_notConnectedGraphs,
    isVertexConnected_iff_compl_mem_boundedDegreeGraphs hV]

/-- The dual of the property of the graphs that are not `(n - 2)`-connected. -/
theorem dualProperty_notConnectedGraphs [Finite V] {m : ℕ} (hV : Nat.card V = m + 2) :
    dualProperty (notConnectedGraphs V m) = boundedDegreeGraphs V 1 := by
  rw [← dualProperty_boundedDegreeGraphs_one hV, dualProperty_dualProperty]

end Property

/-! ### The matching complex -/

section Matching

variable {V : Type} [Fintype V] [DecidableEq V]

variable (V) in
/-- The pair of the ends of a potential edge. -/
def edgePair : PotentialEdge V ↪ Finset V where
  toFun e := e.1.toFinset
  inj' _ _ h := Subtype.ext (Sym2.ext fun x => by
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
    exact Finset.ext_iff.1 h x)

omit [Fintype V] in
theorem edgePair_potentialEdge {x y : V} (h : x ≠ y) :
    edgePair V (potentialEdge h) = {x, y} := Sym2.toFinset_mk_eq

omit [Fintype V] in
theorem card_edgePair (e : PotentialEdge V) : #(edgePair V e) = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ e.2

omit [Fintype V] in
theorem exists_edgePair_eq {X : Finset V} (hX : #X = 2) : ∃ e, edgePair V e = X := by
  obtain ⟨x, y, h, rfl⟩ := card_eq_two.1 hX
  exact ⟨potentialEdge h, edgePair_potentialEdge h⟩

omit [Fintype V] in
/-- A set of potential edges gives a graph with degrees at most one if and only if the edges are
pairwise disjoint. -/
theorem graphOfEdges_mem_boundedDegreeGraphs_one {S : Set (PotentialEdge V)} :
    graphOfEdges S ∈ boundedDegreeGraphs V 1 ↔
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (edgePair V e) (edgePair V f) := by
  rw [mem_boundedDegreeGraphs_one]
  constructor
  · intro h e he f hf hef
    refine disjoint_left.2 fun x hx hx' => hef ?_
    obtain ⟨y, hy⟩ := Sym2.mem_toFinset.1 hx
    obtain ⟨z, hz⟩ := Sym2.mem_toFinset.1 hx'
    have h1 : (graphOfEdges S).Adj x y := by
      rw [← SimpleGraph.mem_edgeSet, ← hy]; exact mem_edgeSet_graphOfEdges.2 he
    have h2 : (graphOfEdges S).Adj x z := by
      rw [← SimpleGraph.mem_edgeSet, ← hz]; exact mem_edgeSet_graphOfEdges.2 hf
    exact Subtype.ext (by rw [hy, hz, h x y z h1 h2])
  · intro h x y z hy hz
    obtain ⟨hxy, he⟩ := graphOfEdges_adj.1 hy
    obtain ⟨hxz, hf⟩ := graphOfEdges_adj.1 hz
    by_contra hyz
    have h0 := h _ he _ hf fun h' => hyz (by
      have h1 := congrArg (edgePair V) h'
      rw [edgePair_potentialEdge, edgePair_potentialEdge] at h1
      have h2 : y ∈ ({x, z} : Finset V) := h1 ▸ by simp
      simpa [Ne.symm hxy] using h2)
    rw [edgePair_potentialEdge, edgePair_potentialEdge] at h0
    exact Finset.disjoint_left.1 h0 (mem_insert_self x _) (mem_insert_self x _)

/-- **The complex of the graphs with degrees at most one is the matching complex** of the complete
graph, by the map that sends an edge to the pair of its ends. -/
theorem map_boundedDegreeComplex_one :
    (boundedDegreeComplex V 1).map (edgePair V) = matchingPre 2 (univ : Finset V) := by
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_matchingPre]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨hσ.1.image _, fun X hX => ⟨subset_univ _, ?_⟩, ?_⟩
    · obtain ⟨e, -, rfl⟩ := mem_image.1 hX
      exact card_edgePair e
    · intro X hX Y hY hXY
      obtain ⟨e, he, rfl⟩ := mem_image.1 hX
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hY
      exact graphOfEdges_mem_boundedDegreeGraphs_one.1 hσ.2 e he f hf fun h => hXY (h ▸ rfl)
  · rintro ⟨hne, hc, hd⟩
    have himg : (τ.preimage (edgePair V) (edgePair V).injective.injOn).image (edgePair V) = τ := by
      rw [image_preimage, filter_eq_self]
      exact fun X hX => exists_edgePair_eq (hc X hX).2
    refine ⟨_, ⟨?_, ?_⟩, himg⟩
    · rw [← himg] at hne
      exact hne.of_image
    · refine graphOfEdges_mem_boundedDegreeGraphs_one.2 fun e he f hf hef => ?_
      exact hd (mem_preimage.1 he) (mem_preimage.1 hf) fun h => hef ((edgePair V).injective h)

/-- **The connectivity of the complex of the graphs with degrees at most one**: for `n ≥ 3` vertices
it is `k`-connected if and only if `k ≤ ⌊(n + 1) / 3⌋ - 2`. -/
theorem connGE_boundedDegreeComplex_one_iff (hV : 3 ≤ Fintype.card V) {k : ℤ} :
    ConnGE (Nerve.Poly (boundedDegreeComplex V 1)) k ↔
      k ≤ ((Fintype.card V + 1) / 3 : ℕ) - 2 := by
  rw [← card_univ] at hV ⊢
  rw [← connGE_matchingPre_two_iff hV]
  exact connGE_congr ((Nerve.relabelHomeomorph _ (edgePair V)).trans
    (Nerve.congrHomeomorph map_boundedDegreeComplex_one)).toHomotopyEquiv

variable [LinearOrder (PotentialEdge V)] [LinearOrder (Finset V)]

/-- The reduced homology of the complex of the graphs with degrees at most one is the reduced
homology of the matching complex. -/
theorem nonempty_redHom_boundedDegreeComplex_one_equiv (R : Type*) [CommRing R] (d : ℕ) :
    Nonempty (RedHom R (augFaces (boundedDegreeComplex V 1)) d ≃ₗ[R]
      RedHom R (augFaces (matchingPre 2 (univ : Finset V))) d) := by
  refine nonempty_redHom_equiv_of_image R (edgePair V).injective (fun t => ?_) d
  rw [← map_boundedDegreeComplex_one]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, .inl rfl, by simp⟩
    · refine ⟨s, .inr hs, ?_⟩
      convert rfl
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (by simp)
    · refine .inr ⟨s, hs, ?_⟩
      convert rfl

/-- **The graphs that are not `(n - 2)`-connected and matchings.** Let `V` have `n = m + 2 ≥ 3`
elements and `i + d + 3 = n (n - 1) / 2`. The reduced cohomology in degree `d` of the complex of the
graphs on `V` that are not `(n - 2)`-connected is the reduced homology in degree `i` of the matching
complex of the complete graph on `V`. -/
theorem nonempty_redCohom_notConnectedComplex_equiv (R : Type*) [CommRing R] {m i d : ℕ}
    (hV : Fintype.card V = m + 2) (hid : i + d + 3 = (m + 2).choose 2) :
    Nonempty (RedCohom R (augFaces (notConnectedComplex V m)) d ≃ₗ[R]
      RedHom R (augFaces (matchingPre 2 (univ : Finset V))) i) := by
  rw [← Nat.card_eq_fintype_card] at hV
  have hm : m ≠ 0 := by
    rintro rfl
    norm_num at hid
  have hT : ⊤ ∉ boundedDegreeGraphs V 1 := by
    rw [← compl_bot, ← isVertexConnected_iff_compl_mem_boundedDegreeGraphs hV]
    intro h
    have hp := h.preconnected (by exact_mod_cast hm)
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    exact hxy (SimpleGraph.reachable_bot.1 (hp x y))
  have h0 : (⊥ : SimpleGraph V) ∈ boundedDegreeGraphs V 1 :=
    mem_boundedDegreeGraphs_one.2 fun _ _ _ h => h.elim
  obtain ⟨e⟩ := nonempty_redCohom_dualProperty_equiv R (isLowerSet_boundedDegreeGraphs (V := V) 1)
    ⟨⊥, h0⟩ hT (hV ▸ hid)
  obtain ⟨e'⟩ := nonempty_redHom_boundedDegreeComplex_one_equiv (V := V) R i
  have h : notConnectedComplex V m = graphPropertyComplex (dualProperty (boundedDegreeGraphs V 1))
      (isLowerSet_dualProperty (isLowerSet_boundedDegreeGraphs 1)) :=
    SetLike.ext fun σ => and_congr_right' (iff_of_eq (congrArg
      (graphOfEdges (σ : Set (PotentialEdge V)) ∈ ·)
        (dualProperty_boundedDegreeGraphs_one hV).symm))
  rw [h]
  exact ⟨e.trans e'⟩

/-- **Torsion in the cohomology of the complex of the graphs that are not `(n - 2)`-connected.** For
`n = 3 k + 7` vertices the reduced integral cohomology in degree `n (n - 1) / 2 - k - 4` is
`ℤ/3`. -/
theorem nonempty_redCohom_notConnectedComplex_equiv_zmod {k d : ℕ}
    (hV : Fintype.card V = 3 * k + 7) (hd : k + d + 4 = (3 * k + 7).choose 2) :
    Nonempty (RedCohom ℤ (augFaces (notConnectedComplex V (3 * k + 5 : ℕ))) d ≃ₗ[ℤ] ZMod 3) := by
  obtain ⟨e⟩ := nonempty_redCohom_notConnectedComplex_equiv (V := V) ℤ (m := 3 * k + 5)
    (i := k + 1) (d := d) hV (by rw [← hd]; omega)
  obtain ⟨e'⟩ := nonempty_redHom_matchingPre_equiv (U := (univ : Finset V)) (k := k)
    (by rw [card_univ, hV])
  exact ⟨e.trans e'⟩

end Matching

end TopComb.GraphComplexes
