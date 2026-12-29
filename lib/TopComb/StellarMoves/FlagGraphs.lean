module

public import TopComb.StellarMoves.FlagComplexes

/-!
# Piecewise linear homeomorphisms of clique complexes

Flag complexes are the clique complexes of graphs. The subdivision of an edge `ab` of a flag complex
corresponds to the following operation on graphs: a vertex is placed in the middle of the edge `ab`,
which is replaced by two edges, and it is joined to all common neighbours of `a` and `b`.

* `TopComb.StellarMoves.middleSubdivision`: this operation for a graph on `V`, with values in the
  graphs on `Option V`; the vertex `none` is the middle of the edge.
* `TopComb.StellarMoves.IsMiddleSubdivision`: the same up to isomorphism.
* `TopComb.StellarMoves.plHomeomorphic_cliqueComplex_iff`: **the clique complexes of two finite
  graphs are piecewise linearly homeomorphic if and only if the graphs are connected by these
  operations and their inverses**.

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

section Graphs

variable {V W : Type*}

/-- The graph that arises from `G` by placing the vertex `none` in the middle of the edge `ab` and
joining it to all common neighbours of `a` and `b`. -/
def middleSubdivision (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | some x, some y => G.Adj x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
    | none, some y => (y = a ∨ G.Adj y a) ∧ (y = b ∨ G.Adj y b)
    | _, none => False

variable {G : SimpleGraph V} {a b x y : V}

theorem middleSubdivision_adj_some : (middleSubdivision G a b).Adj (some x) (some y) ↔
    G.Adj x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
  rw [middleSubdivision, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, fun h' => h.2.2 h'.symm, fun h' => h.2.1 h'.symm⟩
  · exact fun h => ⟨fun e => h.1.ne (Option.some.inj e), .inl h⟩

theorem middleSubdivision_adj_none : (middleSubdivision G a b).Adj none (some y) ↔
    (y = a ∨ G.Adj y a) ∧ (y = b ∨ G.Adj y b) := by
  simp [middleSubdivision, SimpleGraph.fromRel_adj]

/-- The graph `H` arises from `G`, up to isomorphism, by placing a vertex in the middle of an edge
and joining it to all common neighbours of the ends. -/
def IsMiddleSubdivision (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ a b, G.Adj a b ∧ Nonempty (H ≃g middleSubdivision G a b)

theorem finite_faces_cliqueComplex [Finite V] (G : SimpleGraph V) : G.cliqueComplex.faces.Finite :=
  Set.toFinite _

/-- Clique complexes are flag complexes. -/
theorem isFlag_cliqueComplex_toPre (G : SimpleGraph V) :
    G.cliqueComplex.toPreAbstractSimplicialComplex.IsFlag :=
  isFlag_supportedCliqueComplex G Set.univ

variable [DecidableEq V] [DecidableEq W]

/-- Isomorphic finite graphs have piecewise linearly homeomorphic clique complexes. -/
theorem plHomeomorphic_cliqueComplex_of_iso [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : PLHomeomorphic G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex := by
  have : Finite W := .of_equiv V e.toEquiv
  have h1 : G.cliqueComplex.toPreAbstractSimplicialComplex.map e =
      H.cliqueComplex.toPreAbstractSimplicialComplex :=
    FlipVertex.map_supportedCliqueComplex e.injective.injOn (by simp)
      fun u _ w _ _ => e.map_adj_iff.symm
  rw [← h1]
  exact (SameEdgeType.of_map (b := False) (finite_faces_cliqueComplex G)
    e.injective.injOn).plHomeomorphic (finite_faces_cliqueComplex G) (finite_faces_map
      (finite_faces_cliqueComplex G) _)

/-- The operation on graphs is the subdivision of an edge of the clique complex. -/
theorem isEdgeSubdivision_middleSubdivision (hab : G.Adj a b) :
    IsEdgeSubdivision (G.cliqueComplex.toPreAbstractSimplicialComplex.map some)
      (middleSubdivision G a b).cliqueComplex.toPreAbstractSimplicialComplex := by
  have h1 : G.cliqueComplex.toPreAbstractSimplicialComplex.map some =
      (G.map Function.Embedding.some).supportedCliqueComplex (Set.range some) :=
    FlipVertex.map_supportedCliqueComplex (Option.some_injective V).injOn Set.image_univ
      fun u _ w _ _ => (SimpleGraph.map_adj_apply (f := Function.Embedding.some)).symm
  have hadj : ∀ x y : V, (G.map Function.Embedding.some).Adj (some x) (some y) ↔ G.Adj x y :=
    fun x y => SimpleGraph.map_adj_apply (f := Function.Embedding.some)
  rw [h1]
  have hn : (none : Option V) ∉ Set.range (some : V → Option V) := by simp
  refine ⟨some a, some b, none, fun e => hab.ne (Option.some.inj e),
    pair_mem_supportedCliqueComplex ⟨a, rfl⟩ ⟨b, rfl⟩ ((hadj a b).2 hab),
    singleton_notMem_supportedCliqueComplex hn, ?_⟩
  have hu : insert none (Set.range (some : V → Option V)) = Set.univ :=
    Set.eq_univ_of_forall fun x => by cases x <;> simp
  rw [stellarSubdivision_supportedCliqueComplex (G' := middleSubdivision G a b) (p := some a)
    (q := some b) (v := none) (Set.mem_range_self a) (Set.mem_range_self b)
    ((hadj a b).2 hab) hn ?_ ?_, hu]
  · rfl
  · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    rw [middleSubdivision_adj_some, hadj]
    simp only [Option.some.injEq]
  · rintro _ ⟨u, rfl⟩
    rw [middleSubdivision_adj_none, hadj, hadj]
    simp only [Option.some.injEq]

/-- The operation preserves the piecewise linear type of the clique complex. -/
theorem IsMiddleSubdivision.plHomeomorphic [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsMiddleSubdivision G H) : PLHomeomorphic G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex := by
  obtain ⟨a, b, hab, ⟨e⟩⟩ := h
  have hG := finite_faces_cliqueComplex G
  have h1 := isEdgeSubdivision_middleSubdivision hab
  have hm := finite_faces_map hG (some : V → Option V)
  exact ((SameEdgeType.of_map (b := False) hG (Option.some_injective V).injOn).plHomeomorphic hG
    hm).trans
    (h1.isStellarMove.stellarEquivalent.stellarEquivalentUpToRelabeling.plHomeomorphic.trans
      (plHomeomorphic_cliqueComplex_of_iso e.symm))

/-- The graph of a complex on the set of its vertices. -/
def vertexGraph (K : PreAbstractSimplicialComplex V) : SimpleGraph {v | ({v} : Finset V) ∈ K} :=
  K.oneSkeleton.induce _

theorem vertexGraph_adj {K : PreAbstractSimplicialComplex V} {x y : {v | ({v} : Finset V) ∈ K}} :
    (vertexGraph K).Adj x y ↔ x.1 ≠ y.1 ∧ {x.1, y.1} ∈ K := oneSkeleton_adj

/-- The graph of a flag complex changes by the operation if an edge of the complex is subdivided. -/
theorem IsEdgeSubdivision.isMiddleSubdivision {K L : PreAbstractSimplicialComplex V}
    (h : IsEdgeSubdivision K L) (hK : K.IsFlag) :
    IsMiddleSubdivision (vertexGraph K) (vertexGraph L) := by
  obtain ⟨p, q, v, hpq, hpqK, hv, rfl⟩ := h
  have hp : ({p} : Finset V) ∈ K := mem_of_subset hpqK (by simp) (Finset.singleton_nonempty p)
  have hq : ({q} : Finset V) ∈ K := mem_of_subset hpqK (by simp) (Finset.singleton_nonempty q)
  have hne : ∀ {x : V}, ({x} : Finset V) ∈ K → x ≠ v := fun hx e => hv (e ▸ hx)
  have hns : ∀ x, ¬ ({p, q} : Finset V) ⊆ {x} := fun x h => by
    have := Finset.card_le_card h
    rw [Finset.card_pair hpq, Finset.card_singleton] at this
    omega
  have h1 : ∀ x, x ≠ v →
      (({x} : Finset V) ∈ stellarSubdivision K {p, q} v ↔ ({x} : Finset V) ∈ K) := fun x hx => by
    rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hx.symm)]
    exact and_iff_left (hns x)
  have hvL : ({v} : Finset V) ∈ stellarSubdivision K {p, q} v :=
    singleton_mem_stellarSubdivision_iff.2 hpqK
  let φ : Option {x | ({x} : Finset V) ∈ K} →
      {x | ({x} : Finset V) ∈ stellarSubdivision K {p, q} v} := fun x =>
    x.elim ⟨v, hvL⟩ fun x => ⟨x.1, (h1 x.1 (hne x.2)).2 x.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (_ | x) (_ | y) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hne y.2)
      · exact absurd (congrArg Subtype.val h) (hne x.2)
      · have h' := congrArg
          (fun z : {x | ({x} : Finset V) ∈ stellarSubdivision K {p, q} v} => z.1) h
        exact congrArg some (Subtype.ext h')
    · rintro ⟨x, hx⟩
      by_cases e : x = v
      · exact ⟨none, Subtype.ext e.symm⟩
      · exact ⟨some ⟨x, (h1 x e).1 hx⟩, rfl⟩
  have hnone : ∀ y : {x | ({x} : Finset V) ∈ K}, (vertexGraph (stellarSubdivision K {p, q} v)).Adj
      (φ none) (φ (some y)) ↔ (middleSubdivision (vertexGraph K) ⟨p, hp⟩ ⟨q, hq⟩).Adj none
        (some y) := by
    rintro ⟨y, hy⟩
    rw [vertexGraph_adj, middleSubdivision_adj_none, vertexGraph_adj, vertexGraph_adj]
    change v ≠ y ∧ {v, y} ∈ stellarSubdivision K {p, q} v ↔ _
    rw [insert_mem_stellarSubdivision_iff (by simpa using (hne hy).symm), and_iff_right (hns y),
      and_iff_right (hne hy).symm]
    simp only [Subtype.mk.injEq]
    constructor
    · intro h
      constructor
      · exact or_iff_not_imp_left.2 fun e => ⟨e, mem_of_subset h (by
          intro z; simp; tauto) (Finset.insert_nonempty _ _)⟩
      · exact or_iff_not_imp_left.2 fun e => ⟨e, mem_of_subset h (by
          intro z; simp; tauto) (Finset.insert_nonempty _ _)⟩
    · rintro ⟨h2, h3⟩
      have hyp : ({y, p} : Finset V) ∈ K := h2.elim (fun e => by simpa [e] using hp) And.right
      have hyq : ({y, q} : Finset V) ∈ K := h3.elim (fun e => by simpa [e] using hq) And.right
      refine isFlag_iff.1 hK (by simp) fun τ hτ hτσ hc => ?_
      rcases hc.lt_or_eq with hc | hc
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega) hτ.card_pos)
        have hz := hτσ (Finset.mem_singleton_self z)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [hy, hp, hq]
      · obtain ⟨z, w, hzw, rfl⟩ := Finset.card_eq_two.1 hc
        have hz := hτσ (Finset.mem_insert_self z _)
        have hw := hτσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz hw
        rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        exacts [absurd rfl hzw, hyp, hyq, by rwa [Finset.pair_comm], absurd rfl hzw, hpqK,
          by rwa [Finset.pair_comm], by rwa [Finset.pair_comm], absurd rfl hzw]
  refine ⟨⟨p, hp⟩, ⟨q, hq⟩, vertexGraph_adj.2 ⟨hpq, hpqK⟩, ⟨RelIso.symm
    ⟨Equiv.ofBijective φ hφ, fun {x y} => ?_⟩⟩⟩
  · change (vertexGraph (stellarSubdivision K {p, q} v)).Adj (φ x) (φ y) ↔ _
    rcases x with _ | x <;> rcases y with _ | y
    · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
    · exact hnone y
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (middleSubdivision _ _ _)]
      exact hnone x
    · obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      rw [vertexGraph_adj, middleSubdivision_adj_some, vertexGraph_adj]
      change x ≠ y ∧ {x, y} ∈ stellarSubdivision K {p, q} v ↔ _
      rw [mem_stellarSubdivision_iff_of_notMem (by simp [(hne hx).symm, (hne hy).symm])]
      simp only [Subtype.mk.injEq]
      constructor
      · rintro ⟨h, h', h''⟩
        refine ⟨⟨h, h'⟩, ?_, ?_⟩
        · rintro ⟨rfl, rfl⟩
          exact h'' subset_rfl
        · rintro ⟨rfl, rfl⟩
          exact h'' (Finset.pair_comm _ _).subset
      · rintro ⟨⟨h, h'⟩, h2, h3⟩
        refine ⟨h, h', fun h4 => ?_⟩
        have hp' := h4 (Finset.mem_insert_self _ _)
        have hq' := h4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq'
        rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        exacts [hpq rfl, h2 ⟨rfl, rfl⟩, h3 ⟨rfl, rfl⟩, hpq rfl]

/-- A graph is isomorphic to the graph of a relabeling of its clique complex. -/
theorem nonempty_iso_vertexGraph_map {f : V → W} (hf : Function.Injective f) (G : SimpleGraph V) :
    Nonempty (G ≃g vertexGraph (G.cliqueComplex.toPreAbstractSimplicialComplex.map f)) := by
  have hv : ∀ x : V, ({x} : Finset V) ∈ G.cliqueComplex.toPreAbstractSimplicialComplex :=
    fun x => G.cliqueComplex.singleton_mem x
  let φ : V → {v | ({v} : Finset W) ∈ G.cliqueComplex.toPreAbstractSimplicialComplex.map f} :=
    fun x => ⟨f x, singleton_mem_map_iff.2 ⟨x, hv x, rfl⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨x, -, rfl⟩ := singleton_mem_map_iff.1 hy
    exact ⟨x, rfl⟩
  refine ⟨⟨Equiv.ofBijective φ hφ, fun {x y} => ?_⟩⟩
  rw [vertexGraph_adj]
  change f x ≠ f y ∧ {f x, f y} ∈ G.cliqueComplex.toPreAbstractSimplicialComplex.map f ↔ _
  rw [hf.ne_iff, mem_map_iff]
  constructor
  · rintro ⟨hxy, σ, hσ, e⟩
    have hx : x ∈ σ := by
      have : f x ∈ σ.image f := e ▸ Finset.mem_insert_self _ _
      rwa [hf.mem_finset_image] at this
    have hy : y ∈ σ := by
      have : f y ∈ σ.image f := e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rwa [hf.mem_finset_image] at this
    exact hσ.2.2 hx hy hxy
  · exact fun h => ⟨h.ne, {x, y}, pair_mem_supportedCliqueComplex trivial trivial h, by simp⟩

omit [DecidableEq V] [DecidableEq W] in
/-- The operation is compatible with isomorphisms. -/
theorem IsMiddleSubdivision.congr {V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'} (e : G ≃g G') (e' : H ≃g H')
    (h : IsMiddleSubdivision G H) : IsMiddleSubdivision G' H' := by
  obtain ⟨a, b, hab, ⟨i⟩⟩ := h
  refine ⟨e a, e b, e.map_adj_iff.2 hab, ⟨e'.symm.trans (i.trans
    ⟨Equiv.optionCongr e.toEquiv, fun {x y} => ?_⟩)⟩⟩
  have hnone : ∀ y, (middleSubdivision G' (e a) (e b)).Adj none (some (e y)) ↔
      (middleSubdivision G a b).Adj none (some y) := fun y => by
    rw [middleSubdivision_adj_none, middleSubdivision_adj_none, e.map_adj_iff, e.map_adj_iff,
      e.injective.eq_iff, e.injective.eq_iff]
  rcases x with _ | x <;> rcases y with _ | y
  · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  · exact hnone y
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (middleSubdivision G a b)]
    exact hnone x
  · change (middleSubdivision G' (e a) (e b)).Adj (some (e x)) (some (e y)) ↔ _
    rw [middleSubdivision_adj_some, middleSubdivision_adj_some, e.map_adj_iff,
      e.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff]

/-- **Clique complexes of graphs.** The clique complexes of two finite graphs `G` and `G'` are
piecewise linearly homeomorphic if and only if there is a sequence of finite graphs from `G` to
`G'`, up to isomorphism, in which one of two subsequent graphs arises from the other by placing a
vertex in the middle of an edge and joining it to all common neighbours of the ends. This is
Corollary 1.3 of F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197. -/
theorem plHomeomorphic_cliqueComplex_iff [Finite V] [Finite W] (G : SimpleGraph V)
    (G' : SimpleGraph W) : PLHomeomorphic G.cliqueComplex.toPreAbstractSimplicialComplex
      G'.cliqueComplex.toPreAbstractSimplicialComplex ↔
    ∃ (t : ℕ) (N : ℕ → ℕ) (H : ∀ i, SimpleGraph (Fin (N i))), Nonempty (G ≃g H 0) ∧
      Nonempty (G' ≃g H t) ∧ ∀ i < t, IsMiddleSubdivision (H i) (H (i + 1)) ∨
        IsMiddleSubdivision (H (i + 1)) (H i) := by
  constructor
  · intro h
    obtain ⟨f, g, hf, hg, n, Δ, h0, hn, hflag, hstep⟩ := (plHomeomorphic_iff_exists_flag_sequence
      (finite_faces_cliqueComplex G) (finite_faces_cliqueComplex G') (isFlag_cliqueComplex_toPre G)
      (isFlag_cliqueComplex_toPre G')).1 h
    have hf' : Function.Injective f := fun x y h =>
      hf (G.cliqueComplex.singleton_mem x) (G.cliqueComplex.singleton_mem y) h
    have hg' : Function.Injective g := fun x y h =>
      hg (G'.cliqueComplex.singleton_mem x) (G'.cliqueComplex.singleton_mem y) h
    have hfin : ∀ i, (Δ (min i n)).faces.Finite := fun i => by
      have h1 : EdgeConnected False (Δ 0) (Δ (min i n)) :=
        .of_sequence (fun j hj => hstep j (by omega)) False.elim
      exact h1.finite_iff.1 (h0 ▸ finite_faces_map (finite_faces_cliqueComplex G) f)
    have hP : ∀ i, Finite {v | ({v} : Finset ℕ) ∈ Δ (min i n)} := fun i =>
      (finite_setOf_singleton_mem (hfin i)).to_subtype
    let e : ∀ i, {v | ({v} : Finset ℕ) ∈ Δ (min i n)} ≃ Fin (Nat.card
      {v | ({v} : Finset ℕ) ∈ Δ (min i n)}) := fun i => Finite.equivFin _
    let j : ∀ i, (vertexGraph (Δ (min i n))).comap (e i).symm ≃g vertexGraph (Δ (min i n)) :=
      fun i => SimpleGraph.Iso.comap (e i).symm _
    obtain ⟨i₀⟩ := nonempty_iso_vertexGraph_map hf' G
    obtain ⟨i₁⟩ := nonempty_iso_vertexGraph_map hg' G'
    refine ⟨n, fun i => Nat.card {v | ({v} : Finset ℕ) ∈ Δ (min i n)},
      fun i => (vertexGraph (Δ (min i n))).comap (e i).symm, ?_, ?_, fun i hi => ?_⟩
    · have h1 : Δ (min 0 n) = G.cliqueComplex.toPreAbstractSimplicialComplex.map f := by
        rw [Nat.zero_min, h0]
      exact ⟨i₀.trans ((j 0).trans (h1 ▸ SimpleGraph.Iso.refl)).symm⟩
    · have h1 : Δ (min n n) = G'.cliqueComplex.toPreAbstractSimplicialComplex.map g := by
        rw [Nat.min_self, hn]
      exact ⟨i₁.trans ((j n).trans (h1 ▸ SimpleGraph.Iso.refl)).symm⟩
    · have h1 := hstep i hi
      have h2 : i = min i n := by omega
      have h3 : i + 1 = min (i + 1) n := by omega
      have h4 : IsEdgeSubdivision (Δ (min i n)) (Δ (min (i + 1) n)) ∨
          IsEdgeSubdivision (Δ (min (i + 1) n)) (Δ (min i n)) := by
        rwa [← h2, ← h3]
      exact h4.imp
        (fun h => (h.isMiddleSubdivision (hflag _ (min_le_right _ _))).congr (j _).symm (j _).symm)
        (fun h => (h.isMiddleSubdivision (hflag _ (min_le_right _ _))).congr (j _).symm (j _).symm)
  · rintro ⟨t, N, H, ⟨e⟩, ⟨e'⟩, h⟩
    have key : ∀ i ≤ t, PLHomeomorphic (H 0).cliqueComplex.toPreAbstractSimplicialComplex
        (H i).cliqueComplex.toPreAbstractSimplicialComplex := by
      intro i hi
      induction i with
      | zero => exact .refl _
      | succ i ih =>
        refine (ih (by omega)).trans ?_
        rcases h i (by omega) with h | h
        exacts [h.plHomeomorphic, h.plHomeomorphic.symm]
    exact (plHomeomorphic_cliqueComplex_of_iso e).trans ((key t le_rfl).trans
      (plHomeomorphic_cliqueComplex_of_iso e').symm)

end Graphs

end TopComb.StellarMoves
