module

public import TopComb.GraphBraid.LabelledPatterns
public import TopComb.GraphBraid.PatternHomology
public import TopComb.GraphConfiguration.Leaves

/-!
# Configuration spaces of graphs and patterns with different labels

The poset of the patterns of `n` numbered points on a finite graph is isomorphic to the poset of the
patterns of labelled points in which each of `n` labels is used once. The patterns without a point
at a leaf correspond to the patterns in which exactly the ends of edges at the vertices of degree
different from one are allowed. So the homology of the space of `n` ordered points on a graph
without isolated vertices is the homology of this poset.

## Main definitions

* `TopComb.Multigraph.patternLabelIso`: the isomorphism of the posets.
* `TopComb.Multigraph.nonleafEnds`: the ends of edges at the vertices of degree different from one.
* `TopComb.Multigraph.orderedHomologyEquiv`: **the homology of the space of `n` ordered points on a
  graph as the homology of the poset of the patterns with `n` different labels.**

## Main results

* `TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_labelPart`: the space of `n` ordered
  points is homotopy equivalent to the order complex of this poset.
* `TopComb.Multigraph.degree_ne_zero`: a connected graph with an edge has no isolated vertex.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open TopComb.InverseBundle AlgebraicTopology
open scoped ContinuousMap Classical

universe u v

namespace TopComb.Multigraph

open VertexState ContentPattern

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

/-! ### From labels to numbers -/

section Existence

variable [Fintype V] [Fintype E]

theorem ContentPattern.nodup_fullWord {s : Γ.ContentPattern (Fin n)}
    (h : s.content = (Finset.univ : Finset (Fin n)).val) (e : E) : (s.fullWord e).Nodup := by
  have h1 : ∀ i a b, s.IsAt i a → s.IsAt i b → a = b := fun i a b ha hb =>
    (existsUnique_isAt h i).unique ha hb
  have h2 : ∀ (o : VertexState E (Fin n)) h, (o.moving h).Nodup := fun o h => by
    rcases o with _ | ⟨l, _ | m⟩
    · simp
    · simp
    · rw [moving_move]
      split_ifs <;> simp
  have h3 : (s.word e).Nodup := by
    have := Multiset.nodup_of_le (s.word_le_content e) (h ▸ Finset.nodup _)
    exact Multiset.coe_nodup.1 this
  refine List.nodup_append'.2 ⟨h2 _ _, List.nodup_append'.2 ⟨h3, h2 _ _, fun i hi hj => ?_⟩,
    fun i hi hj => ?_⟩
  · cases h1 i (.mid e) (.move e true) hi (mem_moving.1 hj)
  · rcases List.mem_append.1 hj with hj | hj
    · cases h1 i (.move e false) (.mid e) (mem_moving.1 hi) hj
    · cases h1 i (.move e false) (.move e true) (mem_moving.1 hi) (mem_moving.1 hj)

/-- Every pattern in which each of `n` labels is used once is a pattern of numbered points. -/
theorem Pattern.exists_pattern_isLabelling {s : Γ.ContentPattern (Fin n)}
    (h : s.content = (Finset.univ : Finset (Fin n)).val) : ∃ p : Γ.Pattern n, p.IsLabelling s := by
  choose a ha ha' using existsUnique_isAt h
  have hnd := nodup_fullWord h
  have hmem : ∀ i e, i ∈ s.fullWord e ↔ (a i).edge? = some e := fun i e => by
    rw [ContentPattern.mem_fullWord]
    exact ⟨fun ⟨b, hb, he⟩ => ha' i b hb ▸ he, fun he => ⟨_, ha i, he⟩⟩
  have hocc : ∀ i v, (a i).occ Γ = some v → ∃ k, s.state v = some (i, k) := fun i v hv => by
    have h1 := ha i
    cases h2 : a i with
    | rest u =>
      rw [h2] at hv h1
      cases hv
      exact ⟨_, h1⟩
    | move e b =>
      rw [h2] at hv h1
      cases hv
      exact ⟨_, h1⟩
    | mid e =>
      rw [h2] at hv
      cases hv
  let R : Fin n → Fin n → Prop := fun i j => ∃ e, i ∈ s.fullWord e ∧ j ∈ s.fullWord e ∧
    (s.fullWord e).idxOf i < (s.fullWord e).idxOf j
  have hR : ∀ i j e, i ∈ s.fullWord e → R i j → j ∈ s.fullWord e ∧
      (s.fullWord e).idxOf i < (s.fullWord e).idxOf j := by
    rintro i j e hi ⟨e', hi', hj, hij⟩
    obtain rfl : e = e' := Option.some_injective _
      (((hmem i e).1 hi).symm.trans ((hmem i e').1 hi'))
    exact ⟨hj, hij⟩
  refine ⟨{
    place := a
    lt := R
    exists_edge := fun i j ⟨e, hi, hj, _⟩ => ⟨e, (hmem i e).1 hi, (hmem j e).1 hj⟩
    irrefl := fun i ⟨e, _, _, hi⟩ => lt_irrefl _ hi
    trans := fun i j k ⟨e, hi, hj, hij⟩ hjk =>
      ⟨e, hi, (hR j k e hj hjk).1, hij.trans (hR j k e hj hjk).2⟩
    total := fun i j e hi hj hij => by
      rw [← hmem] at hi hj
      rcases lt_trichotomy ((s.fullWord e).idxOf i) ((s.fullWord e).idxOf j) with h1 | h1 | h1
      · exact Or.inl ⟨e, hi, hj, h1⟩
      · exact (hij ((List.idxOf_inj hi).1 h1)).elim
      · exact Or.inr ⟨e, hj, hi, h1⟩
    first := fun i j e hi hj hij => by
      have h1 := ha i
      rw [hi] at h1
      have h2 : s.fullWord e = i :: (s.word e ++ (s.state (Γ.ends e true)).moving (e, true)) := by
        rw [fullWord, show s.state (Γ.ends e false) = some (i, some (e, false)) from h1]
        simp
      refine ⟨e, (hmem i e).2 (by rw [hi]; rfl), (hmem j e).2 hj, ?_⟩
      rw [h2, List.idxOf_cons_self, List.idxOf_cons_ne _ hij.symm]
      exact Nat.succ_pos _
    last := fun i j e hi hj hij => by
      have h1 := ha i
      rw [hi] at h1
      have h2 : s.fullWord e =
          ((s.state (Γ.ends e false)).moving (e, false) ++ s.word e) ++ [i] := by
        rw [fullWord, show s.state (Γ.ends e true) = some (i, some (e, true)) from h1]
        simp
      have h3 := (hmem j e).2 hj
      refine ⟨e, h3, (hmem i e).2 (by rw [hi]; rfl), ?_⟩
      have h4 := hnd e
      rw [h2] at h3 h4 ⊢
      have h5 := (List.mem_append.1 h3).resolve_right fun h => hij (List.mem_singleton.1 h)
      have h6 := fun h => (List.nodup_append'.1 h4).2.2 h (List.mem_singleton_self i)
      rw [List.idxOf_append_of_mem h5, List.idxOf_append_of_notMem h6]
      exact (List.idxOf_lt_length_of_mem h5).trans_le (Nat.le_add_right _ _)
    occ_inj := fun i j v hi hj => by
      obtain ⟨k, hk⟩ := hocc i v hi
      obtain ⟨k', hk'⟩ := hocc j v hj
      rw [hk] at hk'
      cases hk'
      rfl }, fun i b => ⟨fun hb => (ha' i b hb).symm, fun hb => hb ▸ ha i⟩, fun e => ?_⟩
  refine List.pairwise_iff_getElem.2 fun x y hx hy hxy =>
    ⟨e, List.getElem_mem hx, List.getElem_mem hy, ?_⟩
  rwa [(hnd e).idxOf_getElem, (hnd e).idxOf_getElem]

theorem Pattern.IsLabelling.content_eq {p : Γ.Pattern n} {s : Γ.ContentPattern (Fin n)}
    (h : p.IsLabelling s) : s.content = (Finset.univ : Finset (Fin n)).val := by
  refine content_eq_univ (fun i => ⟨p.place i, (h.isAt_iff i _).2 rfl, fun a ha =>
    ((h.isAt_iff i a).1 ha).symm⟩) fun e => ?_
  have : Std.Irrefl p.lt := ⟨p.irrefl⟩
  exact (List.Pairwise.nodup (h.pairwise e)).sublist
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))

/-- The pattern of labelled points of a pattern of numbered points. -/
def Pattern.labelling (p : Γ.Pattern n) : Γ.ContentPattern (Fin n) := p.exists_isLabelling.choose

omit [Fintype V] [Fintype E] in
theorem Pattern.isLabelling_labelling (p : Γ.Pattern n) : p.IsLabelling p.labelling :=
  p.exists_isLabelling.choose_spec

omit [Fintype V] [Fintype E] in
theorem Pattern.labelling_le_labelling_iff {p q : Γ.Pattern n} :
    p.labelling ≤ q.labelling ↔ p ≤ q :=
  ⟨fun h => p.isLabelling_labelling.le_of_le q.isLabelling_labelling h,
    fun h => p.isLabelling_labelling.mono q.isLabelling_labelling h⟩

theorem Pattern.exists_labelling_eq {s : Γ.ContentPattern (Fin n)}
    (h : s.content = (Finset.univ : Finset (Fin n)).val) : ∃ p : Γ.Pattern n, p.labelling = s := by
  obtain ⟨p, hp⟩ := exists_pattern_isLabelling h
  exact ⟨p, le_antisymm (p.isLabelling_labelling.mono hp le_rfl)
    (hp.mono p.isLabelling_labelling le_rfl)⟩

/-- **The patterns of `n` numbered points are the patterns of labelled points** in which each of
`n` labels is used once. -/
def patternLabelIso (Γ : Multigraph V E) (n : ℕ) :
    Γ.Pattern n ≃o {s : Γ.ContentPattern (Fin n) |
      s.content = (Finset.univ : Finset (Fin n)).val} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun p => ⟨p.labelling, p.isLabelling_labelling.content_eq⟩)
      fun _ _ => Pattern.labelling_le_labelling_iff) fun ⟨_, hs⟩ =>
        (Pattern.exists_labelling_eq hs).imp fun _ hp => Subtype.ext hp

end Existence

/-! ### Patterns without points at the leaves -/

variable (Γ) in
/-- The ends of edges at the vertices of degree different from one. -/
def nonleafEnds : Set (E × Bool) := {h | Γ.degree (Γ.ends h.1 h.2) ≠ 1}

theorem Pattern.mem_leafFree_iff (hΓ : ∀ v, Γ.degree v ≠ 0) {p : Γ.Pattern n} :
    p ∈ Pattern.leafFree Γ n ↔ p.labelling.IsAllowed Γ.nonleafEnds := by
  have hp := p.isLabelling_labelling
  constructor
  · intro h v i k hk
    have h1 : Γ.degree v ≠ 1 := fun h1 =>
      h i v (hp.occ_iff.2 ⟨k, hk⟩) (isLeaf_iff_degree_eq_one.2 h1)
    obtain ⟨⟨⟨m, hm⟩⟩, -⟩ := Nat.card_ne_zero.1 (hΓ v)
    subst hm
    refine ⟨⟨m, h1, rfl⟩, fun h' hh => ?_⟩
    change Γ.degree _ ≠ 1
    rwa [p.labelling.ends_eq _ i h' (hh ▸ hk)]
  · intro h i v hv hl
    obtain ⟨k, hk⟩ := hp.occ_iff.1 hv
    obtain ⟨⟨m, hm, rfl⟩, -⟩ := h v i k hk
    exact hm (isLeaf_iff_degree_eq_one.1 hl)

/-- **A connected graph with an edge has no isolated vertex.** -/
theorem degree_ne_zero [Finite E] [ConnectedSpace Γ.Realization] [Nonempty E] (v : V) :
    Γ.degree v ≠ 0 := by
  intro h
  have h1 : ∀ e b, Γ.ends e b ≠ v := fun e b hb =>
    ((Nat.card_eq_zero.1 h).resolve_right fun h' => h'.not_finite inferInstance).elim
      ⟨(e, b), hb⟩
  have h2 : ∀ e t, Γ.char e t ≠ vertex v := fun e t ht => by
    by_cases h' : t ∈ Ioo (0 : ℝ) 1
    · exact char_ne_vertex h' v ht
    · rw [char_of_notMem h'] at ht
      exact h1 e _ (vertex_injective ht)
  have h3 : IsClopen {(vertex v : Γ.Realization)} := by
    refine ⟨⟨isOpen_iff.2 fun e => ?_⟩, isOpen_iff.2 fun e => ?_⟩
    · convert isOpen_univ
      exact eq_univ_of_forall fun t => h2 e t
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun t => h2 e t
  have h4 := h3.eq_univ ⟨_, rfl⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  exact h2 e 0 (h4.ge (mem_univ _))

section Homology

variable [Fintype V] [Fintype E]

/-- The patterns of numbered points without a point at a leaf. -/
def leafFreeLabelIso (hΓ : ∀ v, Γ.degree v ≠ 0) (n : ℕ) :
    Pattern.leafFree Γ n ≃o Γ.labelPart Γ.nonleafEnds n :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun p => ⟨p.1.labelling, p.1.isLabelling_labelling.content_eq,
      (Pattern.mem_leafFree_iff hΓ).1 p.2⟩) fun _ _ => Pattern.labelling_le_labelling_iff)
    fun ⟨s, hs, hs'⟩ => by
      obtain ⟨p, rfl⟩ := Pattern.exists_labelling_eq hs
      exact ⟨⟨p, (Pattern.mem_leafFree_iff hΓ).2 hs'⟩, rfl⟩

/-- **The space of `n` ordered points on a finite graph without isolated vertices is homotopy
equivalent to the order complex of the poset of the patterns with `n` different labels** in which
exactly the ends of edges at the vertices of degree different from one are allowed. -/
theorem nonempty_homotopyEquiv_orderComplex_labelPart (hΓ : ∀ v, Γ.degree v ≠ 0) (n : ℕ) :
    Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ
      (orderComplex (Γ.labelPart Γ.nonleafEnds n)).Realization) :=
  ⟨(nonempty_homotopyEquiv_orderComplex_leafFree Γ n).some.trans
    (Nerve.orderComplexHomeomorphOfOrderIso (leafFreeLabelIso hΓ n)).toHomotopyEquiv⟩

/-- **The homology of the space of `n` ordered points on a finite graph** without isolated vertices
is the homology of the poset of the patterns with `n` different labels in which exactly the ends of
edges at the vertices of degree different from one are allowed. -/
def orderedHomologyEquiv {V E : Type u} [Fintype V] [Fintype E] {Γ : Multigraph V E}
    (hΓ : ∀ v, Γ.degree v ≠ 0) (R : Type u) [CommRing R] (i n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (OrderedConfiguration Γ.Realization n)) ≃ₗ[R]
        orderHomology R i (Γ.labelPart Γ.nonleafEnds n) :=
  ((nonempty_homotopyEquiv_orderComplex_labelPart hΓ n).some.singularHomologyIso
    (ModuleCat.of R R) i).toLinearEquiv

end Homology

end TopComb.Multigraph
