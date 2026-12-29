module

public import TopComb.GraphAsymptotics.LinkedWords
public import TopComb.GraphBraid.StarDecomposition

/-!
# The links between the stars of a graph

Let `Q` be a set of vertices of a graph `Γ` without vertices of degree two. The graph exploded at
`Q` is cut at the midpoints of all edges. The components are the stars of the vertices of degree at
least three outside `Q`, and the half-edges at the other vertices, which are intervals. A
configuration of labelled points gives a word for each interval and a multiset for each star, up to
isotopy. The midpoints of the edges are the links between these components: the edge `e` links the
components of the half-edges `(e, false)` and `(e, true)`.

The classes of linked components are the components of the graph exploded at `Q`. Hence the number
of classes with a multiset is `E^Q`, the number of the other classes is `Λ^Q`, and the cokernel of
the differences of the letter actions at the midpoints has the dimension `mapWordCount E^Q Λ^Q k`
for `k` labels.

If moreover two half-edges at a vertex `w` of `Q` are joined at `w`, then this is one more link. If
the half-edges belong to different edges, and if one of these edges is a component of its own of the
graph exploded at `Q`, then the number of classes without a multiset is smaller than `Λ^Q`.

## Main definitions

* `TopComb.Multigraph.StarWord`, `TopComb.Multigraph.StarSet`: the index sets of the words and of
  the multisets.
* `TopComb.Multigraph.starEnd`: the ends of the half-edges as ends of the components.
* `TopComb.Multigraph.starLinks`, `TopComb.Multigraph.starLinksAt`: the systems of links.

## Main results

* `TopComb.Multigraph.numWords_starLinks`, `TopComb.Multigraph.numSets_starLinks`: **the numbers of
  classes are `Λ^Q` and `E^Q`.**
* `TopComb.Multigraph.finrank_quotient_starLinks`: **the dimension of the cokernel.**
* `TopComb.Multigraph.numWords_starLinksAt_lt`: the bound for one more link at a vertex of `Q`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.Multigraph

open GraphAsymptotics

universe u v w

variable {V : Type u} {E : Type v} (Γ : Multigraph V E) (Q : Set V)

/-- The vertices of degree at least three outside `Q`. The stars of these vertices carry multisets.
-/
def IsStarCenter (v : V) : Prop := v ∉ Q ∧ 3 ≤ Γ.degree v

/-- **The index set of the words**: the half-edges at the vertices that belong to `Q` or have degree
at most two. -/
abbrev StarWord : Type v := {h : E × Bool // ¬Γ.IsStarCenter Q (Γ.ends h.1 h.2)}

/-- **The index set of the multisets**: the vertices of degree at least three outside `Q`. -/
abbrev StarSet : Type u := {v : V // Γ.IsStarCenter Q v}

open scoped Classical in
/-- **The ends of the half-edges.** The half-edge `h` leads from a vertex, its end `false`, to the
midpoint of an edge, its end `true`. If the vertex is the center of a star with a multiset, then
both ends are represented by this star; otherwise they are the two ends of the word of `h`. -/
def starEnd (h : E × Bool) (b : Bool) : ComponentEnd (Γ.StarWord Q) (Γ.StarSet Q) :=
  if hc : Γ.IsStarCenter Q (Γ.ends h.1 h.2) then .inr ⟨_, hc⟩ else .inl (⟨h, hc⟩, b)

variable {Γ Q}

theorem starEnd_of_isStarCenter {h : E × Bool} (hc : Γ.IsStarCenter Q (Γ.ends h.1 h.2)) (b : Bool) :
    Γ.starEnd Q h b = .inr ⟨_, hc⟩ := dite_eq_left hc

theorem starEnd_of_not_isStarCenter {h : E × Bool} (hc : ¬Γ.IsStarCenter Q (Γ.ends h.1 h.2))
    (b : Bool) : Γ.starEnd Q h b = .inl (⟨h, hc⟩, b) := dite_eq_right hc

theorem eq_of_starEnd_eq {h : E × Bool} {b : Bool} {z : Γ.StarWord Q × Bool}
    (hz : Γ.starEnd Q h b = .inl z) : z.1.1 = h ∧ z.2 = b := by
  by_cases hc : Γ.IsStarCenter Q (Γ.ends h.1 h.2)
  · rw [starEnd_of_isStarCenter hc] at hz
    cases hz
  · rw [starEnd_of_not_isStarCenter hc] at hz
    obtain rfl := Sum.inl_injective hz
    exact ⟨rfl, rfl⟩

theorem component_starEnd_eq (h : E × Bool) (b b' : Bool) :
    (Γ.starEnd Q h b).component = (Γ.starEnd Q h b').component := by
  by_cases hc : Γ.IsStarCenter Q (Γ.ends h.1 h.2)
  · rw [starEnd_of_isStarCenter hc, starEnd_of_isStarCenter hc]
  · rw [starEnd_of_not_isStarCenter hc, starEnd_of_not_isStarCenter hc]
    rfl

variable (Γ Q)

/-- **The links at the midpoints of the edges**: the edge `e` links the outer ends of its two
half-edges. -/
def starLinks : ComponentLinks (Γ.StarWord Q) (Γ.StarSet Q) E where
  ends e b := Γ.starEnd Q (e, b) true
  eq_of_ends_eq h h' :=
    Prod.ext_iff.1 ((eq_of_starEnd_eq h).1.symm.trans (eq_of_starEnd_eq h').1)

theorem starLinks_ends (e : E) (b : Bool) :
    (Γ.starLinks Q).ends e b = Γ.starEnd Q (e, b) true := rfl

variable {Γ Q}

theorem starEnd_false_ne (h : E × Bool) (z : Γ.StarWord Q × Bool)
    (hz : Γ.starEnd Q h false = .inl z) (e : E) (b : Bool) : (Γ.starLinks Q).ends e b ≠ .inl z :=
  fun h' => by
    have := (eq_of_starEnd_eq hz).2.symm.trans (eq_of_starEnd_eq h').2
    cases this

/-- The inner ends of the words are free, so the links have no circles. -/
theorem isOpen_starLinks : (Γ.starLinks Q).IsOpen := fun z =>
  Or.inr ⟨(z, false), rfl, starEnd_false_ne z.1 (z, false) (starEnd_of_not_isStarCenter z.2 false)⟩

/-! ### The classes of linked components -/

section Classes

/-- The class of the component of a half-edge depends only on the edge. -/
theorem classOf_starEnd_eq (e : E) (b b' c c' : Bool) :
    (Γ.starLinks Q).classOf (Γ.starEnd Q (e, b) c).component =
      (Γ.starLinks Q).classOf (Γ.starEnd Q (e, b') c').component := by
  rw [component_starEnd_eq _ c true, component_starEnd_eq _ c' true]
  exact ComponentLinks.classOf_component_eq (A := Γ.starLinks Q) e b b'

theorem exists_ends_eq_of_isStarCenter {v : V} (hv : Γ.IsStarCenter Q v) :
    ∃ h : E × Bool, Γ.ends h.1 h.2 = v := by
  obtain ⟨⟨x⟩, -⟩ := Nat.card_pos_iff.1 ((Nat.zero_lt_succ 2).trans_le hv.2)
  exact ⟨x.1, x.2⟩

variable [Finite E] (h2 : ∀ v, Γ.degree v ≠ 2)
include h2

/-- **The classes of linked components are the components of the graph exploded at `Q`.** -/
def starClassEquiv (Q : Set V) :
    Quot (Γ.starLinks Q).Rel ≃ (Γ.explode Q).edgeGraph.ConnectedComponent := by
  let f : Γ.StarWord Q ⊕ Γ.StarSet Q → (Γ.explode Q).edgeGraph.ConnectedComponent :=
    Sum.elim (fun z => (Γ.explode Q).edgeGraph.connectedComponentMk z.1.1)
      fun v => (Γ.explode Q).edgeGraph.connectedComponentMk
        (exists_ends_eq_of_isStarCenter v.2).choose.1
  have hf : ∀ h b, f (Γ.starEnd Q h b).component =
      (Γ.explode Q).edgeGraph.connectedComponentMk h.1 := by
    intro h b
    by_cases hc : Γ.IsStarCenter Q (Γ.ends h.1 h.2)
    · rw [starEnd_of_isStarCenter hc]
      have h3 := (exists_ends_eq_of_isStarCenter hc).choose_spec
      exact SimpleGraph.ConnectedComponent.eq.2 (reachable_explode h3 (h3.symm ▸ hc.1))
    · rw [starEnd_of_not_isStarCenter hc]
      rfl
  have h3 : ∀ k k', (Γ.starLinks Q).Rel k k' → f k = f k' := by
    rintro _ _ ⟨e, rfl, rfl⟩
    rw [starLinks_ends, starLinks_ends, hf, hf]
  let g : E → Quot (Γ.starLinks Q).Rel := fun e =>
    (Γ.starLinks Q).classOf (Γ.starEnd Q (e, false) true).component
  have h4 : ∀ e e', (Γ.explode Q).edgeGraph.Reachable e e' → g e = g e' := by
    rintro e e' ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a _ _ hadj _ ih =>
      obtain ⟨h5, b, b', h6, h7⟩ := edgeGraph_explode_adj.1 hadj
      rw [← ih]
      have h8 := two_le_degree h5 h6
      have h9 := h2 (Γ.ends a b)
      have hc : Γ.IsStarCenter Q (Γ.ends a b) := ⟨h7, by omega⟩
      refine (classOf_starEnd_eq _ _ b _ true).trans (.trans ?_ (classOf_starEnd_eq _ b' _ true _))
      rw [starEnd_of_isStarCenter hc, starEnd_of_isStarCenter (h := (_, b')) (h6 ▸ hc)]
      simp only [h6]
  have h5 : ∀ h : E × Bool, g h.1 = (Γ.starLinks Q).classOf (Γ.starEnd Q h true).component :=
    fun h => classOf_starEnd_eq _ _ h.2 _ _
  exact
    { toFun := Quot.lift f h3
      invFun := Quot.lift g h4
      left_inv := by
        rintro ⟨z | v⟩
        · refine (h5 z.1).trans ?_
          rw [starEnd_of_not_isStarCenter z.2]
          rfl
        · refine (h5 _).trans ?_
          have h6 := (exists_ends_eq_of_isStarCenter v.2).choose_spec
          rw [starEnd_of_isStarCenter (h6.symm ▸ v.2)]
          exact congrArg (fun v => (Γ.starLinks Q).classOf (.inr v)) (Subtype.ext h6)
      right_inv := by
        rintro ⟨e⟩
        exact hf _ _ }

theorem starClassEquiv_starEnd (h : E × Bool) (b : Bool) :
    starClassEquiv h2 Q ((Γ.starLinks Q).classOf (Γ.starEnd Q h b).component) =
      (Γ.explode Q).edgeGraph.connectedComponentMk h.1 := by
  rw [← Equiv.eq_symm_apply]
  exact classOf_starEnd_eq h.1 _ _ _ _

theorem isEssential_starClassEquiv (q : Quot (Γ.starLinks Q).Rel) :
    (Γ.starLinks Q).IsEssential q ↔ Γ.IsEssentialClass Q (starClassEquiv h2 Q q) := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨h, h3⟩ := exists_ends_eq_of_isStarCenter v.2
    have hc : Γ.IsStarCenter Q (Γ.ends h.1 h.2) := h3 ▸ v.2
    refine ⟨h.1, ⟨h.2, hc⟩, ?_⟩
    rw [← starClassEquiv_starEnd h2 h true, starEnd_of_isStarCenter hc]
    exact congrArg (fun v => starClassEquiv h2 Q ((Γ.starLinks Q).classOf (.inr v)))
      (Subtype.ext h3)
  · rintro ⟨e, ⟨b, hc⟩, h3⟩
    rw [← starClassEquiv_starEnd h2 (e, b) true] at h3
    refine ⟨⟨_, hc⟩, (starClassEquiv h2 Q).injective (.trans ?_ h3)⟩
    rw [starEnd_of_isStarCenter (h := (e, b)) hc]
    rfl

/-- **The number of classes of linked components without a multiset is `Λ^Q`.** -/
theorem numWords_starLinks (hV : ∀ v, ∃ e b, Γ.ends e b = v) (Q : Set V) :
    (Γ.starLinks Q).numWords = Γ.numInessential Q := by
  rw [numInessential_eq hV]
  exact Nat.card_congr ((starClassEquiv h2 Q).subtypeEquiv
    fun q => not_congr (isEssential_starClassEquiv h2 q))

/-- **The number of classes of linked components with a multiset is `E^Q`.** -/
theorem numSets_starLinks (hV : ∀ v, ∃ e b, Γ.ends e b = v) (Q : Set V) :
    (Γ.starLinks Q).numSets = Γ.numEssential Q := by
  rw [numEssential_eq hV]
  exact Nat.card_congr ((starClassEquiv h2 Q).subtypeEquiv (isEssential_starClassEquiv h2))

/-- **The dimension of the cokernel of the differences of the letter actions at the midpoints** of
the edges is `mapWordCount E^Q Λ^Q k` for a set of `k` labels. In Lemma 6.5 and
Proposition 3.10 of arXiv:2510.00201 this is the dimension of `H_0` of the configuration spaces of
the graph exploded at `Q`. -/
theorem finrank_quotient_starLinks [Finite V] {I : Type w} (R : Type*) [CommRing R] [Nontrivial R]
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) (Q : Set V) (c : Finset I) :
    finrank R ((WordsAndSets.Part (Γ.StarWord Q) (Γ.StarSet Q) c.val →₀ R) ⧸
      (Γ.starLinks Q).letterSubRange R c.val) =
      mapWordCount (Γ.numEssential Q) (Γ.numInessential Q) c.card := by
  rw [ComponentLinks.finrank_quotient_letterSub _ _ isOpen_starLinks, numWords_starLinks h2 hV,
    numSets_starLinks h2 hV]

end Classes

/-! ### One more link at a vertex -/

variable (Γ Q) in
/-- **The links at the midpoints of the edges and one more link** between the inner ends of two
different half-edges. If the two half-edges have the same vertex `w` in `Q`, then these are the
links for the graph in which the two half-edges remain connected at `w`. -/
def starLinksAt (h h' : E × Bool) (hne : h ≠ h') :
    ComponentLinks (Γ.StarWord Q) (Γ.StarSet Q) (Option E) :=
  (Γ.starLinks Q).addLink (Γ.starEnd Q h false) (Γ.starEnd Q h' false) (starEnd_false_ne h)
    (starEnd_false_ne h') fun _ hz hz' =>
      hne ((eq_of_starEnd_eq hz).1.symm.trans (eq_of_starEnd_eq hz').1)

theorem starLinksAt_ends_some {h h' : E × Bool} (hne : h ≠ h') (e : E) (b : Bool) :
    (Γ.starLinksAt Q h h' hne).ends (some e) b = Γ.starEnd Q (e, b) true := rfl

theorem starLinksAt_ends_none {h h' : E × Bool} (hne : h ≠ h') (b : Bool) :
    (Γ.starLinksAt Q h h' hne).ends none b = Γ.starEnd Q (bif b then h' else h) false := by
  cases b <;> rfl

/-- **The bound for one more link.** Let `Q' ⊆ Q` be sets of vertices, and let `h`, `h'` be
half-edges of different edges, such that the edge of `h` is a component without a vertex of degree
at least three of the graph exploded at `Q`. Then for the links of the graph exploded at `Q'` and
one more link between `h` and `h'` the number of classes without a multiset is smaller than `Λ^Q`.
With `exists_isIntervalEdge` this gives the bound in the proof of Lemma 6.8 of arXiv:2510.00201. -/
theorem numWords_starLinksAt_lt [Finite E] (h2 : ∀ v, Γ.degree v ≠ 2)
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) {Q Q' : Set V} (hQ : Q' ⊆ Q) {h h' : E × Bool}
    (hne : h'.1 ≠ h.1) (hi : Γ.IsIntervalEdge Q h.1) :
    (Γ.starLinksAt Q' h h' fun h1 => hne (congrArg Prod.fst h1.symm)).numWords <
      Γ.numInessential Q := by
  have := Finite.of_injective (fun z : Γ.StarWord Q' => z.1) Subtype.val_injective
  by_cases hi' : Γ.IsIntervalEdge Q' h.1
  · refine (ComponentLinks.numWords_addLink_lt _ _ _ ?_ fun h3 => ?_).trans_le
      ((numWords_starLinks h2 hV Q').trans_le (numInessential_mono hV hQ))
    · rw [isEssential_starClassEquiv h2, starClassEquiv_starEnd]
      rintro ⟨e, he, h3⟩
      rw [hi'.eq_of_reachable (SimpleGraph.ConnectedComponent.eq.1 h3).symm] at he
      exact (isIntervalEdge_iff h2 _).1 hi' he
    · have h4 := congrArg (starClassEquiv h2 Q') h3
      rw [starClassEquiv_starEnd, starClassEquiv_starEnd] at h4
      exact hne (hi'.eq_of_reachable (SimpleGraph.ConnectedComponent.eq.1 h4))
  · refine (ComponentLinks.numWords_addLink_le _ _ _).trans_lt
      ((numWords_starLinks h2 hV Q').trans_lt ?_)
    rw [numInessential_eq_card_isIntervalEdge hV h2, numInessential_eq_card_isIntervalEdge hV h2]
    exact Set.ncard_lt_ncard (s := {e | Γ.IsIntervalEdge Q' e}) (t := {e | Γ.IsIntervalEdge Q e})
      ⟨fun e he => IsIntervalEdge.mono hQ he, fun h3 => hi' (h3 hi)⟩ (Set.toFinite _)

end TopComb.Multigraph
