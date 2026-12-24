module

public import TopComb.Graph.LoopGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Folds of graphs

For a relation `r` on `V`, in particular for the adjacency relation of a graph with or without
loops, a vertex `v` *folds* to a vertex `u ≠ v` if every neighbour of `v` is a neighbour of `u`
(`IsFold r u v`). Then the map `V → V ∖ {v}` that sends `v` to `u` and fixes all other elements is a
homomorphism, and the graph `G - v` is called a fold of `G`. The elements `u` with this property are
also called dominating, and iterated folds dismantlings.

* `inducedRel r S`: the relation on a set `S` of vertices.
* `IsFold.retraction`: the homomorphism from `r` to `inducedRel r {v}ᶜ`.
* `FoldRetraction i f`: homomorphisms `i : r' →r r` and `f : r →r r'` with `f ∘ i = id` such that
  `r a b` implies `r (i (f a)) b` and `r a (i (f b))`. For a fold, `i` is the inclusion and `f` the
  retraction (`IsFold.foldRetraction`).
* `isFold_iff_forall_rel`: if `v` has no loop, `v` folds to `u` if and only if the map that sends
  `v` to `u` and fixes all other vertices is a homomorphism. `not_isFold_eq_bool` shows that this
  needs the condition on loops.
* `FoldsTo r S T`: the set `T` of vertices arises from `S` by finitely many folds of the induced
  subgraphs.
* `foldsTo_edge_of_isTree`: a finite tree folds to each of its edges.
* `foldsTo_edge_cycleGraph_four`: so does the cycle with four vertices.
* `exists_foldsTo_compl_of_isAcyclic`: the complement of a finite forest `F` folds to a complete
  graph, whose vertices form an independent set of `F` of the maximal size.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 18.20 and Example
  18.21, p. 323.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V V' : Type*} {r : V → V → Prop} {r' : V' → V' → Prop}

/-! ### Induced relations -/

/-- The relation induced on a set of vertices. For a graph `G` this is the adjacency relation of the
subgraph induced by `S`. -/
abbrev inducedRel (r : V → V → Prop) (S : Set V) : S → S → Prop := fun a b => r a.1 b.1

theorem inducedRel_loopGraph (G : LoopGraph V) (S : Set V) :
    inducedRel G.Adj S = (G.induce S).Adj := rfl

theorem inducedRel_simpleGraph (G : SimpleGraph V) (S : Set V) :
    inducedRel G.Adj S = (G.induce S).Adj := rfl

variable (r) in
/-- The inclusion of a smaller set of vertices into a larger one. -/
def inducedRel.incl {S T : Set V} (h : T ⊆ S) : inducedRel r T →r inducedRel r S :=
  ⟨Set.inclusion h, fun h => h⟩

@[simp] theorem inducedRel.coe_incl {S T : Set V} (h : T ⊆ S) (x : T) :
    (inducedRel.incl r h x).1 = x.1 := rfl

theorem inducedRel.incl_injective {S T : Set V} (h : T ⊆ S) :
    Function.Injective (inducedRel.incl r h) := Set.inclusion_injective h

variable (r) in
/-- The inclusion of an induced relation. -/
def inducedRel.val (S : Set V) : inducedRel r S →r r := ⟨Subtype.val, fun h => h⟩

@[simp] theorem inducedRel.val_apply (S : Set V) (x : S) : inducedRel.val r S x = x.1 := rfl

variable (r) in
/-- The relation induced on the set of all vertices is the given one. -/
def inducedRel.univIso : inducedRel r Set.univ ≃r r where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

/-! ### Folds -/

/-- The vertex `v` folds to the vertex `u`: they are different, and every neighbour of `v` is a
neighbour of `u`. For a relation that is not symmetric this is required in both directions. -/
structure IsFold (r : V → V → Prop) (u v : V) : Prop where
  /-- The vertices are different. -/
  ne : u ≠ v
  /-- The outgoing neighbours of `v` are outgoing neighbours of `u`. -/
  left : ∀ w, r v w → r u w
  /-- The incoming neighbours of `v` are incoming neighbours of `u`. -/
  right : ∀ w, r w v → r w u

/-- For a graph, `v` folds to `u ≠ v` if and only if `N(v) ⊆ N(u)`. -/
theorem isFold_iff_of_symm [Std.Symm r] {u v : V} :
    IsFold r u v ↔ u ≠ v ∧ ∀ w, r v w → r u w :=
  ⟨fun h => ⟨h.ne, h.left⟩, fun h => ⟨h.1, h.2, fun w hw =>
    Std.Symm.symm _ _ (h.2 w (Std.Symm.symm _ _ hw))⟩⟩

/-- Homomorphisms `i : r' →r r` and `f : r →r r'` with `f ∘ i = id` such that `i ∘ f` is adjacent to
the identity in the following sense: in every related pair either element can be replaced with its
image under `i ∘ f`. The typical example is the retraction of a graph on a fold. -/
structure FoldRetraction (i : r' →r r) (f : r →r r') : Prop where
  /-- The map `f` is a left inverse of `i`. -/
  left_inv : ∀ x, f (i x) = x
  /-- The first element of a related pair can be replaced with its image under `i ∘ f`. -/
  rel_left : ∀ a b, r a b → r (i (f a)) b
  /-- The second element of a related pair can be replaced with its image under `i ∘ f`. -/
  rel_right : ∀ a b, r a b → r a (i (f b))

namespace IsFold

variable {u v : V}

theorem mem_compl (h : IsFold r u v) : u ∈ ({v}ᶜ : Set V) := h.ne

open Classical in
/-- The retraction of a graph on a fold: it sends `v` to `u` and fixes all other vertices. -/
noncomputable def retraction (h : IsFold r u v) : r →r inducedRel r {v}ᶜ where
  toFun x := if hx : x = v then ⟨u, h.ne⟩ else ⟨x, hx⟩
  map_rel' {a b} hab := by
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb
      simpa [inducedRel] using h.right _ (h.left _ hab)
    · subst ha
      simpa [inducedRel, hb] using h.left _ hab
    · subst hb
      simpa [inducedRel, ha] using h.right _ hab
    · simpa [inducedRel, ha, hb] using hab

theorem coe_retraction_self (h : IsFold r u v) : (h.retraction v).1 = u := by
  simp [retraction]

theorem coe_retraction_of_ne (h : IsFold r u v) {x : V} (hx : x ≠ v) :
    (h.retraction x).1 = x := by
  simp [retraction, hx]

/-- The retraction of a graph on a fold and the inclusion of the fold. -/
theorem foldRetraction (h : IsFold r u v) :
    FoldRetraction (inducedRel.val r {v}ᶜ) h.retraction where
  left_inv x := Subtype.ext (h.coe_retraction_of_ne x.2)
  rel_left a b hab := by
    rw [inducedRel.val_apply]
    by_cases ha : a = v
    · subst ha
      rw [h.coe_retraction_self]
      exact h.left b hab
    · rwa [h.coe_retraction_of_ne ha]
  rel_right a b hab := by
    rw [inducedRel.val_apply]
    by_cases hb : b = v
    · subst hb
      rw [h.coe_retraction_self]
      exact h.right a hab
    · rwa [h.coe_retraction_of_ne hb]

end IsFold

/-- **Folds and homomorphisms.** If `v ≠ u` has no loop, then `v` folds to `u` if and only if the
map that sends `v` to `u` and fixes all other vertices is a homomorphism. -/
theorem isFold_iff_forall_rel [DecidableEq V] {u v : V} (huv : u ≠ v) (hv : ¬ r v v) :
    IsFold r u v ↔ ∀ a b, r a b → r (Function.update id v u a) (Function.update id v u b) := by
  constructor
  · intro h a b hab
    have := h.retraction.map_rel hab
    have key (x : V) : Function.update id v u x = (h.retraction x).1 := by
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, h.coe_retraction_self]
      · rw [Function.update_of_ne hx, h.coe_retraction_of_ne hx, id]
    rw [key, key]
    exact this
  · intro h
    refine ⟨huv, fun w hw => ?_, fun w hw => ?_⟩
    · have hwv : w ≠ v := by
        rintro rfl
        exact hv hw
      simpa [Function.update_of_ne hwv] using h _ _ hw
    · have hwv : w ≠ v := by
        rintro rfl
        exact hv hw
      simpa [Function.update_of_ne hwv] using h _ _ hw

/-- If `v` has a loop, the map that sends `v` to `u` can be a homomorphism although `v` does not
fold to `u`: an example is the graph with two loops at two vertices and no other edge. -/
theorem not_isFold_eq_bool :
    (∀ a b : Bool, a = b → Function.update id false true a = Function.update id false true b) ∧
      ¬ IsFold (Eq : Bool → Bool → Prop) true false :=
  ⟨fun _ _ h => congrArg _ h, fun h => Bool.noConfusion (h.left false rfl)⟩

/-! ### Sequences of folds -/

/-- One fold: the set `T` arises from `S` by deleting an element `v` that folds, in the graph
induced by `S`, to another element of `S`. -/
def FoldStep (r : V → V → Prop) (S T : Set V) : Prop :=
  ∃ v ∈ S, ∃ u ∈ S, u ≠ v ∧ (∀ w ∈ S, r v w → r u w) ∧ (∀ w ∈ S, r w v → r w u) ∧ T = S \ {v}

/-- `FoldsTo r S T`: a finite sequence of folds leads from the graph induced by `S` to the graph
induced by `T`. -/
def FoldsTo (r : V → V → Prop) : Set V → Set V → Prop := Relation.ReflTransGen (FoldStep r)

theorem FoldStep.subset {S T : Set V} (h : FoldStep r S T) : T ⊆ S := by
  obtain ⟨v, -, u, -, -, -, -, rfl⟩ := h
  exact Set.sdiff_subset

theorem FoldsTo.subset {S T : Set V} (h : FoldsTo r S T) : T ⊆ S := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ h ih => exact h.subset.trans ih

/-- A fold of `r` is the first step of a sequence of folds that starts with all vertices. -/
theorem IsFold.foldsTo {u v : V} (h : IsFold r u v) : FoldsTo r Set.univ {v}ᶜ :=
  .single ⟨v, trivial, u, trivial, h.ne, fun w _ => h.left w, fun w _ => h.right w,
    Set.compl_eq_univ_sdiff _⟩

/-- The retraction for one step of a sequence of folds. -/
theorem FoldStep.exists_retraction {S T : Set V} (h : FoldStep r S T) :
    ∃ f : inducedRel r S →r inducedRel r T, FoldRetraction (inducedRel.incl r h.subset) f := by
  classical
  have hsub := h.subset
  obtain ⟨v, hv, u, hu, huv, h₁, h₂, rfl⟩ := h
  let g : S → (S \ {v} : Set V) := fun x => if hx : x.1 = v then ⟨u, hu, huv⟩ else ⟨x.1, x.2, hx⟩
  have hg₁ (x : S) (hx : x.1 = v) : (g x).1 = u := by simp [g, hx]
  have hg₂ (x : S) (hx : x.1 ≠ v) : (g x).1 = x.1 := by simp [g, hx]
  have left (a b : S) (hab : r a.1 b.1) : r (g a).1 b.1 := by
    by_cases ha : a.1 = v
    · rw [hg₁ a ha]
      exact h₁ b.1 b.2 (ha ▸ hab)
    · rwa [hg₂ a ha]
  have right (a b : S) (hab : r a.1 b.1) : r a.1 (g b).1 := by
    by_cases hb : b.1 = v
    · rw [hg₁ b hb]
      exact h₂ a.1 a.2 (hb ▸ hab)
    · rwa [hg₂ b hb]
  exact ⟨⟨g, fun {a b} hab => left a ⟨(g b).1, (g b).2.1⟩ (right a b hab)⟩,
    fun x => Subtype.ext (hg₂ _ x.2.2), left, right⟩

/-! ### Trees -/

section Tree

variable {G : SimpleGraph V}

/-- In a graph without cycles, a vertex has at most one neighbour that is closer to a given vertex
of its component. -/
theorem eq_of_adj_of_dist_add_one (hG : G.IsAcyclic) {a v w w' : V} (hav : G.Reachable a v)
    (hw : G.Adj v w) (hw' : G.Adj v w') (hd : G.dist a w + 1 = G.dist a v)
    (hd' : G.dist a w' + 1 = G.dist a v) : w = w' := by
  classical
  obtain ⟨p, hp, -⟩ := hav.exists_path_of_dist
  have key {x : V} (hx : G.Adj v x) (hdx : G.dist a x + 1 = G.dist a v) : x = p.penultimate := by
    obtain ⟨q, hq, hq'⟩ := (hav.trans hx.reachable).exists_path_of_dist
    refine hG.eq_penultimate_of_adj_end hp hx
      (hG.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hx fun hv => ?_)
    have h₁ := G.dist_le (q.takeUntil v hv)
    have h₂ := q.length_takeUntil_le_length hv
    omega
  exact (key hw hd).trans (key hw' hd').symm

/-- **A finite tree folds to each of its edges.** The vertices are removed in the order of
decreasing distance to one end of the edge. -/
theorem foldsTo_edge_of_isTree [Finite V] (hG : G.IsTree) {a b : V} (hab : G.Adj a b) :
    FoldsTo G.Adj Set.univ {a, b} := by
  -- sets of vertices that contain with a vertex the next one on the way to `a`
  suffices key : ∀ (n : ℕ) (S : Set V), S.ncard = n → {a, b} ⊆ S →
      (∀ v ∈ S, v ≠ a → ∃ p ∈ S, G.Adj v p ∧ G.dist a p + 1 = G.dist a v) →
      FoldsTo G.Adj S {a, b} by
    refine key _ Set.univ rfl (Set.subset_univ _) fun v _ hv => ?_
    obtain ⟨p, hp⟩ := (hG.connected a v).exists_walk_length_eq_dist
    have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
    refine ⟨p.penultimate, trivial, (p.adj_penultimate hnil).symm, ?_⟩
    have h₁ := G.dist_le p.dropLast
    have h₂ := hG.dist_eq_dist_add_one_of_adj a (p.adj_penultimate hnil)
    have h₃ : p.dropLast.length + 1 = p.length := p.length_dropLast_add_one hnil
    omega
  intro n
  induction n with
  | zero =>
    intro S hS haS
    have := (Set.ncard_eq_zero (Set.toFinite S)).1 hS
    exact absurd (haS (Set.mem_insert a _)) (this ▸ Set.notMem_empty a)
  | succ n ih =>
    intro S hS haS hpar
    by_cases hne : (S \ {a, b}).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      rw [Set.Subset.antisymm hne haS]
      exact .refl
    -- a vertex outside the edge at the maximal distance from `a`
    obtain ⟨v, ⟨hvS, hvab⟩, hmax⟩ :=
      Set.exists_max_image (S \ {a, b}) (G.dist a) (Set.toFinite _) hne
    have hva : v ≠ a := fun h => hvab (Or.inl h)
    have hvb : v ≠ b := fun h => hvab (Or.inr h)
    have hdb : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hab
    have hdv : 0 < G.dist a v := (hG.connected a v).pos_dist_of_ne hva.symm
    have hle : ∀ w ∈ S, G.dist a w ≤ G.dist a v := by
      intro w hw
      by_cases hwab : w ∈ ({a, b} : Set V)
      · rcases hwab with rfl | hwb
        · simp
        · rw [Set.mem_singleton_iff.1 hwb, hdb]
          exact hdv
      · exact hmax w ⟨hw, hwab⟩
    obtain ⟨p, hpS, hvp, hdp⟩ := hpar v hvS hva
    -- the only neighbour of `v` in `S` is `p`
    have hN : ∀ w ∈ S, G.Adj v w → w = p := by
      intro w hw hvw
      refine eq_of_adj_of_dist_add_one hG.isAcyclic (hG.connected a v) hvw hvp ?_ hdp
      have h₁ := hle w hw
      have h₂ := hG.dist_eq_dist_add_one_of_adj a hvw
      omega
    -- another neighbour of `p`
    obtain ⟨u, huS, huv, hpu⟩ : ∃ u ∈ S, u ≠ v ∧ G.Adj p u := by
      by_cases hpa : p = a
      · exact ⟨b, haS (by simp), hvb.symm, hpa ▸ hab⟩
      · obtain ⟨q, hqS, hpq, hdq⟩ := hpar p hpS hpa
        refine ⟨q, hqS, ?_, hpq⟩
        rintro rfl
        omega
    refine .head ⟨v, hvS, u, huS, huv, fun w hw hvw => hN w hw hvw ▸ hpu.symm,
      fun w hw hvw => hN w hw hvw.symm ▸ hpu, rfl⟩ (ih _ ?_ ?_ ?_)
    · have := Set.ncard_sdiff_singleton_add_one hvS (Set.toFinite S)
      omega
    · exact fun x hx => ⟨haS hx, fun h => hvab (h ▸ hx)⟩
    · rintro w ⟨hwS, hwv⟩ hwa
      obtain ⟨q, hqS, hwq, hdq⟩ := hpar w hwS hwa
      refine ⟨q, ⟨hqS, ?_⟩, hwq, hdq⟩
      rintro rfl
      have := hle w hwS
      omega

/-- **The cycle with four vertices folds to each of its edges.** -/
theorem foldsTo_edge_cycleGraph_four {a b : Fin 4} (hab : (SimpleGraph.cycleGraph 4).Adj a b) :
    FoldsTo (SimpleGraph.cycleGraph 4).Adj Set.univ {a, b} := by
  -- remove the vertex opposite to `a`, and then the one opposite to `b`
  have key : ∀ a b : Fin 4, (SimpleGraph.cycleGraph 4).Adj a b →
      (a ≠ a + 2 ∧ ∀ w, ((SimpleGraph.cycleGraph 4).Adj (a + 2) w →
        (SimpleGraph.cycleGraph 4).Adj a w)) ∧
      b + 2 ≠ a + 2 ∧ b ≠ a + 2 ∧ b ≠ b + 2 ∧
      (∀ w, w ≠ a + 2 → ((SimpleGraph.cycleGraph 4).Adj (b + 2) w →
        (SimpleGraph.cycleGraph 4).Adj b w)) ∧
      ∀ w, (w = a ∨ w = b) ↔ (w ≠ a + 2 ∧ w ≠ b + 2) := by
    decide
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅, h₆, h₇⟩ := key a b hab
  refine .head ⟨a + 2, trivial, a, trivial, h₁, fun w _ => h₂ w, fun w _ hw => (h₂ w hw.symm).symm,
    rfl⟩ (.single ⟨b + 2, ⟨trivial, h₃⟩, b, ⟨trivial, h₄⟩, h₅, fun w hw => h₆ w hw.2,
      fun w hw h => (h₆ w hw.2 h.symm).symm, ?_⟩)
  ext w
  simpa using h₇ w

/-- **The complement of a finite forest folds to a complete graph** on an independent set of the
forest that is as large as possible: if an edge is left, then the forest has a vertex `v` with only
one neighbour `w`, and in the complement `w` folds to `v`. -/
theorem exists_foldsTo_compl_of_isAcyclic [Finite V] (hG : G.IsAcyclic) :
    ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧ FoldsTo Gᶜ.Adj Set.univ I := by
  classical
  suffices key : ∀ (n : ℕ) (S : Finset V), #S = n → ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧
      (∀ J ⊆ S, G.IsIndepSet (J : Set V) → #J ≤ #I) ∧ FoldsTo Gᶜ.Adj S I by
    have := Fintype.ofFinite V
    obtain ⟨I, -, hI, hmax, hfold⟩ := key _ univ rfl
    obtain ⟨J, hJ⟩ := G.exists_isNIndepSet_indepNum
    refine ⟨I, ⟨hI, le_antisymm hI.card_le_indepNum ?_⟩, by simpa using hfold⟩
    exact hJ.card_eq ▸ hmax J (subset_univ J) hJ.isIndepSet
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨S, Subset.rfl, ?_, fun J hJ _ => card_le_card hJ, .refl⟩
    simp [card_eq_zero.1 hS]
  | succ n ih =>
    intro S hS
    by_cases hind : G.IsIndepSet (S : Set V)
    · exact ⟨S, Subset.rfl, hind, fun J hJ _ => card_le_card hJ, .refl⟩
    -- a vertex `v` of `S` with exactly one neighbour `w` in `S`
    obtain ⟨v, hv, w, hw, hvw, huniq⟩ : ∃ v ∈ S, ∃ w ∈ S, G.Adj v w ∧
        ∀ x ∈ S, G.Adj v x → x = w := by
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hind
      push Not at hind
      obtain ⟨a, ha, b, hb, -, hab⟩ := hind
      let H := G.induce (S : Set V)
      have hH : H.IsAcyclic := hG.induce _
      let a' : (S : Set V) := ⟨a, ha⟩
      let b' : (S : Set V) := ⟨b, hb⟩
      have hab' : H.Adj a' b' := hab
      obtain ⟨v, hv, hmax⟩ := Set.exists_max_image {v | H.Reachable a' v} (H.dist a')
        (Set.toFinite _) ⟨a', .refl _⟩
      have hdv : 0 < H.dist a' v := by
        have := hmax b' hab'.reachable
        rw [SimpleGraph.dist_eq_one_iff_adj.2 hab'] at this
        exact this
      have hva : a' ≠ v := by
        rintro h
        rw [← h, SimpleGraph.dist_self] at hdv
        exact hdv.false
      obtain ⟨p⟩ := hv.symm
      have hvw := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hva.symm)
      have hd {x : (S : Set V)} (hx : H.Adj v x) : H.dist a' x + 1 = H.dist a' v := by
        have h₁ := hH.dist_eq_dist_add_one_of_adj_of_reachable a' hx hv
        have h₂ := hmax x (hv.trans hx.reachable)
        omega
      refine ⟨v.1, v.2, p.snd.1, p.snd.2, hvw, fun x hx hvx => ?_⟩
      have hvx' : H.Adj v ⟨x, hx⟩ := hvx
      exact congrArg Subtype.val (eq_of_adj_of_dist_add_one hH hv hvx' hvw (hd hvx') (hd hvw))
    obtain ⟨I, hIS, hI, hmax, hfold⟩ := ih (S.erase w) (by rw [card_erase_of_mem hw, hS]; rfl)
    refine ⟨I, hIS.trans (erase_subset _ _), hI, fun J hJ hJi => ?_, ?_⟩
    · by_cases hwJ : w ∈ J
      · -- replace `w` with `v`
        have hvJ : v ∉ J.erase w := fun h => hJi (mem_coe.2 (mem_of_mem_erase h)) (mem_coe.2 hwJ)
          hvw.ne hvw
        have := hmax (insert v (J.erase w)) ?_ ?_
        · rwa [card_insert_of_notMem hvJ, card_erase_add_one hwJ] at this
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact mem_erase.2 ⟨hvw.ne, hv⟩
          · exact erase_subset_erase _ hJ hx
        · have hsym : ∀ x ∈ J.erase w, ¬ G.Adj v x := fun x hx hvx =>
            (mem_erase.1 hx).1 (huniq x (hJ (mem_of_mem_erase hx)) hvx)
          intro x hx y hy hxy
          rcases mem_insert.1 (mem_coe.1 hx) with hx' | hx' <;>
            rcases mem_insert.1 (mem_coe.1 hy) with hy' | hy'
          · exact (hxy (hx'.trans hy'.symm)).elim
          · exact hx' ▸ hsym y hy'
          · exact fun h => hsym x hx' (hy' ▸ h.symm)
          · exact hJi (mem_of_mem_erase hx') (mem_of_mem_erase hy') hxy
      · exact hmax J (fun x hx => mem_erase.2 ⟨fun h => hwJ (h ▸ hx), hJ hx⟩) hJi
    · have hstep : ∀ x ∈ (S : Set V), Gᶜ.Adj w x → Gᶜ.Adj v x := by
        intro x hx hwx
        rw [SimpleGraph.compl_adj] at hwx ⊢
        refine ⟨?_, fun hvx => hwx.1 (huniq x hx hvx).symm⟩
        rintro rfl
        exact hwx.2 hvw.symm
      refine .head ⟨w, hw, v, hv, hvw.ne, hstep, fun x hx h => (hstep x hx h.symm).symm, rfl⟩ ?_
      rwa [coe_erase] at hfold

end Tree

end TopComb
