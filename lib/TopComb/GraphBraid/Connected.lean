module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TopComb.GraphBraid.BraidGroup
public import TopComb.GraphConfiguration.Star

/-!
# Connectedness of configuration spaces of graphs

Let `Γ` be a connected finite graph with at least one edge. The space of `n` unordered points on `Γ`
is path-connected. If `Γ` has a vertex of degree at least three, then the space of `n` ordered
points is path-connected as well; in particular every permutation of the points is the permutation
of a braid, and the pure braid group has index `n!` in the braid group.

For the proof all points are moved to a fixed edge: a point next to an end of an edge can pass to
every other edge at this end. If the fixed edge ends at a vertex of degree at least three, the
points then lie in a star, and the space of ordered points on a star with at least three legs is
path-connected.

An edge is needed in the first statement: on a graph that is a single vertex there is no
configuration of two points. On an interval and on a circle the space of ordered points is not
path-connected for `n = 2` and `n = 3`, respectively.

## Main results

* `TopComb.Multigraph.pathConnectedSpace_unorderedPoints`: **the space of unordered points on a
  connected graph is path-connected.**
* `TopComb.Multigraph.pathConnectedSpace_orderedPoints`: **the space of ordered points on a
  connected graph with a vertex of degree at least three is path-connected.**
* `TopComb.Multigraph.braidPerm_surjective_of_degree`: the braid group of such a graph maps onto the
  symmetric group.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb.InverseBundle

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

/-! ### The graph of the edges -/

variable (Γ) in
/-- Two edges are neighbours if they have a common vertex. -/
def edgeGraph : SimpleGraph E where
  Adj e e' := e ≠ e' ∧ ∃ b b', Γ.ends e b = Γ.ends e' b'
  symm := ⟨fun _ _ ⟨h, b, b', h'⟩ => ⟨h.symm, b', b, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a connected graph every vertex is a vertex of an edge that is reachable from a fixed edge. -/
theorem exists_reachable_edgeGraph [ConnectedSpace Γ.Realization] (e₀ : E) :
    (∀ v, ∃ e b, Γ.ends e b = v) ∧ ∀ e, Γ.edgeGraph.Reachable e e₀ := by
  let U : Set Γ.Realization := {x | match x with
    | .vertex v => ∃ e b, Γ.edgeGraph.Reachable e e₀ ∧ Γ.ends e b = v
    | .edge e _ => Γ.edgeGraph.Reachable e e₀}
  have h1 : ∀ e b, Realization.vertex (Γ.ends e b) ∈ U ↔ Γ.edgeGraph.Reachable e e₀ :=
      fun e b => by
    change (∃ e' b', Γ.edgeGraph.Reachable e' e₀ ∧ Γ.ends e' b' = Γ.ends e b) ↔ _
    refine ⟨fun ⟨e', b', h, h'⟩ => ?_, fun h => ⟨e, b, h, rfl⟩⟩
    by_cases he : e = e'
    · rwa [he]
    · exact (SimpleGraph.Adj.reachable (G := Γ.edgeGraph)
        (show e ≠ e' ∧ _ from ⟨he, b, b', h'.symm⟩)).trans h
  have h2 : ∀ e t, Γ.char e t ∈ U ↔ Γ.edgeGraph.Reachable e e₀ := fun e t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [char_of_mem ht]
      exact Iff.rfl
    · rw [char_of_notMem ht]
      exact h1 _ _
  have h3 : IsClopen U := by
    refine ⟨⟨isOpen_iff.2 fun e => ?_⟩, isOpen_iff.2 fun e => ?_⟩
    · rw [show Γ.char e ⁻¹' Uᶜ = {_t | ¬Γ.edgeGraph.Reachable e e₀} from
        Set.ext fun t => not_congr (h2 e t)]
      exact isOpen_const
    · rw [show Γ.char e ⁻¹' U = {_t | Γ.edgeGraph.Reachable e e₀} from Set.ext (h2 e)]
      exact isOpen_const
  have h4 : U = univ := h3.eq_univ ⟨Γ.char e₀ 0, (h2 e₀ 0).2 .rfl⟩
  refine ⟨fun v => ?_, fun e => (h2 e 0).1 (h4 ▸ mem_univ _)⟩
  obtain ⟨e, b, -, h⟩ : (.vertex v : Γ.Realization) ∈ U := h4 ▸ mem_univ _
  exact ⟨e, b, h⟩

/-! ### Patterns with heights -/

/-- The conditions on places and heights that give a pattern. -/
structure IsArrangement (Γ : Multigraph V E) (a : Fin n → Place V E) (s : Fin n → ℝ) : Prop where
  ne : ∀ i j e, (a i).edge? = some e → (a j).edge? = some e → i ≠ j → s i ≠ s j
  first : ∀ i j e, a i = .move e false → (a j).edge? = some e → j ≠ i → s i < s j
  last : ∀ i j e, a i = .move e true → (a j).edge? = some e → j ≠ i → s j < s i
  occ_inj : ∀ i j v, (a i).occ Γ = some v → (a j).occ Γ = some v → i = j

variable {a a' : Fin n → Place V E} {s s' : Fin n → ℝ}

/-- The pattern given by places and by the heights of the points on their edges. -/
def IsArrangement.pattern (h : IsArrangement Γ a s) : Γ.Pattern n where
  place := a
  lt i j := (∃ e, (a i).edge? = some e ∧ (a j).edge? = some e) ∧ s i < s j
  exists_edge _ _ h := h.1
  irrefl _ h := lt_irrefl _ h.2
  trans := by
    rintro i j k ⟨⟨e, h1, h2⟩, h3⟩ ⟨⟨e', h4, h5⟩, h6⟩
    rw [h2] at h4
    cases h4
    exact ⟨⟨e, h1, h5⟩, h3.trans h6⟩
  total i j e hi hj hij := (h.ne i j e hi hj hij).lt_or_gt.imp (fun h => ⟨⟨e, hi, hj⟩, h⟩)
    fun h => ⟨⟨e, hj, hi⟩, h⟩
  first i j e hi hj hij := ⟨⟨e, by rw [hi]; rfl, hj⟩, h.first i j e hi hj hij⟩
  last i j e hi hj hij := ⟨⟨e, hj, by rw [hi]; rfl⟩, h.last i j e hi hj hij⟩
  occ_inj := h.occ_inj

theorem IsArrangement.pattern_le (h : IsArrangement Γ a s) (h' : IsArrangement Γ a' s)
    (haa' : ∀ i, (a i).IsFace Γ (a' i)) : h.pattern ≤ h'.pattern := by
  refine ⟨haa', fun i j => ⟨fun ⟨⟨e, hi, hj⟩, hs⟩ => ?_, fun ⟨⟨⟨e, hi, hj⟩, hs⟩, hi', hj'⟩ => ?_⟩⟩
  · exact ⟨⟨⟨e, (haa' i).edge?_eq hi, (haa' j).edge?_eq hj⟩, hs⟩, ne_of_eq_of_ne hi (by simp),
      ne_of_eq_of_ne hj (by simp)⟩
  · obtain ⟨e₁, h1⟩ := Option.ne_none_iff_exists'.1 hi'
    obtain ⟨e₂, h2⟩ := Option.ne_none_iff_exists'.1 hj'
    have h3 := (haa' i).edge?_eq h1
    have h4 := (haa' j).edge?_eq h2
    rw [hi] at h3
    rw [hj] at h4
    cases h3
    cases h4
    exact ⟨⟨e, h1, h2⟩, hs⟩

/-- Every pattern is given by heights. -/
theorem Pattern.exists_arrangement (p : Γ.Pattern n) :
    ∃ (s : Fin n → ℝ) (h : IsArrangement Γ p.place s), h.pattern = p := by
  classical
  let c : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => p.lt j i
  have hc : ∀ i j, p.lt i j → (c i).card < (c j).card := fun i j h => by
    refine Finset.card_lt_card ⟨fun k hk => ?_, fun h' => ?_⟩
    · simp only [c, Finset.mem_filter_univ] at hk ⊢
      exact p.trans _ _ _ hk h
    · have : i ∈ c i := h' (by simpa [c] using h)
      simp only [c, Finset.mem_filter_univ] at this
      exact p.irrefl i this
  let s : Fin n → ℝ := fun i => (c i).card
  have hs : ∀ i j, p.lt i j → s i < s j := fun i j h => Nat.cast_lt.2 (hc i j h)
  refine ⟨s, ⟨fun i j e hi hj hij => ?_, fun i j e hi hj hij => hs _ _ (p.first i j e hi hj hij),
    fun i j e hi hj hij => hs _ _ (p.last i j e hi hj hij), p.occ_inj⟩, ?_⟩
  · exact (p.total i j e hi hj hij).elim (fun h => (hs _ _ h).ne) fun h => (hs _ _ h).ne'
  · refine Pattern.ext rfl fun i j => ⟨fun ⟨⟨e, hi, hj⟩, h⟩ => ?_, fun h => ⟨p.exists_edge _ _ h,
      hs _ _ h⟩⟩
    have hij : i ≠ j := fun h' => lt_irrefl _ (h' ▸ h)
    exact (p.total i j e hi hj hij).resolve_right fun h' => lt_asymm h (hs _ _ h')

/-! ### Linked patterns -/

/-- Two patterns are linked if they are joined by a chain of comparable patterns. -/
abbrev Pattern.Linked (p q : Γ.Pattern n) : Prop := Relation.EqvGen (· ≤ ·) p q

/-- A resting point can pass to the interior of every edge at its vertex. -/
theorem IsArrangement.exists_leave_vertex (h : IsArrangement Γ a s) (ha : ∀ i e b, a i ≠ .move e b)
    {i : Fin n} {e : E} {b : Bool} (hi : a i = .rest (Γ.ends e b)) :
    ∃ (u : ℝ) (h' : IsArrangement Γ (Function.update a i (.mid e)) (Function.update s i u)),
      Pattern.Linked h.pattern h'.pattern := by
  obtain ⟨u, hu⟩ : ∃ u, (b = false → ∀ j, u < s j) ∧ (b = true → ∀ j, s j < u) := by
    cases b
    · obtain ⟨u, hu⟩ := (Set.finite_range s).bddBelow
      exact ⟨u - 1, fun _ j => by linarith [hu (mem_range_self j)], fun h => by cases h⟩
    · obtain ⟨u, hu⟩ := (Set.finite_range s).bddAbove
      exact ⟨u + 1, fun h => (by cases h), fun _ j => by linarith [hu (mem_range_self j)]⟩
  have hu' : ∀ j, s j ≠ u := fun j => by
    cases b
    exacts [(hu.1 rfl j).ne', (hu.2 rfl j).ne]
  have hoc : ∀ j v, j ≠ i → (a j).occ Γ = some v → v ≠ Γ.ends e b := fun j v hj h1 h2 =>
    hj (h.occ_inj j i v h1 (by rw [hi, h2]; rfl))
  have hs : ∀ j, j ≠ i → Function.update s i u j = s j := fun j hj =>
    Function.update_of_ne hj _ _
  -- the pattern in which the point moves along the edge
  have hm : IsArrangement Γ (Function.update a i (.move e b)) (Function.update s i u) := by
    refine ⟨fun j k e' hj hk hjk => ?_, fun j k e' hj hk hjk => ?_, fun j k e' hj hk hjk => ?_,
      fun j k v hj hk => ?_⟩
    · rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self, hs k hjk.symm]
        exact (hu' k).symm
      · rcases eq_or_ne k i with rfl | hk'
        · rw [Function.update_self, hs j hjk]
          exact hu' j
        · rw [Function.update_of_ne hj'] at hj
          rw [Function.update_of_ne hk'] at hk
          rw [hs j hj', hs k hk']
          exact h.ne j k e' hj hk hjk
    · rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self] at hj
        cases hj
        rw [Function.update_self, hs k hjk]
        exact hu.1 rfl k
      · rw [Function.update_of_ne hj'] at hj
        exact absurd hj (ha j e' _)
    · rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self] at hj
        cases hj
        rw [Function.update_self, hs k hjk]
        exact hu.2 rfl k
      · rw [Function.update_of_ne hj'] at hj
        exact absurd hj (ha j e' _)
    · rcases eq_or_ne j i with rfl | hj' <;> rcases eq_or_ne k j with rfl | hk'
      · rfl
      · rw [Function.update_self] at hj
        rw [Function.update_of_ne hk'] at hk
        cases hj
        exact absurd rfl (hoc k _ hk' hk)
      · rfl
      · rw [Function.update_of_ne hj'] at hj
        rcases eq_or_ne k i with rfl | hk'
        · rw [Function.update_self] at hk
          cases hk
          exact absurd rfl (hoc j _ hj' hj)
        · rw [Function.update_of_ne hk'] at hk
          exact h.occ_inj j k v hj hk
  have h0 : IsArrangement Γ a (Function.update s i u) := by
    have hne : ∀ j e', (a j).edge? = some e' → j ≠ i := fun j e' hj h' => by
      rw [h', hi] at hj
      cases hj
    refine ⟨fun j k e' hj hk hjk => ?_, fun j k e' hj => absurd hj (ha j e' _),
      fun j k e' hj => absurd hj (ha j e' _), h.occ_inj⟩
    rw [hs j (hne j e' hj), hs k (hne k e' hk)]
    exact h.ne j k e' hj hk hjk
  have h1 : IsArrangement Γ (Function.update a i (.mid e)) (Function.update s i u) := by
    have he : ∀ j e', (Function.update a i (.mid e) j).edge? = some e' →
        (Function.update a i (.move e b) j).edge? = some e' := fun j e' hj => by
      rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self] at hj ⊢
        exact hj
      · rw [Function.update_of_ne hj'] at hj ⊢
        exact hj
    have hmv : ∀ j e' b', Function.update a i (.mid e) j ≠ .move e' b' := fun j e' b' => by
      rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self]
        exact fun h => by cases h
      · rw [Function.update_of_ne hj']
        exact ha j e' b'
    refine ⟨fun j k e' hj hk hjk => hm.ne j k e' (he _ _ hj) (he _ _ hk) hjk,
      fun j k e' hj => absurd hj (hmv j e' _), fun j k e' hj => absurd hj (hmv j e' _),
      fun j k v hj hk => ?_⟩
    have ho : ∀ j, (Function.update a i (.mid e) j).occ Γ = some v → (a j).occ Γ = some v := by
      intro j hj
      rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self] at hj
        cases hj
      · rwa [Function.update_of_ne hj'] at hj
    exact h.occ_inj j k v (ho j hj) (ho k hk)
  refine ⟨u, h1, ?_⟩
  have h2 : h.pattern = h0.pattern := by
    refine Pattern.ext rfl fun j k => and_congr_right fun ⟨e', hj, hk⟩ => ?_
    have hne : ∀ j, (a j).edge? = some e' → j ≠ i := fun j hj h' => by
      rw [h', hi] at hj
      cases hj
    rw [hs j (hne j hj), hs k (hne k hk)]
  rw [h2]
  refine .trans _ hm.pattern _ (.rel _ _ (h0.pattern_le hm fun j => ?_))
    (.symm _ _ (.rel _ _ (h1.pattern_le hm fun j => ?_)))
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, hi]
      exact Or.inr ⟨e, b, rfl, Or.inl rfl⟩
    · rw [Function.update_of_ne hj]
      exact .refl _
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
      exact Or.inr ⟨e, b, rfl, Or.inr rfl⟩
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact .refl _

/-- The arrangement of points in the interiors of edges. -/
theorem isArrangement_mid_iff {c : Fin n → E} :
    IsArrangement Γ (fun i => .mid (c i)) s ↔ ∀ i j, i ≠ j → c i = c j → s i ≠ s j := by
  refine ⟨fun h i j hij hc => h.ne i j (c i) rfl (by rw [hc]; rfl) hij, fun h => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j e hi hj hij
    cases hi
    exact h i j hij (Option.some.inj hj).symm
  · intro i j e hi
    cases hi
  · intro i j e hi
    cases hi
  · intro i j v hi
    cases hi

/-- The point that is next to an end of an edge can pass to the vertex. -/
theorem IsArrangement.exists_enter_vertex {c : Fin n → E}
    (h : IsArrangement Γ (fun i => .mid (c i)) s) {i : Fin n} {b : Bool}
    (hf : b = false → ∀ j, j ≠ i → c j = c i → s i < s j)
    (hl : b = true → ∀ j, j ≠ i → c j = c i → s j < s i) :
    ∃ h' : IsArrangement Γ (Function.update (fun i => .mid (c i)) i (.rest (Γ.ends (c i) b))) s,
      Pattern.Linked h.pattern h'.pattern := by
  have hed : ∀ j e, (Function.update (fun i => Place.mid (c i)) i (.move (c i) b) j :
      Place V E).edge? = some e → c j = e := fun j e hj => by
    rcases eq_or_ne j i with rfl | hj'
    · rw [Function.update_self] at hj
      exact Option.some.inj hj
    · rw [Function.update_of_ne hj'] at hj
      exact Option.some.inj hj
  have hmv : ∀ j e b', (Function.update (fun i => Place.mid (c i)) i (.move (c i) b) j :
      Place V E) = .move e b' → j = i ∧ e = c i ∧ b' = b := fun j e b' hj => by
    rcases eq_or_ne j i with rfl | hj'
    · rw [Function.update_self] at hj
      cases hj
      exact ⟨rfl, rfl, rfl⟩
    · rw [Function.update_of_ne hj'] at hj
      cases hj
  have hoc : ∀ (a : Place V E) j v,
      (Function.update (fun i => Place.mid (c i)) i a j).occ Γ = some v → j = i :=
    fun a j v hj => by
      by_contra hj'
      rw [Function.update_of_ne hj'] at hj
      cases hj
  have hm : IsArrangement Γ (Function.update (fun i => .mid (c i)) i (.move (c i) b)) s := by
    refine ⟨fun j k e hj hk hjk => ?_, fun j k e hj hk hjk => ?_, fun j k e hj hk hjk => ?_,
      fun j k v hj hk => (hoc _ j v hj).trans (hoc _ k v hk).symm⟩
    · exact isArrangement_mid_iff.1 h j k hjk ((hed j e hj).trans (hed k e hk).symm)
    · obtain ⟨rfl, rfl, hb⟩ := hmv j e _ hj
      exact hf hb.symm k hjk (hed k _ hk)
    · obtain ⟨rfl, rfl, hb⟩ := hmv j e _ hj
      exact hl hb.symm k hjk (hed k _ hk)
  have h0 : IsArrangement Γ
      (Function.update (fun i => .mid (c i)) i (.rest (Γ.ends (c i) b))) s := by
    have he : ∀ j e, (Function.update (fun i => Place.mid (c i)) i (.rest (Γ.ends (c i) b)) j :
        Place V E).edge? = some e → c j = e := fun j e hj => by
      rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self] at hj
        cases hj
      · rw [Function.update_of_ne hj'] at hj
        exact Option.some.inj hj
    have hmv : ∀ j e b', (Function.update (fun i => Place.mid (c i)) i (.rest (Γ.ends (c i) b)) j :
        Place V E) ≠ .move e b' := fun j e b' hj => by
      rcases eq_or_ne j i with rfl | hj'
      · rw [Function.update_self] at hj
        cases hj
      · rw [Function.update_of_ne hj'] at hj
        cases hj
    exact ⟨fun j k e hj hk hjk => isArrangement_mid_iff.1 h j k hjk ((he j e hj).trans
      (he k e hk).symm), fun j k e hj => absurd hj (hmv _ _ _),
      fun j k e hj => absurd hj (hmv _ _ _),
      fun j k v hj hk => (hoc _ j v hj).trans (hoc _ k v hk).symm⟩
  refine ⟨h0, .trans _ hm.pattern _ (.rel _ _ (h.pattern_le hm fun j => ?_))
    (.symm _ _ (.rel _ _ (h0.pattern_le hm fun j => ?_)))⟩ <;> rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    exact Or.inr ⟨_, b, rfl, Or.inr rfl⟩
  · rw [Function.update_of_ne hj]
    exact .refl _
  · rw [Function.update_self, Function.update_self]
    exact Or.inr ⟨_, b, rfl, Or.inl rfl⟩
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact .refl _

/-- **The point next to an end of an edge can pass to every edge with the same vertex.** -/
theorem IsArrangement.exists_transfer {c : Fin n → E}
    (h : IsArrangement Γ (fun i => .mid (c i)) s) {i : Fin n} {b : Bool}
    (hf : b = false → ∀ j, j ≠ i → c j = c i → s i < s j)
    (hl : b = true → ∀ j, j ≠ i → c j = c i → s j < s i) {e : E} {b' : Bool}
    (he : Γ.ends (c i) b = Γ.ends e b') :
    ∃ (s' : Fin n → ℝ) (h' : IsArrangement Γ (fun j => .mid (Function.update c i e j)) s'),
      Pattern.Linked h.pattern h'.pattern := by
  obtain ⟨h1, h1'⟩ := h.exists_enter_vertex hf hl
  obtain ⟨u, h2, h2'⟩ := h1.exists_leave_vertex (e := e) (b := b') (i := i) (fun j e b hj => by
    rcases eq_or_ne j i with rfl | hj'
    · rw [Function.update_self] at hj
      cases hj
    · rw [Function.update_of_ne hj'] at hj
      cases hj) (by rw [Function.update_self, he])
  have h3 : Function.update (Function.update (fun i => .mid (c i)) i (.rest (Γ.ends (c i) b))) i
      (.mid e) = fun j => (.mid (Function.update c i e j) : Place V E) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]
  have key : ∀ {a a' : Fin n → Place V E} (_ : a = a') (h : IsArrangement Γ a
      (Function.update s i u)), ∃ h' : IsArrangement Γ a' (Function.update s i u),
        h.pattern = h'.pattern := by
    rintro a _ rfl h
    exact ⟨h, rfl⟩
  obtain ⟨h4, h4'⟩ := key h3 h2
  exact ⟨_, h4, h1'.trans _ _ _ (h4' ▸ h2')⟩

/-- Every pattern is linked to a pattern with all points in the interiors of edges, if every vertex
is a vertex of an edge. -/
theorem Pattern.exists_linked_mid (hV : ∀ v, ∃ e b, Γ.ends e b = v) (p : Γ.Pattern n) :
    ∃ (c : Fin n → E) (s : Fin n → ℝ) (h : IsArrangement Γ (fun i => .mid (c i)) s),
      p.Linked h.pattern := by
  classical
  obtain ⟨s, h, hp⟩ := p.exists_arrangement
  -- the moving points are put into the middle of their edges
  let st : Place V E → Place V E := fun x => match x with
    | .move e _ => .mid e
    | x => x
  have h1 : ∀ x : Place V E, (st x).edge? = x.edge? := fun x => by cases x <;> rfl
  have h2 : ∀ x e b, st x ≠ .move e b := fun x e b => by cases x <;> exact fun h => by cases h
  have h3 : ∀ (x : Place V E) v, (st x).occ Γ = some v → x.occ Γ = some v := fun x v => by
    cases x with
    | move e b => exact fun h => by cases h
    | _ => exact id
  have h4 : ∀ x, (st x).IsFace Γ x := fun x => by
    cases x with
    | move e b => exact Or.inr ⟨e, b, rfl, Or.inr rfl⟩
    | _ => exact .refl _
  have h5 : IsArrangement Γ (fun i => st (p.place i)) s :=
    ⟨fun i j e hi hj => h.ne i j e (h1 _ ▸ hi) (h1 _ ▸ hj), fun i j e hi => absurd hi (h2 _ _ _),
      fun i j e hi => absurd hi (h2 _ _ _), fun i j v hi hj => h.occ_inj i j v (h3 _ _ hi)
        (h3 _ _ hj)⟩
  have h6 : p.Linked h5.pattern :=
    .symm _ _ (.rel _ _ ((h5.pattern_le h fun i => h4 _).trans_eq hp))
  -- the resting points leave the vertices
  have key : ∀ (m : ℕ) (a : Fin n → Place V E) (s : Fin n → ℝ) (h : IsArrangement Γ a s),
      (∀ i e b, a i ≠ .move e b) → (Finset.univ.filter fun i => (a i).edge? = none).card = m →
      ∃ (c : Fin n → E) (s : Fin n → ℝ) (h' : IsArrangement Γ (fun i => .mid (c i)) s),
        h.pattern.Linked h'.pattern := by
    intro m
    induction m with
    | zero =>
      intro a s h ha hm
      have h7 : ∀ i, ∃ e, a i = .mid e := fun i => by
        have h8 : (a i).edge? ≠ none := fun h8 =>
          (Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hm) i)
            ((Finset.mem_filter_univ i).2 h8)
        cases h9 : a i with
        | rest v => exact absurd (by rw [h9]; rfl) h8
        | move e b => exact absurd h9 (ha i e b)
        | mid e => exact ⟨e, rfl⟩
      choose c hc using h7
      obtain rfl : a = fun i => .mid (c i) := funext hc
      exact ⟨c, s, h, .refl _⟩
    | succ m ih =>
      intro a s h ha hm
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (m.succ_pos.trans_eq hm.symm)
      obtain ⟨v, hv⟩ := Place.edge?_eq_none_iff.1 ((Finset.mem_filter_univ i).1 hi)
      obtain ⟨e, b, rfl⟩ := hV v
      obtain ⟨u, h', hl⟩ := h.exists_leave_vertex ha hv
      obtain ⟨c, s', h'', hl'⟩ := ih _ _ h' (fun j e b hj => by
        rcases eq_or_ne j i with rfl | hj'
        · rw [Function.update_self] at hj
          cases hj
        · rw [Function.update_of_ne hj'] at hj
          exact ha j e b hj) (by
        rw [← Nat.succ_inj, Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hm,
          ← Finset.card_erase_add_one hi]
        refine congrArg (· + 1) (congrArg Finset.card (Finset.ext fun j => ?_))
        rw [Finset.mem_erase, Finset.mem_filter_univ, Finset.mem_filter_univ]
        rcases eq_or_ne j i with rfl | hj'
        · rw [Function.update_self]
          exact ⟨fun h => (by cases h), fun h => absurd rfl h.1⟩
        · rw [Function.update_of_ne hj']
          exact (and_iff_right hj').symm)
      exact ⟨c, s', h'', hl.trans _ _ _ hl'⟩
  obtain ⟨c, s', h', hl⟩ := key _ _ s h5 (fun i => h2 _) rfl
  exact ⟨c, s', h', h6.trans _ _ _ hl⟩

/-- **All points can be moved to a fixed edge** of a connected graph. -/
theorem Pattern.exists_linked_edge [ConnectedSpace Γ.Realization] (e₀ : E) (p : Γ.Pattern n) :
    ∃ (s : Fin n → ℝ) (h : IsArrangement Γ (fun _ => .mid e₀) s), p.Linked h.pattern := by
  classical
  obtain ⟨hV, hE⟩ := exists_reachable_edgeGraph (Γ := Γ) e₀
  have key : ∀ (m : ℕ) (c : Fin n → E) (s : Fin n → ℝ)
      (h : IsArrangement Γ (fun i => .mid (c i)) s), ∑ i, Γ.edgeGraph.dist (c i) e₀ = m →
      ∃ (s : Fin n → ℝ) (h' : IsArrangement Γ (fun _ => .mid e₀) s),
        h.pattern.Linked h'.pattern := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro c s h hm
      by_cases hc : ∀ i, c i = e₀
      · obtain rfl : c = fun _ => e₀ := funext hc
        exact ⟨s, h, .refl _⟩
      · push Not at hc
        obtain ⟨i, hi⟩ := hc
        obtain ⟨w, hw⟩ := (hE (c i)).exists_walk_length_eq_dist
        obtain ⟨e, ⟨-, b, b', hb⟩, he⟩ : ∃ e, Γ.edgeGraph.Adj (c i) e ∧
            Γ.edgeGraph.dist e e₀ < Γ.edgeGraph.dist (c i) e₀ := by
          cases w with
          | nil => exact absurd rfl hi
          | cons h w =>
            refine ⟨_, h, (SimpleGraph.dist_le w).trans_lt ?_⟩
            rw [← hw, SimpleGraph.Walk.length_cons]
            exact Nat.lt_succ_self _
        -- the point of the edge that is next to the end `b`
        let T := Finset.univ.filter fun j => c j = c i
        obtain ⟨k, hk, hk'⟩ : ∃ k, c k = c i ∧ ((b = false → ∀ j, j ≠ k → c j = c k → s k < s j) ∧
            (b = true → ∀ j, j ≠ k → c j = c k → s j < s k)) := by
          have hT : T.Nonempty := ⟨i, (Finset.mem_filter_univ _).2 rfl⟩
          have hne := isArrangement_mid_iff.1 h
          cases b
          · obtain ⟨k, hk, hmin⟩ := T.exists_min_image s hT
            have hk := (Finset.mem_filter_univ _).1 hk
            exact ⟨k, hk, fun _ j hj hjk => lt_of_le_of_ne
              (hmin j ((Finset.mem_filter_univ _).2 (hjk.trans hk))) (hne k j hj.symm hjk.symm),
              fun h => by cases h⟩
          · obtain ⟨k, hk, hmax⟩ := T.exists_max_image s hT
            have hk := (Finset.mem_filter_univ _).1 hk
            exact ⟨k, hk, fun h => (by cases h), fun _ j hj hjk => lt_of_le_of_ne
              (hmax j ((Finset.mem_filter_univ _).2 (hjk.trans hk))) (hne j k hj hjk)⟩
        obtain ⟨s', h', hl⟩ := h.exists_transfer hk'.1 hk'.2 (e := e) (b' := b') (by rw [hk, hb])
        obtain ⟨s'', h'', hl'⟩ := ih _ (by
          rw [← hm]
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
          · rcases eq_or_ne j k with rfl | hj
            · rw [Function.update_self, hk]
              exact he.le
            · rw [Function.update_of_ne hj]
          · rw [Function.update_self, hk]
            exact he) _ _ h' rfl
        exact ⟨s'', h'', hl.trans _ _ _ hl'⟩
  obtain ⟨c, s, h, hl⟩ := p.exists_linked_mid hV
  obtain ⟨s', h', hl'⟩ := key _ c s h rfl
  exact ⟨s', h', hl.trans _ _ _ hl'⟩

/-! ### Paths of configurations -/

variable [Finite V] [Finite E]

/-- Configurations in the stars of linked patterns are joined by a path. -/
theorem Pattern.Linked.joined {p q : Γ.Pattern n} (h : p.Linked q)
    {x y : OrderedConfiguration Γ.Realization n} (hx : x.point ∈ p.star fun _ => n + 2)
    (hy : y.point ∈ q.star fun _ => n + 2) : Joined x y := by
  have h1 : ∀ p : Γ.Pattern n, ContractibleSpace (OrderedConfiguration.point ⁻¹'
      p.star (fun _ => n + 2) : Set (OrderedConfiguration Γ.Realization n)) := fun p =>
    p.contractibleSpace_star (fun _ => Nat.le_add_left _ _)
      fun _ => Nat.lt_add_of_pos_right zero_lt_two
  have h2 : ∀ p : Γ.Pattern n, ∀ x y : OrderedConfiguration Γ.Realization n,
      x.point ∈ p.star (fun _ => n + 2) → y.point ∈ p.star (fun _ => n + 2) → Joined x y :=
    fun p x y hx hy => by
      have h3 : IsPathConnected (OrderedConfiguration.point ⁻¹' p.star (fun _ => n + 2) :
          Set (OrderedConfiguration Γ.Realization n)) :=
        isPathConnected_iff_pathConnectedSpace.2 (have := h1 p; inferInstance)
      exact (h3.joinedIn x hx y hy).joined
  induction h generalizing x y with
  | rel p q h => exact h2 p x y hx (star_anti _ h hy)
  | refl p => exact h2 p x y hx hy
  | symm p q _ ih => exact (ih hy hx).symm
  | trans p q r _ _ ih ih' =>
    have := h1 q
    obtain ⟨z⟩ := (inferInstance : PathConnectedSpace (OrderedConfiguration.point ⁻¹'
      q.star (fun _ => n + 2) : Set (OrderedConfiguration Γ.Realization n))).nonempty
    exact (ih hx z.2).trans (ih' z.2 hy)

omit [Finite V] [Finite E] in
/-- The star of a pattern with all points in the interior of one edge. -/
theorem IsArrangement.mem_star {e : E} (h : IsArrangement Γ (fun _ => .mid e) s) {t : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (hst : ∀ i j, s i < s j → t i < t j) (l : E → ℕ) :
    (fun i => Γ.char e (t i)) ∈ h.pattern.star l :=
  ⟨fun i => char_mem_openEdge (ht i), fun i v hv => (by cases hv), fun i j e' he hij => by
    cases he
    change coord e (Γ.char e (t i)) < coord e (Γ.char e (t j))
    rw [coord_char (ht i), coord_char (ht j)]
    exact hst i j hij.2⟩

/-- Every configuration is joined by a path to a configuration in the interior of a fixed edge. For
every strictly increasing map `φ` to the interval, the second configuration can be chosen in the
image of `φ`. -/
theorem exists_joined_edge [ConnectedSpace Γ.Realization] (e₀ : E)
    (x : OrderedConfiguration Γ.Realization n) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ' : ∀ t, φ t ∈ Ioo (0 : ℝ) 1) :
    ∃ (s : Fin n → ℝ) (y : OrderedConfiguration Γ.Realization n), Function.Injective s ∧
      Joined x y ∧ ∀ i, y.point i = Γ.char e₀ (φ (s i)) := by
  obtain ⟨p, hp⟩ := Pattern.exists_mem_star (l := fun _ => n + 2) (fun _ => Nat.le_add_left _ _)
    x.2
  obtain ⟨s, h, hl⟩ := p.exists_linked_edge e₀
  have hs : Function.Injective s := fun i j hij => by
    by_contra h'
    exact isArrangement_mid_iff.1 h i j h' rfl hij
  let y : OrderedConfiguration Γ.Realization n := ⟨fun i => Γ.char e₀ (φ (s i)), fun i j hij =>
    hs (hφ.injective ((char_eq_char_iff (hφ' _) (hφ' _)).1 hij).2)⟩
  exact ⟨s, y, hs, hl.joined hp (h.mem_star (t := fun i => φ (s i)) (fun i => hφ' _)
    (fun i j hij => hφ hij) _), fun _ => rfl⟩

/-- **The space of unordered points on a connected graph is path-connected**, if the graph has at
least one edge. -/
theorem pathConnectedSpace_unorderedPoints [ConnectedSpace Γ.Realization] [Nonempty E] (n : ℕ) :
    PathConnectedSpace (Γ.UnorderedPoints n) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  let φ : ℝ → ℝ := Real.sigmoid
  have hφ : StrictMono φ := Real.sigmoid_strictMono
  have hφ' : ∀ t, φ t ∈ Ioo (0 : ℝ) 1 := fun t => ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  -- the pattern in which the points have their natural order
  let s₀ : Fin n → ℝ := fun i => (i : ℕ)
  have h₀ : IsArrangement Γ (fun _ => .mid e₀) s₀ := isArrangement_mid_iff.2 fun i j hij _ h =>
    hij (Fin.ext (Nat.cast_injective h))
  let y₀ : OrderedConfiguration Γ.Realization n := ⟨fun i => Γ.char e₀ (φ (s₀ i)), fun i j hij =>
    Fin.ext (Nat.cast_injective (hφ.injective ((char_eq_char_iff (hφ' _) (hφ' _)).1 hij).2))⟩
  have h₁ : y₀.point ∈ h₀.pattern.star fun _ => n + 2 :=
    h₀.mem_star (t := fun i => φ (s₀ i)) (fun i => hφ' _) (fun i j hij => hφ hij) _
  have key : ∀ z : Γ.UnorderedPoints n, Joined z (unorder y₀) := fun z => by
    induction z using Quotient.inductionOn with
    | h x =>
      obtain ⟨s, y, hs, hxy, hy⟩ := exists_joined_edge e₀ x hφ hφ'
      have h2 : StrictMono (s ∘ Tuple.sort s) :=
        (Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)
      let σ : Equiv.Perm (Fin n) := (Tuple.sort s)⁻¹
      have h3 : Joined (σ • y) y₀ := by
        refine Pattern.Linked.joined (p := h₀.pattern) (.refl _) ?_ h₁
        rw [show (σ • y).point = fun i => Γ.char e₀ (φ (s (Tuple.sort s i))) from
          funext fun i => hy _]
        refine h₀.mem_star (t := fun i => φ (s (Tuple.sort s i))) (fun i => hφ' _)
          (fun i j hij => hφ (h2 ?_)) _
        exact Fin.lt_def.2 (Nat.cast_lt.1 hij)
      have h4 : unorder (σ • y) = unorder y := Quotient.sound ⟨σ, rfl⟩
      exact (hxy.map continuous_unorder).trans (h4 ▸ h3.map continuous_unorder)
  exact ⟨⟨unorder y₀⟩, fun z z' => (key z).trans (key z').symm⟩

/-! ### The star of a vertex -/

/-- The point with distance `t / 3` from the first end of an oriented edge. -/
def legPoint (Γ : Multigraph V E) (e : E) (b : Bool) (t : ℝ) : Γ.Realization :=
  Γ.char e (if b then 1 - t / 3 else t / 3)

omit [Finite V] [Finite E] in
theorem continuous_legPoint (e : E) (b : Bool) : Continuous (Γ.legPoint e b) :=
  (continuous_char e).comp (by cases b <;> simp <;> fun_prop)

omit [Finite V] [Finite E] in
theorem legPoint_zero (e : E) (b : Bool) : Γ.legPoint e b 0 = .vertex (Γ.ends e b) := by
  cases b <;> simp [legPoint]

omit [Finite V] [Finite E] in
theorem legParam_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (b : Bool) :
    (if b then 1 - t / 3 else t / 3) ∈ Ioo (0 : ℝ) 1 := by
  have h1 := ht.1
  have h2 := ht.2
  cases b
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩

omit [Finite V] [Finite E] in
theorem legPoint_eq_iff {e e' : E} {b b' : Bool} {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ht' : t' ∈ Ioc (0 : ℝ) 1) :
    Γ.legPoint e b t = Γ.legPoint e' b' t' ↔ e = e' ∧ b = b' ∧ t = t' := by
  rw [legPoint, legPoint, char_eq_char_iff (legParam_mem ht b) (legParam_mem ht' b')]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  have h1 := ht.1
  have h2 := ht.2
  have h3 := ht'.1
  have h4 := ht'.2
  cases b <;> cases b' <;> simp at h ⊢ <;> linarith

variable {k : ℕ} (l : Fin k → E × Bool)

/-- The map of a star to a graph that is given by the edges at a vertex. -/
def starMap (Γ : Multigraph V E) (v : V) (l : Fin k → E × Bool) :
    (starGraph k).Realization → Γ.Realization
  | .vertex none => .vertex v
  | .vertex (some i) => Γ.legPoint (l i).1 (l i).2 1
  | .edge i t => Γ.legPoint (l i).1 (l i).2 t

variable {l} {v : V}

omit [Finite V] [Finite E] in
theorem starMap_char (hl : ∀ i, Γ.ends (l i).1 (l i).2 = v) (i : Fin k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.starMap v l ((starGraph k).char i t) = Γ.legPoint (l i).1 (l i).2 t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, legPoint_zero, hl]
    rfl
  · rcases ht.2.eq_or_lt with rfl | h1
    · rw [char_one]
      rfl
    · rw [char_of_mem ⟨h0, h1⟩]
      rfl

omit [Finite V] [Finite E] in
theorem continuous_starMap (hl : ∀ i, Γ.ends (l i).1 (l i).2 = v) :
    Continuous (Γ.starMap v l) :=
  continuous_of_continuousOn (fun _ => (continuous_legPoint _ _).continuousOn)
    fun i _ ht => starMap_char hl i ht

omit [Finite V] [Finite E] in
theorem injective_starMap (hk : 0 < k) (hl : ∀ i, Γ.ends (l i).1 (l i).2 = v)
    (hinj : Function.Injective l) : Function.Injective (Γ.starMap v l) := by
  intro x y h
  obtain ⟨i, t, ht, rfl⟩ := exists_eq_char_starGraph hk x
  obtain ⟨j, r, hr, rfl⟩ := exists_eq_char_starGraph hk y
  rw [starMap_char hl i ht, starMap_char hl j hr] at h
  rw [starGraph_char_eq_iff ht hr]
  have h0 : ∀ i {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → Γ.legPoint (l i).1 (l i).2 t ≠ .vertex v :=
    fun i t ht => char_ne_vertex (legParam_mem ht _) v
  rcases ht.1.eq_or_lt with rfl | ht0 <;> rcases hr.1.eq_or_lt with rfl | hr0
  · exact Or.inr ⟨rfl, rfl⟩
  · rw [legPoint_zero, hl] at h
    exact absurd h.symm (h0 j ⟨hr0, hr.2⟩)
  · rw [legPoint_zero, hl] at h
    exact absurd h (h0 i ⟨ht0, ht.2⟩)
  · obtain ⟨h1, h2, h3⟩ := (legPoint_eq_iff ⟨ht0, ht.2⟩ ⟨hr0, hr.2⟩).1 h
    exact Or.inl ⟨hinj (Prod.ext h1 h2), h3⟩

/-- **The space of ordered points on a connected graph with a vertex of degree at least three is
path-connected.** -/
theorem pathConnectedSpace_orderedPoints [ConnectedSpace Γ.Realization]
    (hv : ∃ v, 3 ≤ Γ.degree v) (n : ℕ) :
    PathConnectedSpace (OrderedConfiguration Γ.Realization n) := by
  obtain ⟨v, hv⟩ := hv
  let eq := Finite.equivFin {h : E × Bool // Γ.ends h.1 h.2 = v}
  let l : Fin (Γ.degree v) → E × Bool := fun i => (eq.symm i).1
  have hl : ∀ i, Γ.ends (l i).1 (l i).2 = v := fun i => (eq.symm i).2
  have hinj : Function.Injective l := Subtype.val_injective.comp eq.symm.injective
  have hk : 0 < Γ.degree v := by omega
  let F : C((starGraph (Γ.degree v)).Realization, Γ.Realization) :=
    ⟨Γ.starMap v l, continuous_starMap hl⟩
  let G : OrderedConfiguration (starGraph (Γ.degree v)).Realization n →
      OrderedConfiguration Γ.Realization n :=
    fun x => ⟨F ∘ x.point, (injective_starMap hk hl hinj).comp x.2⟩
  have hG : Continuous G := by
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    exact F.continuous.comp ((continuous_apply i).comp (continuous_configuration_val n))
  have := pathConnectedSpace_configuration_star hv n
  let i₀ : Fin (Γ.degree v) := ⟨0, hk⟩
  -- the points on the first third of an edge at the vertex
  obtain ⟨φ, ψ, hφ, hφ', hψ, hψ', hφψ⟩ : ∃ φ ψ : ℝ → ℝ, StrictMono φ ∧
      (∀ t, φ t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective ψ ∧ (∀ t, ψ t ∈ Ioc (0 : ℝ) 1) ∧
      ∀ t, Γ.char (l i₀).1 (φ t) = Γ.legPoint (l i₀).1 (l i₀).2 (ψ t) := by
    have h1 := Real.sigmoid_strictMono
    have h2 := Real.sigmoid_pos
    have h3 := Real.sigmoid_lt_one
    have hb : ∃ b, (l i₀).2 = b := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hb
    cases b
    · refine ⟨fun t => t.sigmoid / 3, Real.sigmoid, fun s t h => ?_, fun t => ⟨?_, ?_⟩,
        h1.injective, fun t => ⟨h2 t, (h3 t).le⟩, fun t => by simp [legPoint, hb]⟩
      · have := h1 h
        change Real.sigmoid s / 3 < Real.sigmoid t / 3
        linarith
      · have := h2 t
        positivity
      · linarith [h3 t]
    · refine ⟨fun t => 1 - (1 - t.sigmoid) / 3, fun t => 1 - t.sigmoid, fun s t h => ?_,
        fun t => ⟨?_, ?_⟩, fun s t h => h1.injective (by simpa using h),
        fun t => ⟨by linarith [h3 t], by linarith [h2 t]⟩, fun t => by simp [legPoint, hb]⟩
      · have := h1 h
        change 1 - (1 - Real.sigmoid s) / 3 < 1 - (1 - Real.sigmoid t) / 3
        linarith
      · linarith [h2 t]
      · linarith [h3 t]
  have key : ∀ x, ∃ y, Joined x (G y) := fun x => by
    obtain ⟨s, y, hs, hxy, hy⟩ := exists_joined_edge (l i₀).1 x hφ hφ'
    refine ⟨⟨fun i => (starGraph _).char i₀ (ψ (s i)), fun i j hij => ?_⟩, ?_⟩
    · rcases (starGraph_char_eq_iff (Ioc_subset_Icc_self (hψ' _))
        (Ioc_subset_Icc_self (hψ' _))).1 hij with h | h
      · exact hs (hψ h.2)
      · exact absurd h.1 (hψ' _).1.ne'
    · convert hxy using 1
      refine Subtype.ext (funext fun i => ?_)
      change _ = y.point i
      rw [hy, hφψ]
      exact starMap_char hl i₀ (Ioc_subset_Icc_self (hψ' _))
  obtain ⟨y₀⟩ := this.nonempty
  refine ⟨⟨G y₀⟩, fun x x' => ?_⟩
  obtain ⟨y, hy⟩ := key x
  obtain ⟨y', hy'⟩ := key x'
  exact hy.trans (((PathConnectedSpace.joined y y').map hG).trans hy'.symm)

/-- **The braid group maps onto the symmetric group**, if the graph is connected and has a vertex of
degree at least three. -/
theorem braidPerm_surjective_of_degree [ConnectedSpace Γ.Realization] (hv : ∃ v, 3 ≤ Γ.degree v)
    (x : OrderedConfiguration Γ.Realization n) : Function.Surjective (braidPerm x) :=
  have := pathConnectedSpace_orderedPoints hv n
  braidPerm_surjective x

end TopComb.Multigraph
