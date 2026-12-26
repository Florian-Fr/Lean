module

public import TopComb.GraphBraid.BraidGroup

/-!
# The poset of occupation numbers of a graph

Let `Γ` be a finite graph. The combinatorial type of a configuration of unordered points on `Γ` is
given by the state of every vertex, which is empty, occupied by a point at rest, or the start of a
point that moves away on one of the ends of edges at the vertex, and by the number of the points in
the middle of every edge. These data form a poset: a moving point can be put back to its vertex, or
into the middle of its edge. The poset for `n` points is isomorphic to the poset of the orbits of
the patterns of `n` points, and so its order complex is homotopy equivalent to the space of `n`
unordered points on `Γ`.

## Main definitions

* `TopComb.Multigraph.Occupancy Γ`: the occupation numbers, with the partial order.
* `TopComb.Multigraph.Occupancy.total`: the number of points.
* `TopComb.Multigraph.occupancyOrbitIso`: the isomorphism with the poset of the orbits of patterns.

## Main results

* `TopComb.Multigraph.nonempty_homotopyEquiv_unordered_occupancy`: **the space of `n` unordered
  points is homotopy equivalent to the order complex of the poset of the occupation numbers with
  total `n`.**

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open TopComb.InverseBundle
open scoped ContinuousMap Classical

universe u v

namespace TopComb.Multigraph

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-- The ends of edges at a vertex. -/
abbrev HalfEdge (Γ : Multigraph V E) (v : V) : Type v := {h : E × Bool // Γ.ends h.1 h.2 = v}

variable (Γ) in
/-- **Occupation numbers** of a graph: the state of every vertex and the number of the points in the
middle of every edge. -/
@[ext]
structure Occupancy where
  /-- The state of a vertex: `none` if the vertex is empty, `some none` if it is occupied by a point
  at rest, and `some (some h)` if a point moves on `h`. -/
  state : ∀ v, Option (Option (Γ.HalfEdge v))
  /-- The number of the points in the middle of an edge. -/
  count : E → ℕ

namespace Occupancy

/-- The number of the points (one or zero) that are moved from the vertex `v` into the middle of the
edge `e` if `t` is replaced by `s`. -/
def pushed (s t : Γ.Occupancy) (e : E) (v : V) : ℕ :=
  if s.state v = none ∧ ∃ h, t.state v = some (some h) ∧ h.1.1 = e then 1 else 0

variable [Fintype V]

/-- **The order of the occupation numbers**: `s ≤ t` if `s` arises from `t` by putting some of the
moving points at their vertices, and others into the middle of their edges. -/
instance : LE Γ.Occupancy where
  le s t := (∀ v, s.state v = t.state v ∨
      (∃ h, t.state v = some (some h)) ∧ ∀ h, s.state v ≠ some (some h)) ∧
    ∀ e, s.count e = t.count e + ∑ v, pushed s t e v

theorem le_def {s t : Γ.Occupancy} : s ≤ t ↔ (∀ v, s.state v = t.state v ∨
      (∃ h, t.state v = some (some h)) ∧ ∀ h, s.state v ≠ some (some h)) ∧
    ∀ e, s.count e = t.count e + ∑ v, pushed s t e v := Iff.rfl

omit [Fintype V] in
theorem pushed_eq_zero {s t : Γ.Occupancy} {e : E} {v : V} (h : s.state v = t.state v) :
    pushed s t e v = 0 := by
  refine ite_eq_right ?_
  rintro ⟨h1, h', h2, -⟩
  rw [← h, h1] at h2
  cases h2

/-- The states of the vertices determine the numbers of the points on the edges. -/
theorem eq_of_le_of_le {s s' t : Γ.Occupancy} (h : s ≤ t) (h' : s' ≤ t)
    (hs : s.state = s'.state) : s = s' := by
  refine Occupancy.ext hs (funext fun e => ?_)
  rw [h.2, h'.2]
  simp only [pushed, hs]

instance : PartialOrder Γ.Occupancy where
  le_refl s := ⟨fun v => Or.inl rfl, fun e => by simp [pushed_eq_zero rfl]⟩
  le_trans s t r h h' := by
    refine ⟨fun v => ?_, fun e => ?_⟩
    · rcases h.1 v with h1 | ⟨⟨k, h1⟩, h2⟩ <;> rcases h'.1 v with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inr ⟨h3, by rwa [h1]⟩
      · exact Or.inr ⟨⟨k, h3.symm.trans h1⟩, h2⟩
      · exact (h4 _ h1).elim
    · rw [h.2, h'.2, add_assoc, add_comm (∑ v, pushed t r e v), ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases h.1 v with h1 | ⟨⟨k, h1⟩, h2⟩
      · rw [pushed_eq_zero h1, zero_add, pushed, pushed, h1]
      · have h3 : t.state v = r.state v := (h'.1 v).resolve_right fun h3 => h3.2 _ h1
        rw [pushed_eq_zero h3, add_zero, pushed, pushed, h3]
  le_antisymm s t h h' := by
    have h1 : s.state = t.state := funext fun v => by
      rcases h.1 v with h1 | ⟨⟨k, h1⟩, h2⟩
      · exact h1
      · rcases h'.1 v with h3 | ⟨⟨k', h3⟩, -⟩
        · exact h3.symm
        · exact (h2 _ h3).elim
    exact eq_of_le_of_le h ⟨fun v => Or.inl rfl, fun e => by simp [pushed_eq_zero rfl]⟩ h1

variable [Fintype E]

/-- The number of the points. -/
def total (s : Γ.Occupancy) : ℕ := (∑ v, if s.state v = none then 0 else 1) + ∑ e, s.count e

end Occupancy

/-! ### Comparison with patterns -/

/-- The places at a vertex are the vertex itself and the ends of edges at the vertex. -/
def placeEquiv (Γ : Multigraph V E) (v : V) :
    {a : Place V E // a.occ Γ = some v} ≃ Option (Γ.HalfEdge v) where
  toFun
    | ⟨.rest _, _⟩ => none
    | ⟨.move e b, h⟩ => some ⟨(e, b), Option.some_injective _ h⟩
    | ⟨.mid _, h⟩ => nomatch h
  invFun
    | none => ⟨.rest v, rfl⟩
    | some h => ⟨.move h.1.1 h.1.2, congrArg some h.2⟩
  left_inv := by
    rintro ⟨_ | _ | _, h⟩
    · cases h
      rfl
    · rfl
    · cases h
  right_inv := by rintro (_ | _) <;> rfl

namespace Pattern

variable {n : ℕ}

/-- The occupation numbers `s` belong to the pattern `p`. -/
structure IsOccupancy (p : Γ.Pattern n) (s : Γ.Occupancy) : Prop where
  /-- The vertices with a point at rest. -/
  rest_iff : ∀ v, s.state v = some none ↔ ∃ i, p.place i = .rest v
  /-- The vertices with a moving point. -/
  move_iff : ∀ v (h : Γ.HalfEdge v), s.state v = some (some h) ↔ ∃ i, p.place i = .move h.1.1 h.1.2
  /-- The number of points in the middle of an edge. -/
  count_eq : ∀ e, s.count e = (Finset.univ.filter fun i => p.place i = .mid e).card

namespace IsOccupancy

variable {p q : Γ.Pattern n} {s t : Γ.Occupancy}

theorem state_eq_none_iff (h : p.IsOccupancy s) {v : V} :
    s.state v = none ↔ ∀ i, (p.place i).occ Γ ≠ some v := by
  constructor
  · intro h1 i hi
    cases hp : p.place i with
    | rest w =>
      rw [hp] at hi
      cases hi
      have := (h.rest_iff v).2 ⟨i, hp⟩
      rw [h1] at this
      cases this
    | move e b =>
      rw [hp] at hi
      have := (h.move_iff v ⟨(e, b), Option.some_injective _ hi⟩).2 ⟨i, hp⟩
      rw [h1] at this
      cases this
    | mid e =>
      rw [hp] at hi
      cases hi
  · intro h1
    rcases hs : s.state v with _ | _ | k
    · rfl
    · obtain ⟨i, hi⟩ := (h.rest_iff v).1 hs
      exact (h1 i (by rw [hi]; rfl)).elim
    · obtain ⟨i, hi⟩ := (h.move_iff v k).1 hs
      exact (h1 i (by rw [hi]; exact congrArg some k.2)).elim

/-- The occupation numbers of a pattern are unique. -/
theorem eq (h : p.IsOccupancy s) (h' : p.IsOccupancy t) : s = t := by
  refine Occupancy.ext (funext fun v => Option.ext fun a => ?_) (funext fun e => by
    rw [h.count_eq, h'.count_eq])
  cases a with
  | none => exact (h.rest_iff v).trans (h'.rest_iff v).symm
  | some k => exact (h.move_iff v k).trans (h'.move_iff v k).symm

theorem smul (h : p.IsOccupancy s) (σ : Equiv.Perm (Fin n)) : (σ • p).IsOccupancy s where
  rest_iff v := (h.rest_iff v).trans ⟨fun ⟨i, hi⟩ => ⟨σ i, by rwa [place_smul, σ.symm_apply_apply]⟩,
    fun ⟨i, hi⟩ => ⟨σ.symm i, hi⟩⟩
  move_iff v k := (h.move_iff v k).trans
    ⟨fun ⟨i, hi⟩ => ⟨σ i, by rwa [place_smul, σ.symm_apply_apply]⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, hi⟩⟩
  count_eq e := (h.count_eq e).trans (Finset.card_bij (fun i _ => σ i)
    (fun i hi => by simpa [place_smul] using hi) (fun i _ j _ h => σ.injective h)
    fun i hi => ⟨σ.symm i, by simpa [place_smul] using hi, σ.apply_symm_apply i⟩)

theorem state_of_rest (h : p.IsOccupancy s) {i : Fin n} {v : V} (hi : p.place i = .rest v) :
    s.state v = some none := (h.rest_iff v).2 ⟨i, hi⟩

theorem state_of_move (h : p.IsOccupancy s) {i : Fin n} {v : V} {k : Γ.HalfEdge v}
    (hi : p.place i = .move k.1.1 k.1.2) : s.state v = some (some k) := (h.move_iff v k).2 ⟨i, hi⟩

/-- If a point that occupied `v` is put into the middle of its edge, then `v` is empty. -/
theorem state_of_mid (h : p.IsOccupancy s) (hpq : p ≤ q) {i : Fin n} {v : V}
    (hq : (q.place i).occ Γ = some v) {e : E} (hi : p.place i = .mid e) : s.state v = none := by
  refine h.state_eq_none_iff.2 fun j hj => ?_
  obtain rfl := q.occ_inj i j v hq ((hpq.1 j).occ_eq hj)
  rw [hi] at hj
  cases hj

variable [Fintype V]

/-- The occupation numbers of a pattern depend monotonically on the pattern. -/
theorem mono (hp : p.IsOccupancy s) (hq : q.IsOccupancy t) (h : p ≤ q) : s ≤ t := by
  refine ⟨fun v => ?_, fun e => ?_⟩
  · rcases ht : t.state v with _ | _ | k
    · exact Or.inl (hp.state_eq_none_iff.2 fun i hi =>
        hq.state_eq_none_iff.1 ht i ((h.1 i).occ_eq hi))
    · obtain ⟨i, hi⟩ := (hq.rest_iff v).1 ht
      refine Or.inl (hp.state_of_rest (i := i) ?_)
      rcases h.1 i with h1 | ⟨e, b, h1, -⟩
      · rw [h1, hi]
      · rw [hi] at h1
        cases h1
    · obtain ⟨i, hi⟩ := (hq.move_iff v k).1 ht
      rcases h.1 i with h1 | ⟨e, b, h1, h2⟩
      · exact Or.inl (hp.state_of_move (h1.trans hi))
      · obtain ⟨⟨e', b'⟩, rfl⟩ := k
        rw [hi] at h1
        cases h1
        refine Or.inr ⟨⟨_, rfl⟩, fun k' hk' => ?_⟩
        rcases h2 with h2 | h2
        · rw [hp.state_of_rest h2] at hk'
          cases hk'
        · rw [hp.state_of_mid h (by rw [hi]; rfl) h2] at hk'
          cases hk'
  · rw [hp.count_eq, hq.count_eq]
    have h1 : ∑ v, Occupancy.pushed s t e v = (Finset.univ.filter fun v =>
        s.state v = none ∧ ∃ h, t.state v = some (some h) ∧ h.1.1 = e).card :=
      (Finset.card_filter _ _).symm
    have h2 : (Finset.univ.filter fun v => s.state v = none ∧ ∃ h, t.state v = some (some h) ∧
        h.1.1 = e).card = (Finset.univ.filter fun i => p.place i = .mid e ∧
          ∃ b, q.place i = .move e b).card := by
      symm
      refine Finset.card_bij (fun i hi => Γ.ends e (Finset.mem_filter.1 hi).2.2.choose)
        (fun i hi => ?_) (fun i hi j hj hij => ?_) fun v hv => ?_
      · have h3 := (Finset.mem_filter.1 hi).2.2.choose_spec
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hp.state_of_mid h (congrArg (Place.occ Γ) h3) (Finset.mem_filter.1 hi).2.1,
          ⟨(e, _), rfl⟩, hq.state_of_move h3, rfl⟩
      · have h3 := (Finset.mem_filter.1 hi).2.2.choose_spec
        have h4 := (Finset.mem_filter.1 hj).2.2.choose_spec
        exact q.occ_inj i j _ (congrArg (Place.occ Γ) h3)
          ((congrArg (Place.occ Γ) h4).trans (congrArg some hij.symm))
      · obtain ⟨-, h3, ⟨⟨e', b⟩, rfl⟩, h4, rfl⟩ := Finset.mem_filter.1 hv
        obtain ⟨i, hi⟩ := (hq.move_iff _ _).1 h4
        have h5 : p.place i = .mid e' := by
          rcases h.1 i with h5 | ⟨e, b, h5, h6 | h6⟩
          · have := hp.state_of_move (h5.trans hi)
            rw [h3] at this
            cases this
          · have h7 := hp.state_of_rest h6
            rw [hi] at h5
            cases h5
            rw [h3] at h7
            cases h7
          · rw [hi] at h5
            cases h5
            exact h6
        have h6 : i ∈ Finset.univ.filter fun i => p.place i = .mid e' ∧
            ∃ b, q.place i = .move e' b := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5, b, hi⟩
        refine ⟨i, h6, ?_⟩
        have h7 := (Finset.mem_filter.1 h6).2.2.choose_spec
        exact congrArg (Γ.ends e') (Place.move.inj (hi.symm.trans h7)).2.symm
    rw [h1, h2, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hi
        rcases h.1 i with h3 | ⟨e', b, h3, h4⟩
        · exact Or.inl (h3.symm.trans hi)
        · rw [hi] at h4
          rcases h4 with h4 | h4 <;> cases h4
          exact Or.inr ⟨hi, b, h3⟩
      · rintro (hi | hi)
        · rcases h.1 i with h3 | ⟨e', b, h3, -⟩
          · exact h3.trans hi
          · rw [hi] at h3
            cases h3
        · exact hi.1
    · refine Finset.disjoint_filter.2 fun i _ hi => ?_
      rintro ⟨-, b, h3⟩
      rw [hi] at h3
      cases h3

end IsOccupancy

section Fintype

variable [Fintype V] [Fintype E]

/-- The occupation numbers in terms of ends of edges. -/
def _root_.TopComb.Multigraph.occupationEquiv (Γ : Multigraph V E) :
    Γ.Occupation ≃ Γ.Occupancy where
  toFun x := ⟨fun v => (x.1 v).map (placeEquiv Γ v), x.2⟩
  invFun s := (fun v => (s.state v).map (placeEquiv Γ v).symm, s.count)
  left_inv x := Prod.ext (funext fun v => by simp [Option.map_map]) rfl
  right_inv s := Occupancy.ext (funext fun v => by simp [Option.map_map]) rfl

theorem _root_.TopComb.Multigraph.total_occupationEquiv (x : Γ.Occupation) :
    (occupationEquiv Γ x).total = x.size := by
  rw [Occupancy.total, Occupation.size]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  cases h : x.1 v <;> simp [occupationEquiv, h]

theorem isOccupancy_occupationEquiv {p : Γ.Pattern n} {x : Γ.Occupation}
    (h : x.places = Finset.univ.val.map p.place) : p.IsOccupancy (occupationEquiv Γ x) := by
  have key : ∀ v (a : {a : Place V E // a.occ Γ = some v}),
      x.1 v = some a ↔ ∃ i, p.place i = a.1 := fun v a => by
    have h1 := x.count_of_occ a.2
    have h2 : a.1 ∈ x.places ↔ ∃ i, p.place i = a.1 := by rw [h]; simp
    rw [← h2, ← Multiset.count_pos, h1]
    split_ifs with h3 <;> simp [h3]
  have key' : ∀ v o, (occupationEquiv Γ x).state v = some o ↔
      ∃ i, p.place i = ((placeEquiv Γ v).symm o).1 := fun v o => by
    rw [← key]
    change (x.1 v).map (placeEquiv Γ v) = some o ↔ _
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, h1, rfl⟩
      rw [h1, Equiv.symm_apply_apply]
    · exact fun h1 => ⟨_, h1, Equiv.apply_symm_apply _ _⟩
  refine ⟨fun v => key' v none, fun v k => key' v (some k), fun e => ?_⟩
  change x.2 e = _
  rw [← x.count_mid, h, Multiset.count_map]
  simp only [eq_comm (a := Place.mid e)]
  rfl

/-- Every pattern has occupation numbers. -/
theorem exists_isOccupancy (p : Γ.Pattern n) : ∃ s, p.IsOccupancy s ∧ s.total = n := by
  obtain ⟨x, hx⟩ := p.exists_occupation
  exact ⟨_, isOccupancy_occupationEquiv hx, by
    rw [total_occupationEquiv, ← x.card_places, hx]; simp⟩

/-- All occupation numbers belong to patterns. -/
theorem exists_pattern_isOccupancy {s : Γ.Occupancy} (hs : s.total = n) :
    ∃ p : Γ.Pattern n, p.IsOccupancy s := by
  obtain ⟨x, rfl⟩ := (occupationEquiv Γ).surjective s
  rw [total_occupationEquiv] at hs
  obtain ⟨p, -, hp⟩ := exists_isSorted_of_occupation x hs
  exact ⟨p, isOccupancy_occupationEquiv hp.symm⟩

/-- Patterns with the same occupation numbers are in the same orbit. -/
theorem IsOccupancy.exists_smul_eq {p q : Γ.Pattern n} {s : Γ.Occupancy} (hp : p.IsOccupancy s)
    (hq : q.IsOccupancy s) : ∃ σ : Equiv.Perm (Fin n), σ • q = p := by
  obtain ⟨σ, hσ⟩ := p.exists_isSorted_smul
  obtain ⟨τ, hτ⟩ := q.exists_isSorted_smul
  obtain ⟨x, hx⟩ := (σ • p).exists_occupation
  obtain ⟨y, hy⟩ := (τ • q).exists_occupation
  obtain rfl : x = y := (occupationEquiv Γ).injective
    (((isOccupancy_occupationEquiv hx).eq (hp.smul σ)).trans
      ((hq.smul τ).eq (isOccupancy_occupationEquiv hy)))
  refine ⟨σ⁻¹ * τ, ?_⟩
  rw [mul_smul, ← hσ.eq hτ (hx.symm.trans hy), inv_smul_smul]

/-- The occupation numbers below those of `q` belong to patterns below `q`. -/
theorem IsOccupancy.exists_le {q : Γ.Pattern n} {s t : Γ.Occupancy} (hq : q.IsOccupancy t)
    (h : s ≤ t) : ∃ p ≤ q, p.IsOccupancy s := by
  let a : Place V E → Place V E := fun
    | .move e b => if s.state (Γ.ends e b) = none then .mid e else
      if s.state (Γ.ends e b) = some none then .rest (Γ.ends e b) else .move e b
    | x => x
  have ha : ∀ x, (a x).IsFace Γ x := fun x => by
    cases x with
    | move e b =>
      change Place.IsFace Γ (if _ then _ else if _ then _ else _) _
      split_ifs
      · exact Or.inr ⟨e, b, rfl, Or.inr rfl⟩
      · exact Or.inr ⟨e, b, rfl, Or.inl rfl⟩
      · exact .refl _
    | _ => exact .refl _
  let p := q.restrict (fun i => a (q.place i)) fun i => ha _
  have hpq : p ≤ q := ⟨fun i => ha _, fun _ _ => Iff.rfl⟩
  obtain ⟨s', hs', -⟩ := p.exists_isOccupancy
  have h' := hs'.mono hq hpq
  have key : s' = s := by
    refine Occupancy.eq_of_le_of_le h' h (funext fun v => ?_)
    rcases ht : t.state v with _ | _ | k
    · have h1 : ∀ s : Γ.Occupancy, s ≤ t → s.state v = none := fun s hs =>
        ((hs.1 v).resolve_right fun h2 => by
          obtain ⟨k, hk⟩ := h2.1
          rw [ht] at hk
          cases hk).trans ht
      rw [h1 _ h, h1 _ h']
    · have h1 : ∀ s : Γ.Occupancy, s ≤ t → s.state v = some none := fun s hs =>
        ((hs.1 v).resolve_right fun h2 => by
          obtain ⟨k, hk⟩ := h2.1
          rw [ht] at hk
          cases hk).trans ht
      rw [h1 _ h, h1 _ h']
    · obtain ⟨i, hi⟩ := (hq.move_iff v k).1 ht
      obtain ⟨⟨e, b⟩, rfl⟩ := k
      have hp : p.place i = a (.move e b) := congrArg a hi
      change p.place i = if _ then _ else if _ then _ else _ at hp
      split_ifs at hp with h1 h2
      · rw [h1]
        exact hs'.state_of_mid hpq (by rw [hi]; rfl) hp
      · rw [h2]
        exact hs'.state_of_rest hp
      · have h3 : s.state (Γ.ends e b) = t.state (Γ.ends e b) := (h.1 _).resolve_right fun h3 => by
          rcases h4 : s.state (Γ.ends e b) with _ | _ | k
          · exact h1 h4
          · exact h2 h4
          · exact h3.2 k h4
        rw [h3, ht]
        exact hs'.state_of_move hp
  exact ⟨p, hpq, key ▸ hs'⟩

/-- The occupation numbers of a pattern. -/
def occupancy (p : Γ.Pattern n) : Γ.Occupancy := p.exists_isOccupancy.choose

theorem isOccupancy_occupancy (p : Γ.Pattern n) : p.IsOccupancy p.occupancy :=
  p.exists_isOccupancy.choose_spec.1

theorem total_occupancy (p : Γ.Pattern n) : p.occupancy.total = n :=
  p.exists_isOccupancy.choose_spec.2

end Fintype

end Pattern

variable [Fintype V] [Fintype E]

/-- **The poset of the orbits of patterns is the poset of the occupation numbers.** -/
def occupancyOrbitIso (Γ : Multigraph V E) (n : ℕ) :
    orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) ≃o {s : Γ.Occupancy | s.total = n} := by
  let f : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) → {s : Γ.Occupancy | s.total = n} :=
    Quotient.lift (fun p => ⟨p.occupancy, p.total_occupancy⟩) (by
      rintro _ q ⟨σ, rfl⟩
      exact Subtype.ext ((Pattern.isOccupancy_occupancy _).eq (q.isOccupancy_occupancy.smul σ)))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      have h1 : p.occupancy = q.occupancy := congrArg Subtype.val h
      obtain ⟨σ, hσ⟩ := p.isOccupancy_occupancy.exists_smul_eq (h1 ▸ q.isOccupancy_occupancy)
      exact patternOrbit_eq_iff.2 ⟨σ, hσ⟩
    · rintro ⟨s, hs⟩
      obtain ⟨p, hp⟩ := Pattern.exists_pattern_isOccupancy hs
      exact ⟨Quotient.mk _ p, Subtype.ext (p.isOccupancy_occupancy.eq hp)⟩
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  rintro ⟨p⟩ ⟨q⟩
  change p.occupancy ≤ q.occupancy ↔ Γ.patternOrbit n p ≤ Γ.patternOrbit n q
  rw [patternOrbit_le_iff]
  constructor
  · intro h
    obtain ⟨p', hp', h1⟩ := q.isOccupancy_occupancy.exists_le h
    obtain ⟨σ, rfl⟩ := p.isOccupancy_occupancy.exists_smul_eq h1
    exact ⟨σ, Pattern.smul_le_smul σ _ _ hp'⟩
  · rintro ⟨σ, h⟩
    exact p.isOccupancy_occupancy.mono (q.isOccupancy_occupancy.smul σ) h

/-- **The space of `n` unordered points on a finite graph is homotopy equivalent to the order
complex of the poset of the occupation numbers** with total `n`. -/
theorem nonempty_homotopyEquiv_unordered_occupancy (Γ : Multigraph V E) (n : ℕ) :
    Nonempty (Γ.UnorderedPoints n ≃ₕ
      (orderComplex {s : Γ.Occupancy | s.total = n}).Realization) :=
  ⟨(nonempty_homotopyEquiv_unordered_orderComplex Γ n).some.trans
    (Nerve.orderComplexHomeomorphOfOrderIso (occupancyOrbitIso Γ n)).toHomotopyEquiv⟩

end TopComb.Multigraph
