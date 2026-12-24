module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.SetIsMax
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner

/-!
# The complex of directed forests

A directed graph on `V` without loops is given by the set `S` of its edges `(a, b)` with `a ≠ b`. It
is a directed forest if no two edges have the same end vertex and there is no directed cycle.

* `TopComb.IsDirectedForest S`, `TopComb.directedForestComplex V`: directed forests and the
  simplicial complex of the directed forests on `V`, whose vertices are the pairs `(a, b)` with
  `a ≠ b`.
* `TopComb.directedCycle c`: the set of the edges `(c 0, c 1), …, (c (n - 1), c 0)` for `n ≥ 2` and
  different vertices `c 0, …, c (n - 1)`.
* `TopComb.isMinimalNonFace_directedForestComplex_iff`: **the minimal nonsimplices are the pairs of
  edges with the same end vertex and the directed cycles.**

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.1.3, p. 133, and
  Subsection 9.1.7, p. 137.
* D. N. Kozlov, *Complexes of directed trees*, J. Combin. Theory Ser. A 88 (1999), 112–122.
-/

@[expose] public section

open PreAbstractSimplicialComplex Relation

namespace TopComb

variable {V : Type*}

/-- The set `S` of directed edges is the edge set of a **directed forest**: no two edges in `S` have
the same end vertex, and there is no directed cycle, that is, no vertex can be reached from itself
by a nonempty directed path. -/
structure IsDirectedForest (S : Set (V × V)) : Prop where
  /-- Two edges with the same end vertex are equal. -/
  eq_of_mem : ∀ ⦃a b c⦄, (a, c) ∈ S → (b, c) ∈ S → a = b
  /-- There is no directed cycle. -/
  acyclic : ∀ v, ¬ TransGen (fun a b => (a, b) ∈ S) v v

/-- A subset of a directed forest is a directed forest. -/
theorem IsDirectedForest.mono {S T : Set (V × V)} (hT : IsDirectedForest T) (h : S ⊆ T) :
    IsDirectedForest S :=
  ⟨fun _ _ _ ha hb => hT.eq_of_mem (h ha) (h hb),
    fun v hv => hT.acyclic v (TransGen.mono (fun _ _ hab => h hab) _ _ hv)⟩

/-- A directed forest has no loops. -/
theorem IsDirectedForest.ne {S : Set (V × V)} (hS : IsDirectedForest S) {a b : V}
    (h : (a, b) ∈ S) : a ≠ b := fun e =>
  hS.acyclic a (.single (by rwa [← e] at h))

variable (V) in
/-- **The complex of directed forests** on the vertex set `V`: its simplices are the nonempty finite
sets of directed edges that form a directed forest. -/
def directedForestComplex : PreAbstractSimplicialComplex (V × V) where
  faces := {S | S.Nonempty ∧ IsDirectedForest (S : Set (V × V))}
  isRelLowerSet_faces := fun _ hS =>
    ⟨hS.1, fun _ hTS hT => ⟨hT, hS.2.mono (Finset.coe_subset.2 hTS)⟩⟩

theorem mem_directedForestComplex {S : Finset (V × V)} :
    S ∈ directedForestComplex V ↔ S.Nonempty ∧ IsDirectedForest (S : Set (V × V)) := Iff.rfl

/-- The vertices of the complex are the pairs `(a, b)` with `a ≠ b`. -/
theorem singleton_mem_directedForestComplex {a b : V} :
    {(a, b)} ∈ directedForestComplex V ↔ a ≠ b := by
  refine ⟨fun h => h.2.ne (Finset.mem_coe.2 (Finset.mem_singleton_self _)), fun hab =>
    ⟨Finset.singleton_nonempty _, fun x y z hx hy => ?_, fun v hv => ?_⟩⟩
  · rw [Finset.mem_coe, Finset.mem_singleton, Prod.mk.injEq] at hx hy
    exact hx.1.trans hy.1.symm
  · have key : ∀ x y,
        TransGen (fun x y => (x, y) ∈ (({(a, b)} : Finset (V × V)) : Set (V × V))) x y →
        x = a ∧ y = b := by
      intro x y h
      have hs : ∀ {x y}, (x, y) ∈ (({(a, b)} : Finset (V × V)) : Set (V × V)) → x = a ∧ y = b :=
        fun h => by rwa [Finset.mem_coe, Finset.mem_singleton, Prod.mk.injEq] at h
      induction h with
      | single h => exact hs h
      | tail _ h ih => exact ⟨ih.1, (hs h).2⟩
    exact hab ((key v v hv).1.symm.trans (key v v hv).2)

variable [DecidableEq V]

/-- **The directed cycle** with the vertices `c 0, c 1, …, c (m + 1)`: the edges from `c i` to
`c (i + 1)`, where the indices are added modulo `m + 2`. -/
def directedCycle {m : ℕ} (c : Fin (m + 2) → V) : Finset (V × V) :=
  Finset.univ.image fun i => (c i, c (i + 1))

theorem mem_directedCycle {m : ℕ} {c : Fin (m + 2) → V} {a b : V} :
    (a, b) ∈ directedCycle c ↔ ∃ i, c i = a ∧ c (i + 1) = b := by
  simp [directedCycle]

omit [DecidableEq V] in
/-- If there is a closed directed walk in a set of edges without loops, there is a directed cycle.
-/
theorem exists_directedCycle [DecidableEq V] {S : Set (V × V)} (hS : ∀ a b, (a, b) ∈ S → a ≠ b)
    {v : V} (hv : TransGen (fun a b => (a, b) ∈ S) v v) :
    ∃ (m : ℕ) (c : Fin (m + 2) → V), Function.Injective c ∧ (directedCycle c : Set _) ⊆ S := by
  -- a closed walk of minimal length
  have hex : ∃ n, 0 < n ∧ ∃ w : ℕ → V, w 0 = w n ∧ ∀ i < n, (w i, w (i + 1)) ∈ S := by
    have key : ∀ x y, TransGen (fun a b => (a, b) ∈ S) x y →
        ∃ n, 0 < n ∧ ∃ w : ℕ → V, w 0 = x ∧ w n = y ∧ ∀ i < n, (w i, w (i + 1)) ∈ S := by
      intro x y h
      induction h with
      | @single y h =>
        refine ⟨1, one_pos, fun i => if i = 0 then x else y, rfl, rfl, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        simpa using h
      | @tail y z _ h ih =>
        obtain ⟨n, hn, w, hw0, hwn, hw⟩ := ih
        refine ⟨n + 1, n.succ_pos, fun i => if i ≤ n then w i else z, by simpa using hw0, by simp,
          fun i hi => ?_⟩
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
        · simpa [hi.le, Nat.succ_le_of_lt hi] using hw i hi
        · simpa [hwn] using h
    obtain ⟨n, hn, w, h0, h1, hw⟩ := key v v hv
    exact ⟨n, hn, w, h0.trans h1.symm, hw⟩
  classical
  obtain ⟨hn, w, hw0, hw⟩ := Nat.find_spec hex
  have hmin : ∀ m, 0 < m → m < Nat.find hex → ∀ w : ℕ → V, w 0 = w m →
      ¬ ∀ i < m, (w i, w (i + 1)) ∈ S := fun m hm hlt w h0 h =>
    Nat.find_min hex hlt ⟨hm, w, h0, h⟩
  generalize Nat.find hex = n at hn hw0 hw hmin
  -- the walk has at least two edges
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    rcases n with _ | _ | m
    · omega
    · exact (hS _ _ (hw 0 one_pos) hw0).elim
    · exact ⟨m, rfl⟩
  have hinj : ∀ i j, i < j → j < m + 2 → w i ≠ w j := by
    intro i j hij hj h
    refine hmin (j - i) (by omega) (by omega) (fun k => w (i + k)) (by simpa [hij.le] using h) ?_
    intro k hk
    exact hw (i + k) (by omega)
  refine ⟨m, fun i => w i, fun i j h => ?_, ?_⟩
  · rcases lt_trichotomy i j with hij | hij | hij
    exacts [(hinj i j hij j.2 h).elim, hij, (hinj j i hij i.2 h.symm).elim]
  · rintro ⟨a, b⟩ hab
    obtain ⟨i, rfl, rfl⟩ := mem_directedCycle.1 (Finset.mem_coe.1 hab)
    have h := hw i i.2
    rcases eq_or_ne i (Fin.last (m + 1)) with rfl | hi
    · have e : w ((Fin.last (m + 1) + 1 : Fin (m + 2)) : ℕ) = w (m + 1 + 1) := by
        rw [Fin.last_add_one]
        exact hw0
      change (w _, w _) ∈ S
      rw [e]
      exact h
    · have e : ((i + 1 : Fin (m + 2)) : ℕ) = i + 1 :=
        Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)
      change (w _, w _) ∈ S
      rwa [e]

/-- A directed cycle contains no two edges with the same end vertex. -/
theorem eq_of_mem_directedCycle {m : ℕ} {c : Fin (m + 2) → V} (hc : Function.Injective c)
    {a b x : V} (ha : (a, x) ∈ directedCycle c) (hb : (b, x) ∈ directedCycle c) : a = b := by
  obtain ⟨i, rfl, hi⟩ := mem_directedCycle.1 ha
  obtain ⟨j, rfl, hj⟩ := mem_directedCycle.1 hb
  exact congrArg c (add_right_cancel (hc (hi.trans hj.symm)))

/-- A directed cycle has a closed walk. -/
theorem transGen_directedCycle {m : ℕ} (c : Fin (m + 2) → V) :
    TransGen (fun a b => (a, b) ∈ directedCycle c) (c 0) (c 0) := by
  have hstep : ∀ i, (c i, c (i + 1)) ∈ directedCycle c := fun i => mem_directedCycle.2 ⟨i, rfl, rfl⟩
  have key : ∀ k : ℕ, (hk : k < m + 2) →
      ReflTransGen (fun a b => (a, b) ∈ directedCycle c) (c 0) (c ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl
    | succ k ih =>
      refine fun hk => (ih (by omega)).tail ?_
      have := hstep ⟨k, by omega⟩
      convert this using 3
      refine Fin.ext ?_
      rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]
  refine TransGen.tail' (key (m + 1) (by omega)) ?_
  have := hstep (Fin.last (m + 1))
  rwa [Fin.last_add_one] at this

/-- Every proper subset of a directed cycle is a directed forest. -/
theorem isDirectedForest_of_ssubset_directedCycle {m : ℕ} {c : Fin (m + 2) → V}
    (hc : Function.Injective c) {T : Finset (V × V)} (hT : T ⊂ directedCycle c) :
    IsDirectedForest (T : Set (V × V)) := by
  refine ⟨fun a b x ha hb => eq_of_mem_directedCycle hc (hT.subset ha) (hT.subset hb),
    fun v hv => hT.not_subset ?_⟩
  -- the vertices on closed walks are closed under successors
  have hsucc : ∀ i, TransGen (fun a b => (a, b) ∈ (T : Set (V × V))) (c i) (c i) →
      (c i, c (i + 1)) ∈ T ∧ TransGen (fun a b => (a, b) ∈ (T : Set (V × V))) (c (i + 1))
        (c (i + 1)) := by
    intro i hi
    obtain ⟨y, hy, hy'⟩ := TransGen.head'_iff.1 hi
    obtain ⟨j, hj, rfl⟩ := mem_directedCycle.1 (hT.subset (Finset.mem_coe.1 hy))
    obtain rfl := hc hj
    exact ⟨hy, TransGen.tail' hy' hy⟩
  obtain ⟨i, rfl⟩ : ∃ i, c i = v := by
    obtain ⟨y, hy, -⟩ := TransGen.head'_iff.1 hv
    obtain ⟨j, hj, -⟩ := mem_directedCycle.1 (hT.subset (Finset.mem_coe.1 hy))
    exact ⟨j, hj⟩
  have hall : ∀ k, TransGen (fun a b => (a, b) ∈ (T : Set (V × V))) (c (i + k)) (c (i + k)) := by
    intro k
    induction k using Fin.induction with
    | zero => simpa using hv
    | succ k ih =>
      have := (hsucc _ ih).2
      rwa [add_assoc, Fin.coeSucc_eq_succ] at this
  rintro ⟨a, b⟩ hab
  obtain ⟨j, rfl, rfl⟩ := mem_directedCycle.1 hab
  have h := (hsucc _ (hall (j - i))).1
  rwa [add_sub_cancel] at h

/-- **The minimal nonsimplices of the complex of directed forests**, among the sets of edges without
loops, are the pairs of edges with the same end vertex and the directed cycles. -/
theorem isMinimalNonFace_directedForestComplex_iff {S : Finset (V × V)}
    (hS : ∀ a b, (a, b) ∈ S → a ≠ b) :
    (directedForestComplex V).IsMinimalNonFace S ↔
      (∃ a b c, a ≠ b ∧ S = {(a, c), (b, c)}) ∨
        ∃ (m : ℕ) (c : Fin (m + 2) → V), Function.Injective c ∧ S = directedCycle c := by
  rw [isMinimalNonFace_iff]
  -- the listed sets are not simplices
  have hpair : ∀ a b c : V, a ≠ b → ({(a, c), (b, c)} : Finset (V × V)) ∉ directedForestComplex V :=
    fun a b c hab h => hab (h.2.eq_of_mem (c := c) (by simp) (by simp))
  have hcycle : ∀ (m : ℕ) (c : Fin (m + 2) → V), directedCycle c ∉ directedForestComplex V :=
    fun m c h => h.2.acyclic _ (transGen_directedCycle c)
  constructor
  · rintro ⟨hne, hmem, hmin⟩
    have heq : ∀ T ⊆ S, T.Nonempty → T ∉ directedForestComplex V → S = T := fun T hT hT0 hTn => by
      by_contra h
      exact hTn (hmin hT0 (lt_of_le_of_ne hT (Ne.symm h)))
    by_cases h : ∃ a b c, a ≠ b ∧ (a, c) ∈ S ∧ (b, c) ∈ S
    · obtain ⟨a, b, c, hab, ha, hb⟩ := h
      exact Or.inl ⟨a, b, c, hab, heq _ (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
        ⟨_, Finset.mem_insert_self _ _⟩ (hpair a b c hab)⟩
    · have hv : ∃ v, TransGen (fun a b => (a, b) ∈ (S : Set (V × V))) v v := by
        by_contra! hv
        exact hmem ⟨hne, fun a b c ha hb => by_contra fun hab => h ⟨a, b, c, hab, ha, hb⟩, hv⟩
      obtain ⟨v, hv⟩ := hv
      obtain ⟨m, c, hc, hcS⟩ := exists_directedCycle (S := (S : Set (V × V))) hS hv
      exact Or.inr ⟨m, c, hc, heq _ (Finset.coe_subset.1 hcS)
        (Finset.univ_nonempty.image _) (hcycle m c)⟩
  · rintro (⟨a, b, c, hab, rfl⟩ | ⟨m, c, hc, rfl⟩)
    · refine ⟨⟨_, Finset.mem_insert_self _ _⟩, hpair a b c hab, fun T hT hTS => ?_⟩
      have hcard := Finset.card_lt_card hTS
      rw [Finset.card_pair fun h => hab (Prod.mk.inj h).1] at hcard
      obtain ⟨⟨x, y⟩, rfl⟩ := Finset.card_eq_one.1 (by have := hT.card_pos; omega : T.card = 1)
      exact singleton_mem_directedForestComplex.2
        (hS x y (hTS.subset (Finset.mem_singleton_self _)))
    · exact ⟨Finset.univ_nonempty.image _, hcycle m c, fun T hT hTS =>
        ⟨hT, isDirectedForest_of_ssubset_directedCycle hc hTS⟩⟩

end TopComb
