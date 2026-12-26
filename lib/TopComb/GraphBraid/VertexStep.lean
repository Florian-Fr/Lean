module

public import TopComb.GraphBraid.Occupancy
public import TopComb.GraphBraid.VertexExpansion

/-!
# Adding a vertex to the occupation numbers of a graph

Let `Γ` be a finite graph and `S` a set of vertices. This module compares the homology of the poset
of the occupation numbers with states only at the vertices of `S` with that for `S ∪ {v}`. If no
loop is at `v` and if all edges at `v` with one exception have no end in `S`, then the homology for
`S ∪ {v}` is free if the one for `S` is, and the ranks are related by the exact sequence of a vertex
expansion.

## Main definitions

* `TopComb.Multigraph.occupancyPart Γ S J n`: the occupation numbers with total `n` such that the
  vertices outside `S` are empty and no point is in the middle of the edges in `J`.
* `TopComb.Multigraph.IsUntouched Γ S e`: no end of the edge `e` is in `S`.

## Main results

* `TopComb.Multigraph.finrank_occupancyPart_insert_edge`: the ranks for `J ∪ {e}`, if `e` is
  untouched by `S`.
* `TopComb.Multigraph.finrank_occupancyPart_insert_vertex`: the ranks for `S ∪ {v}`.

## References

* D. Farley, *Homology of tree braid groups*, in: Topological and Asymptotic Aspects of Group
  Theory, Contemp. Math. 394 (2006), 101–112.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set Module
open scoped Classical

universe u v w

namespace TopComb

/-! ### Homology of finite disjoint unions -/

section Ranks

variable {R : Type w} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {i : ℕ}

/-- A direct summand of a finitely generated free module over a principal ideal domain. -/
theorem free_and_finite_of_leftInverse {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M] (f : N →ₗ[R] M)
    (g : M →ₗ[R] N) (h : Function.LeftInverse g f) : Module.Free R N ∧ Module.Finite R N :=
  ⟨.of_equiv (LinearEquiv.ofInjective f h.injective).symm, .of_surjective g h.surjective⟩

variable {P D : Type w} [PartialOrder P] [Fintype D] {f : P → D}

/-- If the homology of a disjoint union is free, then the homology of the parts is free, and its
rank is the sum of the ranks of the parts. -/
theorem finrank_orderHomology_eq_sum (hf : ∀ p q, p ≤ q → f p = f q)
    [Module.Free R (orderHomology R i P)] [Module.Finite R (orderHomology R i P)] :
    (∀ d, Module.Free R (orderHomology R i {p | f p = d}) ∧
      Module.Finite R (orderHomology R i {p | f p = d})) ∧
    finrank R (orderHomology R i P) = ∑ d, finrank R (orderHomology R i {p | f p = d}) := by
  let e := orderHomologyPiEquiv (R := R) (i := i) hf
  have : Module.Free R (∀ d, orderHomology R i {p | f p = d}) := .of_equiv e.symm
  have : Module.Finite R (∀ d, orderHomology R i {p | f p = d}) := .equiv e.symm
  have h1 : ∀ d, Module.Free R (orderHomology R i {p | f p = d}) ∧
      Module.Finite R (orderHomology R i {p | f p = d}) := fun d =>
    free_and_finite_of_leftInverse
      (LinearMap.single R (fun d => orderHomology R i {p | f p = d}) d) (LinearMap.proj d)
      fun z => Pi.single_eq_same (M := fun d => orderHomology R i {p | f p = d}) d z
  have := fun d => (h1 d).1
  have := fun d => (h1 d).2
  exact ⟨h1, by rw [← e.finrank_eq, finrank_pi_fintype]⟩

end Ranks

namespace Multigraph

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-! ### Changing the state of a vertex -/

namespace Occupancy

/-- The state of the vertex `v` is replaced by `o`. -/
def setState (s : Γ.Occupancy) (v : V) (o : Option (Option (Γ.HalfEdge v))) : Γ.Occupancy :=
  ⟨Function.update s.state v o, s.count⟩

/-- A point is put into the middle of the edge `e`. -/
def addPoint (s : Γ.Occupancy) (e : E) : Γ.Occupancy :=
  ⟨s.state, fun e' => s.count e' + if e' = e then 1 else 0⟩

@[simp]
theorem setState_state_self (s : Γ.Occupancy) (v : V) (o : Option (Option (Γ.HalfEdge v))) :
    (s.setState v o).state v = o := Function.update_self _ _ _

theorem setState_state_of_ne (s : Γ.Occupancy) {v w : V} (o : Option (Option (Γ.HalfEdge v)))
    (h : w ≠ v) : (s.setState v o).state w = s.state w := Function.update_of_ne h _ _

theorem setState_setState (s : Γ.Occupancy) (v : V) (o o' : Option (Option (Γ.HalfEdge v))) :
    (s.setState v o).setState v o' = s.setState v o' :=
  Occupancy.ext (Function.update_idem _ _ _) rfl

theorem setState_eq_self {s : Γ.Occupancy} {v : V} {o : Option (Option (Γ.HalfEdge v))}
    (h : s.state v = o) : s.setState v o = s :=
  Occupancy.ext (by rw [← h]; exact Function.update_eq_self _ _) rfl

theorem pushed_congr {s t s' t' : Γ.Occupancy} {e : E} {v : V} (h : s.state v = s'.state v)
    (h' : t.state v = t'.state v) : pushed s t e v = pushed s' t' e v := by
  rw [pushed, pushed, h, h']

variable [Fintype V]

/-- The order in terms of the state of one vertex and of the states of the other vertices. -/
theorem le_iff_at (v : V) {s t : Γ.Occupancy} : s ≤ t ↔ (s.state v = t.state v ∨
      (∃ h, t.state v = some (some h)) ∧ ∀ h, s.state v ≠ some (some h)) ∧
    (∀ w ≠ v, s.state w = t.state w ∨
      (∃ h, t.state w = some (some h)) ∧ ∀ h, s.state w ≠ some (some h)) ∧
    ∀ e, s.count e = t.count e + (pushed s t e v + ∑ w ∈ Finset.univ.erase v, pushed s t e w) := by
  rw [le_def]
  simp only [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  constructor
  · exact fun h => ⟨h.1 v, fun w _ => h.1 w, h.2⟩
  · exact fun h => ⟨fun w => if hw : w = v then hw ▸ h.1 else h.2.1 w hw, h.2.2⟩

/-- The order after a change of the state of one vertex. -/
theorem setState_le_setState_iff {s t : Γ.Occupancy} {v : V} (hs : s.state v = none)
    (ht : t.state v = none) (o : Option (Option (Γ.HalfEdge v))) :
    s.setState v o ≤ t.setState v o ↔ s ≤ t := by
  rw [le_iff_at v, le_iff_at v (s := s)]
  refine and_congr (iff_of_true (Or.inl (by simp)) (Or.inl (hs.trans ht.symm)))
    (and_congr (forall₂_congr fun w hw => ?_) (forall_congr' fun e => ?_))
  · rw [setState_state_of_ne _ _ hw, setState_state_of_ne _ _ hw]
  · rw [pushed_eq_zero (s := s) (hs.trans ht.symm), pushed_eq_zero (by simp),
      Finset.sum_congr rfl fun w hw => pushed_congr
        (setState_state_of_ne s o (Finset.ne_of_mem_erase hw))
        (setState_state_of_ne t o (Finset.ne_of_mem_erase hw))]
    rfl

theorem le_setState_iff {s t : Γ.Occupancy} {v : V} (hs : s.state v = none)
    (ht : t.state v = none) (h : Γ.HalfEdge v) :
    s ≤ t.setState v (some (some h)) ↔ s ≤ t.addPoint h.1.1 := by
  rw [le_iff_at v, le_iff_at v (t := t.addPoint _)]
  refine and_congr (iff_of_true (Or.inr ⟨⟨h, by simp⟩, by simp [hs]⟩) (Or.inl (hs.trans ht.symm)))
    (and_congr (forall₂_congr fun w hw => ?_) (forall_congr' fun e => ?_))
  · rw [setState_state_of_ne _ _ hw]
    rfl
  · rw [pushed_eq_zero (t := t.addPoint _) (hs.trans ht.symm), zero_add,
      Finset.sum_congr rfl fun w hw => pushed_congr (s' := s) (t' := t.addPoint h.1.1) rfl
        (setState_state_of_ne t _ (Finset.ne_of_mem_erase hw))]
    have h1 : pushed s (t.setState v (some (some h))) e v = if e = h.1.1 then 1 else 0 := by
      rw [pushed, setState_state_self]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨-, h', h1, h2⟩
        cases h1
        exact h2.symm
      · rintro rfl
        exact ⟨hs, h, rfl, rfl⟩
    rw [h1, ← add_assoc]
    rfl

theorem setState_le_setState_iff' {s t : Γ.Occupancy} {v : V} (hs : s.state v = none)
    (ht : t.state v = none) (h : Γ.HalfEdge v) :
    s.setState v (some none) ≤ t.setState v (some (some h)) ↔ s ≤ t := by
  rw [le_iff_at v, le_iff_at v (s := s)]
  refine and_congr (iff_of_true (Or.inr ⟨⟨h, by simp⟩, by simp⟩) (Or.inl (hs.trans ht.symm)))
    (and_congr (forall₂_congr fun w hw => ?_) (forall_congr' fun e => ?_))
  · rw [setState_state_of_ne _ _ hw, setState_state_of_ne _ _ hw]
  · have h1 : pushed (s.setState v (some none)) (t.setState v (some (some h))) e v = 0 :=
      ite_eq_right fun h1 => by simp at h1
    rw [pushed_eq_zero (s := s) (hs.trans ht.symm), h1,
      Finset.sum_congr rfl fun w hw => pushed_congr
        (setState_state_of_ne s _ (Finset.ne_of_mem_erase hw))
        (setState_state_of_ne t _ (Finset.ne_of_mem_erase hw))]
    rfl

/-- The numbers of points on an edge are equal if no point moves on the edge. -/
theorem count_eq_of_le {s t : Γ.Occupancy} (h : s ≤ t) {e : E}
    (he : ∀ v (k : Γ.HalfEdge v), t.state v = some (some k) → k.1.1 ≠ e) :
    s.count e = t.count e := by
  rw [h.2, Finset.sum_eq_zero, add_zero]
  exact fun v _ => ite_eq_right fun h1 => by
    obtain ⟨-, k, hk, h2⟩ := h1
    exact he v k hk h2

variable [Fintype E]

theorem total_setState {s : Γ.Occupancy} {v : V} (hs : s.state v = none)
    (o : Option (Γ.HalfEdge v)) : (s.setState v (some o)).total = s.total + 1 := by
  rw [total, total, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun w => if s.state w = none then 0 else 1) (Finset.mem_univ v), hs,
    setState_state_self,
    Finset.sum_congr rfl fun w hw => by
      rw [setState_state_of_ne s _ (Finset.ne_of_mem_erase hw)]]
  simp only [reduceCtorEq, ite_true, ite_false, zero_add]
  change _ + ∑ e, s.count e = _
  omega

theorem total_addPoint (s : Γ.Occupancy) (e : E) : (s.addPoint e).total = s.total + 1 := by
  rw [total, total, add_assoc]
  congr 1
  simp [addPoint, Finset.sum_add_distrib]

omit [Fintype V] [Fintype E] in
theorem exists_addPoint_eq {s : Γ.Occupancy} {e : E} (h : s.count e ≠ 0) :
    ∃ t : Γ.Occupancy, t.addPoint e = s :=
  ⟨⟨s.state, fun e' => s.count e' - if e' = e then 1 else 0⟩, Occupancy.ext rfl (funext fun e' => by
    change s.count e' - _ + _ = _
    by_cases h' : e' = e
    · subst h'
      simp only [ite_true]
      omega
    · simp only [h', ite_false]
      omega)⟩

omit [Fintype E] in
theorem addPoint_le_addPoint_iff {s t : Γ.Occupancy} {e : E} :
    s.addPoint e ≤ t.addPoint e ↔ s ≤ t := by
  refine and_congr Iff.rfl (forall_congr' fun e' => ?_)
  change s.count e' + _ = t.count e' + _ + ∑ v, pushed s t e' v ↔ _
  omega

theorem count_le_total (s : Γ.Occupancy) (e : E) : s.count e ≤ s.total :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (Nat.le_add_left _ _)

end Occupancy

/-! ### The parts of the poset -/

variable [Fintype V] [Fintype E]

variable (Γ) in
/-- The occupation numbers with total `n` such that the vertices outside `S` are empty and no point
is in the middle of the edges in `J`. -/
def occupancyPart (S : Finset V) (J : Finset E) (n : ℕ) : Set Γ.Occupancy :=
  {s | s.total = n ∧ (∀ v ∉ S, s.state v = none) ∧ ∀ e ∈ J, s.count e = 0}

variable (Γ) in
/-- The edge `e` has no end in `S`. -/
def IsUntouched (S : Finset V) (e : E) : Prop := ∀ c, Γ.ends e c ∉ S

variable {S : Finset V} {J : Finset E} {n : ℕ}

theorem count_eq_of_isUntouched {s t : Γ.Occupancy} (ht : t ∈ Γ.occupancyPart S J n)
    (h : s ≤ t) {e : E} (he : Γ.IsUntouched S e) : s.count e = t.count e := by
  refine Occupancy.count_eq_of_le h fun v k hk hke => he k.1.2 ?_
  rw [← hke, k.2]
  by_contra hv
  rw [ht.2.1 v hv] at hk
  cases hk

instance finite_occupancyPart : Finite (Γ.occupancyPart S J n) := by
  have : Finite {s : Γ.Occupancy | s.total = n} := .of_equiv _ (occupancyOrbitIso Γ n).toEquiv
  exact ((toFinite {s : Γ.Occupancy | s.total = n}).subset fun _ hs => And.left hs).to_subtype

/-! ### Edges without ends in the set of vertices -/

section Edge

variable {e : E}

/-- Whether no point is in the middle of the edge `e`. -/
private def isFree (e : E) (s : Γ.occupancyPart S J n) : ULift.{max u v} Bool :=
  ⟨decide (s.1.count e = 0)⟩

private theorem isFree_eq_true {s : Γ.occupancyPart S J n} :
    isFree e s = ⟨true⟩ ↔ s.1.count e = 0 := by simp [isFree, ULift.ext_iff]

private theorem isFree_eq_false {s : Γ.occupancyPart S J n} :
    isFree e s = ⟨false⟩ ↔ s.1.count e ≠ 0 := by simp [isFree, ULift.ext_iff]

private theorem isFree_eq_of_le (he : Γ.IsUntouched S e) (s t : Γ.occupancyPart S J n)
    (h : s ≤ t) : isFree e s = isFree e t := by
  rw [isFree, isFree, count_eq_of_isUntouched t.2 h he]

private def freeIso (S : Finset V) (J : Finset E) (n : ℕ) (e : E) :
    Γ.occupancyPart S (insert e J) n ≃o {s : Γ.occupancyPart S J n | isFree e s = ⟨true⟩} :=
  RelIso.ofSurjective (⟨⟨fun s => ⟨⟨s.1, s.2.1, s.2.2.1, fun e' he' =>
    s.2.2.2 e' (Finset.mem_insert_of_mem he')⟩, isFree_eq_true.2 (s.2.2.2 e
      (Finset.mem_insert_self _ _))⟩, fun _ _ h => Subtype.ext (congrArg (fun x => x.1.1) h)⟩,
      Iff.rfl⟩ : _ ↪o _) fun ⟨⟨s, h1, h2, h3⟩, h4⟩ => ⟨⟨s, h1, h2, fun e' he' => by
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact isFree_eq_true.1 h4
        · exact h3 e' he'⟩, rfl⟩

private theorem addPoint_mem (heJ : e ∉ J) (s : Γ.occupancyPart S J n) :
    s.1.addPoint e ∈ Γ.occupancyPart S J (n + 1) :=
  ⟨(s.1.total_addPoint e).trans (congrArg (· + 1) s.2.1), s.2.2.1, fun e' he' => by
    change s.1.count e' + _ = 0
    rw [s.2.2.2 e' he', ite_eq_right fun h => heJ (by rwa [← h])]⟩

private def addPointEmb (heJ : e ∉ J) : Γ.occupancyPart S J n ↪o
    {s : Γ.occupancyPart S J (n + 1) | isFree e s = ⟨false⟩} :=
  OrderEmbedding.ofMapLEIff (fun s => ⟨⟨s.1.addPoint e, addPoint_mem heJ s⟩, isFree_eq_false.2 (by
    simp [Occupancy.addPoint])⟩) fun _ _ => Occupancy.addPoint_le_addPoint_iff

private def addPointIso (heJ : e ∉ J) : Γ.occupancyPart S J n ≃o
    {s : Γ.occupancyPart S J (n + 1) | isFree e s = ⟨false⟩} :=
  RelIso.ofSurjective (addPointEmb heJ) fun ⟨⟨s, h1, h2, h3⟩, h4⟩ => by
    obtain ⟨t, rfl⟩ := Occupancy.exists_addPoint_eq (isFree_eq_false.1 h4)
    exact ⟨⟨t, Nat.succ_injective ((t.total_addPoint e).symm.trans h1), h2,
      fun e' he' => (Nat.add_eq_zero_iff.1 (h3 e' he')).1⟩, rfl⟩

variable {R : Type (max u v)} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {i : ℕ}

/-- **An edge without ends in `S`.** The occupation numbers with a point on the edge `e` arise from
those with one point less. -/
theorem finrank_occupancyPart_insert_edge (he : Γ.IsUntouched S e) (heJ : e ∉ J)
    [Module.Free R (orderHomology R i (Γ.occupancyPart S J (n + 1)))]
    [Module.Finite R (orderHomology R i (Γ.occupancyPart S J (n + 1)))] :
    finrank R (orderHomology R i (Γ.occupancyPart S J (n + 1))) =
      finrank R (orderHomology R i (Γ.occupancyPart S (insert e J) (n + 1))) +
        finrank R (orderHomology R i (Γ.occupancyPart S J n)) := by
  rw [(finrank_orderHomology_eq_sum (R := R) (i := i) (isFree_eq_of_le (n := n + 1) he)).2,
    (orderHomologyCongr (freeIso S J (n + 1) e)).finrank_eq,
    (orderHomologyCongr (addPointIso (S := S) (n := n) heJ)).finrank_eq,
    ← Equiv.ulift.symm.sum_comp, Fintype.sum_bool]
  rfl

/-- The homology for `J ∪ {e}` is free if the homology for `J` is. -/
theorem free_occupancyPart_insert_edge (he : Γ.IsUntouched S e)
    [Module.Free R (orderHomology R i (Γ.occupancyPart S J n))]
    [Module.Finite R (orderHomology R i (Γ.occupancyPart S J n))] :
    Module.Free R (orderHomology R i (Γ.occupancyPart S (insert e J) n)) ∧
      Module.Finite R (orderHomology R i (Γ.occupancyPart S (insert e J) n)) := by
  obtain ⟨h1, h2⟩ := (finrank_orderHomology_eq_sum (R := R) (i := i)
    (isFree_eq_of_le (J := J) (n := n) he)).1 ⟨true⟩
  exact ⟨.of_equiv (orderHomologyCongr (freeIso S J n e)).symm,
    .equiv (orderHomologyCongr (freeIso S J n e)).symm⟩

end Edge

/-- There is exactly one element with total zero. -/
theorem nonempty_unique_occupancyPart_zero : Nonempty (Unique (Γ.occupancyPart S J 0)) := by
  refine ⟨⟨⟨⟨⟨fun _ => none, fun _ => 0⟩, by simp [Occupancy.total], fun _ _ => rfl,
    fun _ _ => rfl⟩⟩, fun ⟨s, h, _, _⟩ => Subtype.ext ?_⟩⟩
  rw [Occupancy.total, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff] at h
  exact Occupancy.ext (funext fun v => by simpa using h.1 v (Finset.mem_univ v))
    (funext fun e => h.2 e (Finset.mem_univ e))

end Multigraph

/-! ### The vertex expansion -/

namespace Multigraph

variable {V E : Type u} [Fintype V] [Fintype E] {Γ : Multigraph V E} {S : Finset V} {n : ℕ} {v : V}

section Expansion

private def emptyMap (S : Finset V) (n : ℕ) (v : V) :
    Γ.occupancyPart S ∅ (n + 1) →o Γ.occupancyPart (insert v S) ∅ (n + 1) :=
  ⟨fun s => ⟨s.1, s.2.1, fun w hw => s.2.2.1 w fun h => hw (Finset.mem_insert_of_mem h), s.2.2.2⟩,
    fun _ _ h => h⟩

private theorem setState_mem (hv : v ∉ S) (s : Γ.occupancyPart S ∅ n) (o : Option (Γ.HalfEdge v)) :
    s.1.setState v (some o) ∈ Γ.occupancyPart (insert v S) ∅ (n + 1) :=
  ⟨(Occupancy.total_setState (s.2.2.1 v hv) o).trans (congrArg (· + 1) s.2.1), fun w hw => by
    rw [Occupancy.setState_state_of_ne _ _ fun h => hw (by
      rw [h]; exact Finset.mem_insert_self _ _)]
    exact s.2.2.1 w fun h => hw (Finset.mem_insert_of_mem h), fun e he => by simp at he⟩

private def stateMap (hv : v ∉ S) (o : Option (Γ.HalfEdge v)) :
    Γ.occupancyPart S ∅ n →o Γ.occupancyPart (insert v S) ∅ (n + 1) :=
  ⟨fun s => ⟨s.1.setState v (some o), setState_mem hv s o⟩, fun s t h =>
    (Occupancy.setState_le_setState_iff (s.2.2.1 v hv) (t.2.2.1 v hv) _).2 h⟩

private def addMap (S : Finset V) (n : ℕ) (e : E) :
    Γ.occupancyPart S ∅ n →o Γ.occupancyPart S ∅ (n + 1) :=
  ⟨fun s => ⟨s.1.addPoint e, (s.1.total_addPoint e).trans (congrArg (· + 1) s.2.1), s.2.2.1,
    fun e he => by simp at he⟩, fun _ _ h => Occupancy.addPoint_le_addPoint_iff.2 h⟩

private theorem isVertexExpansion (hv : v ∉ S) :
    IsVertexExpansion (fun h : Γ.HalfEdge v => addMap S n h.1.1) (emptyMap S n v)
      (stateMap hv none) fun h => stateMap hv (some h) where
  exists_eq := by
    rintro ⟨p, h1, h2, h3⟩
    have hp : p.setState v none ∈ Γ.occupancyPart S ∅ (p.setState v none).total :=
      ⟨rfl, fun w hw => by
        by_cases h : w = v
        · subst h
          simp
        · rw [Occupancy.setState_state_of_ne _ _ h]
          exact h2 w fun h' => (Finset.mem_insert.1 h').elim h hw, fun e he => by simp at he⟩
    have key : ∀ o, p.state v = some o → ∃ s : Γ.occupancyPart S ∅ n, s.1.setState v (some o) = p :=
      fun o ho => by
        have h4 : (p.setState v none).setState v (some o) = p := by
          rw [Occupancy.setState_setState, Occupancy.setState_eq_self ho]
        have h5 := Occupancy.total_setState (s := p.setState v none) (v := v) (by simp) o
        rw [h4, h1] at h5
        exact ⟨⟨p.setState v none, (Nat.succ_injective h5).symm ▸ hp⟩, h4⟩
    rcases ho : p.state v with _ | _ | h
    · exact Or.inl ⟨⟨p, h1, fun w hw => by
        by_cases h : w = v
        · rw [h, ho]
        · exact h2 w fun h' => (Finset.mem_insert.1 h').elim h hw, h3⟩, rfl⟩
    · obtain ⟨s, hs⟩ := key _ ho
      exact Or.inr (Or.inl ⟨s, Subtype.ext hs⟩)
    · obtain ⟨s, hs⟩ := key _ ho
      exact Or.inr (Or.inr ⟨h, s, Subtype.ext hs⟩)
  a_le h := h
  b_le {s t} h := (Occupancy.setState_le_setState_iff (s.2.2.1 v hv) (t.2.2.1 v hv) _).1 h
  c_le {h h' s t} hst := by
    have h1 : h = h' := by
      have h1 := (Occupancy.le_def.1 hst).1 v
      change (s.1.setState v (some (some h))).state v = (t.1.setState v (some (some h'))).state v ∨
        _ ∧ ∀ k, (s.1.setState v (some (some h))).state v ≠ _ at h1
      rw [Occupancy.setState_state_self, Occupancy.setState_state_self] at h1
      rcases h1 with h1 | h1
      · cases h1
        rfl
      · exact (h1.2 h rfl).elim
    subst h1
    exact ⟨rfl, (Occupancy.setState_le_setState_iff (s.2.2.1 v hv) (t.2.2.1 v hv) _).1 hst⟩
  a_le_c {s h t} := Occupancy.le_setState_iff (s.2.2.1 v hv) (t.2.2.1 v hv) h
  b_le_c {s h t} := Occupancy.setState_le_setState_iff' (s.2.2.1 v hv) (t.2.2.1 v hv) h
  not_c_le_a {h s t} hst := by
    have h1 := (Occupancy.le_def.1 hst).1 v
    change (s.1.setState v (some (some h))).state v = t.1.state v ∨
      (∃ k, t.1.state v = _) ∧ _ at h1
    rw [Occupancy.setState_state_self, t.2.2.1 v hv] at h1
    simp at h1
  not_c_le_b {h s t} hst := by
    have h1 := (Occupancy.le_def.1 hst).1 v
    change (s.1.setState v (some (some h))).state v = (t.1.setState v (some none)).state v ∨
      (∃ k, (t.1.setState v (some none)).state v = _) ∧ _ at h1
    rw [Occupancy.setState_state_self, Occupancy.setState_state_self] at h1
    simp at h1
  not_a_le_b {s t} hst := by
    have h1 := (Occupancy.le_def.1 hst).1 v
    change s.1.state v = (t.1.setState v (some none)).state v ∨
      (∃ k, (t.1.setState v (some none)).state v = _) ∧ _ at h1
    rw [Occupancy.setState_state_self, s.2.2.1 v hv] at h1
    simp at h1
  not_b_le_a {s t} hst := by
    have h1 := (Occupancy.le_def.1 hst).1 v
    change (s.1.setState v (some none)).state v = t.1.state v ∨
      (∃ k, t.1.state v = _) ∧ _ at h1
    rw [Occupancy.setState_state_self, t.2.2.1 v hv] at h1
    simp at h1

end Expansion

/-! ### The reduction -/

section Reduction

variable (h₀ : Γ.HalfEdge v)

/-- The edges at `v`, without the edge of `h₀`. -/
def otherEdges (h₀ : Γ.HalfEdge v) : Finset E := (Finset.univ.erase h₀).image fun h => h.1.1

/-- All points on the other edges at `v` are moved to the edge of `h₀`. -/
private def collect (s : Γ.Occupancy) : Γ.Occupancy :=
  ⟨s.state, fun e => if e ∈ otherEdges h₀ then 0 else
    s.count e + if e = h₀.1.1 then ∑ j ∈ otherEdges h₀, s.count j else 0⟩

variable (hv : v ∉ S) (hl : ∀ h h' : Γ.HalfEdge v, h.1.1 = h'.1.1 → h = h')
  (hS : ∀ h : Γ.HalfEdge v, h ≠ h₀ → Γ.IsUntouched S h.1.1)

omit [Fintype V] in
include hl in
private theorem notMem_otherEdges : h₀.1.1 ∉ otherEdges h₀ := fun h => by
  obtain ⟨h', h1, h2⟩ := Finset.mem_image.1 h
  exact Finset.ne_of_mem_erase h1 (hl _ _ h2)

omit [Fintype V] in
include hS in
private theorem isUntouched_of_mem {e : E} (he : e ∈ otherEdges h₀) : Γ.IsUntouched S e := by
  obtain ⟨h, h1, rfl⟩ := Finset.mem_image.1 he
  exact hS h (Finset.ne_of_mem_erase h1)

omit [Fintype V] in
include hl in
/-- The number of the other edges is the degree minus one. -/
theorem card_otherEdges : (otherEdges h₀).card + 1 = Γ.degree v := by
  rw [otherEdges, Finset.card_image_of_injective _ fun h h' => hl h h',
    Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, degree,
    Nat.card_eq_fintype_card]

omit [Fintype V] in
private theorem collect_count_of_mem (s : Γ.Occupancy) {e : E} (he : e ∈ otherEdges h₀) :
    (collect h₀ s).count e = 0 := ite_eq_left he

omit [Fintype V] in
private theorem collect_count_of_notMem (s : Γ.Occupancy) {e : E} (he : e ∉ otherEdges h₀) :
    (collect h₀ s).count e =
      s.count e + if e = h₀.1.1 then ∑ j ∈ otherEdges h₀, s.count j else 0 := ite_eq_right he

omit [Fintype V] [Fintype E] in
private theorem sum_addPoint (J : Finset E) (s : Γ.Occupancy) (e : E) :
    ∑ j ∈ J, (s.addPoint e).count j = ∑ j ∈ J, s.count j + if e ∈ J then 1 else 0 := by
  simp only [Occupancy.addPoint, Finset.sum_add_distrib, Finset.sum_ite_eq']

include hl in
private theorem total_collect (s : Γ.Occupancy) : (collect h₀ s).total = s.total := by
  have h0 := notMem_otherEdges h₀ hl
  rw [Occupancy.total, Occupancy.total]
  congr 1
  rw [← Finset.sum_compl_add_sum (otherEdges h₀),
    ← Finset.sum_compl_add_sum (otherEdges h₀) s.count,
    Finset.sum_eq_zero fun e he => collect_count_of_mem h₀ s he, add_zero,
    Finset.sum_congr rfl fun e he => collect_count_of_notMem h₀ s (Finset.mem_compl.1 he),
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_compl.2 h0)]

private def collectMap : Γ.occupancyPart S ∅ (n + 1) →o Γ.occupancyPart S ∅ (n + 1) where
  toFun s := ⟨collect h₀ s.1, (total_collect h₀ hl s.1).trans s.2.1, s.2.2.1,
    fun e he => by simp at he⟩
  monotone' s t h := by
    have h1 : ∀ e ∈ otherEdges h₀, s.1.count e = t.1.count e := fun e he =>
      count_eq_of_isUntouched t.2 h (isUntouched_of_mem h₀ hS he)
    refine ⟨h.1, fun e => ?_⟩
    have h2 := h.2 e
    change (collect h₀ s.1).count e = (collect h₀ t.1).count e +
      ∑ v, Occupancy.pushed s.1 t.1 e v
    by_cases he : e ∈ otherEdges h₀
    · have h3 := h1 e he
      rw [collect_count_of_mem h₀ _ he, collect_count_of_mem h₀ _ he]
      omega
    · have h3 : ∑ j ∈ otherEdges h₀, s.1.count j = ∑ j ∈ otherEdges h₀, t.1.count j :=
        Finset.sum_congr rfl h1
      rw [collect_count_of_notMem h₀ _ he, collect_count_of_notMem h₀ _ he, h3]
      omega

private def otherCount (s : Γ.occupancyPart S ∅ (n + 1)) : otherEdges h₀ → Fin (n + 2) :=
  fun e => ⟨s.1.count e, Nat.lt_succ_of_le ((s.1.count_le_total e).trans s.2.1.le)⟩

omit [Fintype V] in
private theorem collect_eq_self_iff {s : Γ.Occupancy} :
    collect h₀ s = s ↔ ∀ e ∈ otherEdges h₀, s.count e = 0 := by
  constructor
  · intro h e he
    rw [← h, collect_count_of_mem h₀ _ he]
  · refine fun h => Occupancy.ext rfl (funext fun e => ?_)
    by_cases he : e ∈ otherEdges h₀
    · rw [collect_count_of_mem h₀ _ he, h e he]
    · rw [collect_count_of_notMem h₀ _ he, Finset.sum_eq_zero h, ite_self, add_zero]

private theorem isReduction : IsExpansionReduction (fun h : Γ.HalfEdge v => addMap S n h.1.1) h₀
    (collectMap (n := n) h₀ hl hS) (fun s => ∑ e ∈ otherEdges h₀, s.1.count e)
      (otherCount (S := S) (n := n) h₀) where
  idem s := Subtype.ext ((collect_eq_self_iff h₀).2 fun e he => collect_count_of_mem h₀ _ he)
  apply_e h s := by
    rcases eq_or_ne h h₀ with rfl | hh
    · rfl
    have h1 : h.1.1 ∈ otherEdges h₀ :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hh, Finset.mem_univ _⟩)
    refine Subtype.ext (Occupancy.ext rfl (funext fun e => ?_))
    change (collect h₀ (s.1.addPoint h.1.1)).count e = (collect h₀ (s.1.addPoint h₀.1.1)).count e
    by_cases he : e ∈ otherEdges h₀
    · rw [collect_count_of_mem h₀ _ he, collect_count_of_mem h₀ _ he]
    · rw [collect_count_of_notMem h₀ _ he, collect_count_of_notMem h₀ _ he, sum_addPoint,
        sum_addPoint, ite_eq_left h1, ite_eq_right (notMem_otherEdges h₀ hl)]
      have h2 : e ≠ h.1.1 := fun h2 => he (h2 ▸ h1)
      simp only [Occupancy.addPoint, h2, ite_false]
      split_ifs <;> omega
  eq_of_le s t h := funext fun e => Fin.ext
    (count_eq_of_isUntouched t.2 h (isUntouched_of_mem h₀ hS e.2))
  exists_section d := by
    by_cases hd : ∀ e, (d e : ℕ) = 0
    · refine Or.inl fun s hs => Subtype.ext ((collect_eq_self_iff h₀).2 fun e he => ?_)
      rw [← hd ⟨e, he⟩, ← hs]
      rfl
    · obtain ⟨⟨e, he⟩, hd⟩ := not_forall.1 hd
      obtain ⟨h, h1, rfl⟩ := Finset.mem_image.1 he
      have key : ∀ s : {s : Γ.occupancyPart S ∅ (n + 1) | otherCount h₀ s = d},
          ∃ t, addMap S n h.1.1 t = s.1 := fun ⟨⟨s, h2, h3, h4⟩, h5⟩ => by
        obtain ⟨t, rfl⟩ := Occupancy.exists_addPoint_eq (s := s) (e := h.1.1) fun h6 => hd (by
          rw [← h5]
          exact h6)
        exact ⟨⟨t, Nat.succ_injective ((t.total_addPoint _).symm.trans h2), h3,
          fun e he => by simp at he⟩, rfl⟩
      choose s hs using key
      refine Or.inr ⟨h, ⟨s, fun x y hxy => (Occupancy.addPoint_le_addPoint_iff (e := h.1.1)).1 ?_⟩,
        fun x => ⟨hs x, ?_⟩⟩
      · have h2 : addMap S n h.1.1 (s x) ≤ addMap S n h.1.1 (s y) := by
          rw [hs, hs]
          exact hxy
        exact h2
      · conv_rhs => rw [← hs x]
        change ∑ e ∈ otherEdges h₀, ((s x).1.addPoint h₀.1.1).count e <
          ∑ e ∈ otherEdges h₀, ((s x).1.addPoint h.1.1).count e
        rw [sum_addPoint, sum_addPoint, ite_eq_left he, ite_eq_right (notMem_otherEdges h₀ hl)]
        exact Nat.lt_succ_self _

private def fixedIso : Γ.occupancyPart S (otherEdges h₀) (n + 1) ≃o
    {s : Γ.occupancyPart S ∅ (n + 1) | collectMap h₀ hl hS s = s} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun s => ⟨⟨s.1, s.2.1, s.2.2.1,
    fun e he => by simp at he⟩, Subtype.ext ((collect_eq_self_iff h₀).2 s.2.2.2)⟩)
      fun _ _ => Iff.rfl) fun ⟨⟨s, h1, h2, h3⟩, h4⟩ =>
        ⟨⟨s, h1, h2, (collect_eq_self_iff h₀).1 (congrArg Subtype.val h4)⟩, rfl⟩

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

include hv hl hS in
/-- **Adding a vertex.** Let `v ∉ S` be a vertex without loops, and suppose that all edges at `v`
with the exception of the edge of `h₀` have no end in `S`. If the homology of the occupation numbers
with states at `S` is free and finitely generated, then the same holds for `S ∪ {v}`, and the ranks
are determined by those for `S`. -/
theorem finrank_occupancyPart_insert_vertex
    (hfree : ∀ n i, Module.Free R (orderHomology R i (Γ.occupancyPart S ∅ n)) ∧
      Module.Finite R (orderHomology R i (Γ.occupancyPart S ∅ n))) :
    (∀ i, Module.Free R (orderHomology R i (Γ.occupancyPart (insert v S) ∅ (n + 1))) ∧
      Module.Finite R (orderHomology R i (Γ.occupancyPart (insert v S) ∅ (n + 1)))) ∧
    finrank R (orderHomology R 0 (Γ.occupancyPart (insert v S) ∅ (n + 1))) =
      finrank R (orderHomology R 0 (Γ.occupancyPart S (otherEdges h₀) (n + 1))) ∧
    ∀ i, finrank R (orderHomology R (i + 1) (Γ.occupancyPart (insert v S) ∅ (n + 1))) +
      finrank R (orderHomology R i (Γ.occupancyPart S ∅ (n + 1))) +
        finrank R (orderHomology R i (Γ.occupancyPart S ∅ n)) =
      finrank R (orderHomology R (i + 1) (Γ.occupancyPart S (otherEdges h₀) (n + 1))) +
        finrank R (orderHomology R i (Γ.occupancyPart S (otherEdges h₀) (n + 1))) +
          Γ.degree v * finrank R (orderHomology R i (Γ.occupancyPart S ∅ n)) := by
  obtain ⟨h1, h2, h3⟩ := (isVertexExpansion (n := n) hv).free_and_finrank (R := R)
    (isReduction (n := n) h₀ hl hS) (N := n + 2)
    (fun s => Nat.lt_succ_of_le (((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
      (Nat.le_add_left _ _)).trans s.2.1.le)) (hfree (n + 1)) (hfree n)
  have h4 : ∀ i, finrank R (orderHomology R i (Γ.occupancyPart S (otherEdges h₀) (n + 1))) =
      finrank R (orderHomology R i {s | collectMap (n := n) h₀ hl hS s = s}) := fun i =>
    (orderHomologyCongr (fixedIso h₀ hl hS)).finrank_eq
  refine ⟨h1, h2.trans (h4 0).symm, fun i => ?_⟩
  rw [h4, h4, h3, degree, Nat.card_eq_fintype_card]

end Reduction

end Multigraph

end TopComb
