module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TopComb.GraphBraid.UnorderedLeaves
public import TopComb.GraphBraid.VertexStep

/-!
# The homology of tree braid groups

This module determines the homology of the spaces of unordered points on a tree, and so the homology
of the braid groups of a tree: it is free, and the ranks depend only on the degrees of the vertices.
D. Farley proved that the ranks are the numbers of the critical cells of a discrete Morse function.
Here the ranks are given by a power series, and the proof does not use discrete Morse theory.

The finite graph `Γ` is a tree if its realization is connected and if it has one vertex more than it
has edges. The ranks are the coefficients of a power series in a variable `U` for the degree, whose
coefficients are power series in a variable `X` for the number of the points. The proof adds the
vertices one after the other, such that every new vertex has exactly one edge to the previous ones,
and uses the exact sequence of `TopComb.Multigraph.finrank_occupancyPart_insert_vertex`.

## Main definitions

* `TopComb.Multigraph.braidPoincareSeries R Γ`: the power series of the ranks of the homology of the
  spaces of unordered points on `Γ`.
* `TopComb.Multigraph.starSeries d`: the power series `1 - (1 - (d - 1) X) / (1 - X) ^ (d - 1)`.

## Main results

* `TopComb.Multigraph.free_homology_unordered_of_tree`: **the homology of the spaces of unordered
  points on a tree is free and finitely generated.**
* `TopComb.Multigraph.braidPoincareSeries_of_tree`: **the ranks of the homology of the spaces of
  unordered points on a tree.**
* `TopComb.Multigraph.mk_finrank_homology_unordered_of_tree`: the ranks in a fixed degree.
* `TopComb.Multigraph.finrank_homology_unordered_eq_of_degree`: trees with the same degrees have the
  same ranks.

## References

* D. Farley, *Homology of tree braid groups*, in: Topological and Asymptotic Aspects of Group
  Theory, Contemp. Math. 394 (2006), 101–112.
* D. Farley, L. Sabalka, *Discrete Morse theory and graph braid groups*, arXiv:math/0410539.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set Module PowerSeries CategoryTheory TauCeti.AbstractSimplicialComplex
open AbstractSimplicialComplex TopComb.InverseBundle AlgebraicTopology
open scoped Classical

universe u w

namespace TopComb

/-! ### The homology of a point -/

section Point

variable (R : Type w) [CommRing R] (i : ℕ) (P : Type w) [PartialOrder P]

/-- The homology of a poset with one element. -/
theorem free_and_finrank_orderHomology_of_unique [Unique P] :
    Module.Free R (orderHomology R i P) ∧ Module.Finite R (orderHomology R i P) ∧
      (Nontrivial R → finrank R (orderHomology R i P) = if i = 0 then 1 else 0) := by
  have h1 : ContractibleSpace (orderComplex P).Realization :=
    Nerve.contractibleSpace_realization_orderComplex_of_forall_le default fun p =>
      (Unique.eq_default p).le
  let e := ((ContractibleSpace.hequiv (orderComplex P).Realization
    PUnit.{w + 1}).some.singularHomologyIso (ModuleCat.of R R) i).toLinearEquiv
  rcases eq_or_ne i 0 with rfl | hi
  · let e' : orderHomology R 0 P ≃ₗ[R] R := e.trans
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{w} R) (ModuleCat.of R R)
        (TopCat.of PUnit.{w + 1}) ≪≫ Limits.coproductUniqueIso
          (fun _ : PUnit.{w + 1} => ModuleCat.of R R)).toLinearEquiv
    exact ⟨.of_equiv e'.symm, .equiv e'.symm, fun _ => by
      rw [e'.finrank_eq, finrank_self, ite_eq_left rfl]⟩
  · have h2 : Subsingleton (orderHomology R i P) := by
      have := ModuleCat.subsingleton_of_isZero
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{w} R) i
          (ModuleCat.of R R) (TopCat.of PUnit.{w + 1}) hi)
      exact e.toEquiv.subsingleton
    exact ⟨inferInstance, inferInstance, fun _ => by
      rw [finrank_zero_of_subsingleton, ite_eq_right hi]⟩

/-- The homology of the empty poset. -/
theorem subsingleton_orderHomology_of_isEmpty [IsEmpty P] : Subsingleton (orderHomology R i P) :=
  (orderHomologyPiEquiv (R := R) (i := i) (f := fun p : P => (isEmptyElim p : PEmpty.{w + 1}))
    fun p => isEmptyElim p).symm.toEquiv.subsingleton

end Point

namespace Multigraph

variable {V E : Type u} {Γ : Multigraph V E}

/-! ### Trees -/

section Tree

/-- In a connected graph, some edge leaves a given proper set of vertices. -/
theorem exists_edge_of_connectedSpace [ConnectedSpace Γ.Realization] {S : Set V} (h : S.Nonempty)
    (h' : S ≠ univ) : ∃ e c, Γ.ends e c ∈ S ∧ Γ.ends e (!c) ∉ S := by
  by_contra! hS
  have hS' : ∀ e c, Γ.ends e c ∈ S ↔ Γ.ends e false ∈ S := fun e c => by
    cases c
    · exact Iff.rfl
    · exact ⟨hS e true, hS e false⟩
  let U : Set Γ.Realization := {x | match x with
    | .vertex v => v ∈ S
    | .edge e _ => Γ.ends e false ∈ S}
  have h2 : ∀ e t, Γ.char e t ∈ U ↔ Γ.ends e false ∈ S := fun e t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [char_of_mem ht]
      exact Iff.rfl
    · rw [char_of_notMem ht]
      exact hS' _ _
  have h3 : IsClopen U := by
    refine ⟨⟨isOpen_iff.2 fun e => ?_⟩, isOpen_iff.2 fun e => ?_⟩
    · rw [show Γ.char e ⁻¹' Uᶜ = {_t | ¬Γ.ends e false ∈ S} from
        Set.ext fun t => not_congr (h2 e t)]
      exact isOpen_const
    · rw [show Γ.char e ⁻¹' U = {_t | Γ.ends e false ∈ S} from Set.ext (h2 e)]
      exact isOpen_const
  obtain ⟨v, hv⟩ := h
  have h4 : U = univ := h3.eq_univ ⟨.vertex v, hv⟩
  exact h' (eq_univ_of_forall fun w => (h4 ▸ mem_univ _ : (.vertex w : Γ.Realization) ∈ U))

variable [Fintype V] [Fintype E]

variable (Γ) in
/-- The edges with both ends in a set of vertices. -/
def innerEdges (S : Finset V) : Finset E := Finset.univ.filter fun e => ∀ c, Γ.ends e c ∈ S

omit [Fintype V] in
theorem mem_innerEdges {S : Finset V} {e : E} : e ∈ Γ.innerEdges S ↔ ∀ c, Γ.ends e c ∈ S := by
  simp [innerEdges]

omit [Fintype V] in
theorem innerEdges_mono {S T : Finset V} (h : S ⊆ T) : Γ.innerEdges S ⊆ Γ.innerEdges T :=
  fun _ he => mem_innerEdges.2 fun c => h (mem_innerEdges.1 he c)

variable [ConnectedSpace Γ.Realization]

theorem exists_card_innerEdges_lt {S : Finset V} (h : S.Nonempty) (h' : S ≠ Finset.univ) :
    ∃ v ∉ S, ∃ e c, Γ.ends e c = v ∧ Γ.ends e (!c) ∈ S ∧
      (Γ.innerEdges S).card < (Γ.innerEdges (insert v S)).card := by
  obtain ⟨e, c, h1, h2⟩ := Γ.exists_edge_of_connectedSpace (S := (S : Set V)) h
    fun h1 => h' (Finset.coe_eq_univ.1 h1)
  refine ⟨_, h2, e, !c, rfl, by rwa [Bool.not_not], Finset.card_lt_card
    ⟨innerEdges_mono (Finset.subset_insert _ _), fun h3 => h2 ?_⟩⟩
  refine mem_innerEdges.1 (h3 (mem_innerEdges.2 fun c' => ?_)) _
  by_cases hc : c' = c
  · exact Finset.mem_insert_of_mem (hc ▸ h1)
  · rw [Bool.eq_not.2 hc]
    exact Finset.mem_insert_self _ _

/-- In a tree, a set of vertices has more vertices than inner edges. -/
theorem card_innerEdges_lt (hT : Fintype.card V = Fintype.card E + 1) {S : Finset V}
    (h : S.Nonempty) : (Γ.innerEdges S).card < S.card := by
  induction hn : Sᶜ.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h' : S = Finset.univ
    · subst h'
      rw [Finset.card_univ, hT]
      exact Nat.lt_succ_of_le (Finset.card_le_univ _)
    · obtain ⟨v, hv, -, -, -, -, h1⟩ := Γ.exists_card_innerEdges_lt h h'
      have h2 := ih _ (by
        rw [← hn, Finset.compl_insert]
        exact Finset.card_erase_lt_of_mem (Finset.mem_compl.2 hv)) (Finset.insert_nonempty v S) rfl
      rw [Finset.card_insert_of_notMem hv] at h2
      omega

/-- **Induction over the vertices of a tree.** Every new vertex `v` has no loops, and at most one
end of an edge at `v` belongs to an edge with an end in the previous set. -/
theorem tree_induction (hT : Fintype.card V = Fintype.card E + 1) [Nonempty E]
    {motive : Finset V → Prop} (empty : motive ∅)
    (insert : ∀ S v (h₀ : Γ.HalfEdge v), v ∉ S →
      (∀ h h' : Γ.HalfEdge v, h.1.1 = h'.1.1 → h = h') →
      (∀ h : Γ.HalfEdge v, h ≠ h₀ → Γ.IsUntouched S h.1.1) → motive S → motive (insert v S)) :
    motive Finset.univ := by
  -- Two edges at `v` with ends in `S ∪ {v}` are equal if the numbers fit.
  have key : ∀ S v, v ∉ S → (Γ.innerEdges (Insert.insert v S)).card ≤ (Γ.innerEdges S).card + 1 →
      ∀ h h' : Γ.HalfEdge v, h.1.1 ∈ Γ.innerEdges (Insert.insert v S) →
        h'.1.1 ∈ Γ.innerEdges (Insert.insert v S) → h.1.1 = h'.1.1 := fun S v hv hc h h' h1 h2 => by
    by_contra hne
    have h3 : ∀ h : Γ.HalfEdge v, h.1.1 ∉ Γ.innerEdges S := fun h h3 =>
      hv (h.2 ▸ mem_innerEdges.1 h3 h.1.2)
    have h4 : Insert.insert h.1.1 (Insert.insert h'.1.1 (Γ.innerEdges S)) ⊆
        Γ.innerEdges (Insert.insert v S) :=
      Finset.insert_subset h1 (Finset.insert_subset h2 (innerEdges_mono (Finset.subset_insert _ _)))
    have h5 := Finset.card_le_card h4
    rw [Finset.card_insert_of_notMem (by simp [hne, h3 h]), Finset.card_insert_of_notMem (h3 h')]
      at h5
    omega
  -- An edge with two ends at `v` is a loop.
  have loop : ∀ v, (∀ h : Γ.HalfEdge v, ¬∀ c, Γ.ends h.1.1 c = v) →
      ∀ h h' : Γ.HalfEdge v, h.1.1 = h'.1.1 → h = h' := by
    rintro v hl ⟨⟨e, c⟩, h⟩ ⟨⟨e', c'⟩, h'⟩ (rfl : e = e')
    by_cases hc : c = c'
    · subst hc
      rfl
    · refine (hl ⟨⟨e, c⟩, h⟩ fun d => ?_).elim
      by_cases hd : d = c
      · exact hd ▸ h
      · rwa [Bool.eq_not.2 hd, ← Bool.eq_not.2 (Ne.symm hc)]
  have main : ∀ S : Finset V, S.Nonempty → (Γ.innerEdges S).card + 1 = S.card → motive S →
      motive Finset.univ := by
    intro S
    induction hn : Sᶜ.card using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      intro h hS hm
      by_cases h' : S = Finset.univ
      · exact h' ▸ hm
      obtain ⟨v, hv, e, c, h1, h2, h3⟩ := Γ.exists_card_innerEdges_lt h h'
      have h4 := Γ.card_innerEdges_lt hT (Finset.insert_nonempty v S)
      rw [Finset.card_insert_of_notMem hv] at h4
      have h5 := key S v hv (by omega)
      have h6 : e ∈ Γ.innerEdges (Insert.insert v S) := mem_innerEdges.2 fun c' => by
        by_cases hc : c' = c
        · rw [hc, h1]
          exact Finset.mem_insert_self _ _
        · rw [Bool.eq_not.2 hc]
          exact Finset.mem_insert_of_mem h2
      refine ih _ (by
        rw [← hn, Finset.compl_insert]
        exact Finset.card_erase_lt_of_mem (Finset.mem_compl.2 hv)) _ rfl
          (Finset.insert_nonempty v S) (by rw [Finset.card_insert_of_notMem hv]; omega)
          (insert S v ⟨(e, c), h1⟩ hv (loop v fun k hk => ?_) (fun k hk c' hc' => ?_) hm)
      · have h7 : k.1.1 = e := h5 k ⟨(e, c), h1⟩ (mem_innerEdges.2 fun c' => by
          rw [hk]
          exact Finset.mem_insert_self _ _) h6
        exact hv (hk (!c) ▸ h7.symm ▸ h2)
      · have h7 : k.1.1 = e := h5 k ⟨(e, c), h1⟩ (mem_innerEdges.2 fun d => by
          by_cases hd : d = k.1.2
          · rw [hd, k.2]
            exact Finset.mem_insert_self _ _
          · have : c' ≠ k.1.2 := fun h8 => hv (by rwa [← k.2, ← h8])
            rw [Bool.eq_not.2 hd, ← Bool.eq_not.2 this]
            exact Finset.mem_insert_of_mem hc') h6
        obtain ⟨⟨e', d⟩, hk'⟩ := k
        obtain rfl : e' = e := h7
        by_cases hd : d = c
        · subst hd
          exact hk rfl
        · have h8 : Γ.ends e' d = v := hk'
          rw [Bool.eq_not.2 hd] at h8
          exact hv (h8 ▸ h2)
  obtain ⟨e⟩ := ‹Nonempty E›
  have h1 := Γ.card_innerEdges_lt hT (Finset.singleton_nonempty (Γ.ends e false))
  rw [Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at h1
  refine main {Γ.ends e false} (Finset.singleton_nonempty _) (by simp [h1]) ?_
  refine insert ∅ _ ⟨(e, false), rfl⟩ (Finset.notMem_empty _) (loop _ fun h hc => ?_)
    (fun _ _ _ => Finset.notMem_empty _) empty
  exact Finset.notMem_empty h.1.1 (h1 ▸ mem_innerEdges.2 fun c => Finset.mem_singleton.2 (hc c))

end Tree

/-! ### The power series -/

section Series

variable [Fintype V] [Fintype E] {S : Finset V} {J : Finset E}

section Definition

variable (R : Type u) [CommRing R]

variable (Γ S J) in
/-- The power series of the ranks of the homology of the parts of the poset of the occupation
numbers, for a fixed degree. -/
def occupancySeries (i : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (finrank R (orderHomology R i (Γ.occupancyPart S J n)) : ℤ)

variable (Γ S) in
/-- The homology of the occupation numbers with states at `S` is free and finitely generated. -/
def IsFreePart : Prop := ∀ n i, Module.Free R (orderHomology R i (Γ.occupancyPart S ∅ n)) ∧
  Module.Finite R (orderHomology R i (Γ.occupancyPart S ∅ n))

end Definition

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
theorem coeff_zero_occupancySeries (i : ℕ) :
    coeff 0 (Γ.occupancySeries S J R i) = if i = 0 then 1 else 0 := by
  have := (nonempty_unique_occupancyPart_zero (Γ := Γ) (S := S) (J := J)).some
  rw [occupancySeries, coeff_mk,
    (free_and_finrank_orderHomology_of_unique R i (Γ.occupancyPart S J 0)).2.2 inferInstance]
  split_ifs <;> rfl

/-- The ranks for occupation numbers without points on edges that have no end in `S`. -/
theorem IsFreePart.occupancySeries_eq (h : Γ.IsFreePart S R) (hJ : ∀ e ∈ J, Γ.IsUntouched S e) :
    (∀ n i, Module.Free R (orderHomology R i (Γ.occupancyPart S J n)) ∧
      Module.Finite R (orderHomology R i (Γ.occupancyPart S J n))) ∧
    ∀ i, Γ.occupancySeries S J R i = (1 - X) ^ J.card * Γ.occupancySeries S ∅ R i := by
  induction J using Finset.induction_on with
  | empty => exact ⟨h, fun i => by simp⟩
  | insert e J he ih =>
    obtain ⟨h1, h2⟩ := ih fun e' he' => hJ e' (Finset.mem_insert_of_mem he')
    have h3 := hJ e (Finset.mem_insert_self _ _)
    refine ⟨fun n i => ?_, fun i => ?_⟩
    · have := (h1 n i).1
      have := (h1 n i).2
      exact free_occupancyPart_insert_edge h3
    · rw [Finset.card_insert_of_notMem he, pow_succ', mul_assoc, ← h2, sub_mul, one_mul]
      ext n
      cases n with
      | zero => rw [map_sub, coeff_zero_occupancySeries, coeff_zero_X_mul,
          coeff_zero_occupancySeries, sub_zero]
      | succ n =>
        have := (h1 (n + 1) i).1
        have := (h1 (n + 1) i).2
        rw [map_sub, coeff_succ_X_mul, occupancySeries, occupancySeries, coeff_mk, coeff_mk,
          coeff_mk, finrank_occupancyPart_insert_edge h3 he]
        push_cast
        ring

/-- **The step of the induction** for the ranks. -/
theorem IsFreePart.insert (h : Γ.IsFreePart S R) {v : V} (h₀ : Γ.HalfEdge v) (hv : v ∉ S)
    (hl : ∀ h h' : Γ.HalfEdge v, h.1.1 = h'.1.1 → h = h')
    (hS : ∀ h : Γ.HalfEdge v, h ≠ h₀ → Γ.IsUntouched S h.1.1) :
    Γ.IsFreePart (insert v S) R ∧
      Γ.occupancySeries (insert v S) ∅ R 0 =
        (1 - X) ^ (Γ.degree v - 1) * Γ.occupancySeries S ∅ R 0 ∧
      ∀ i, Γ.occupancySeries (insert v S) ∅ R (i + 1) =
        (1 - X) ^ (Γ.degree v - 1) * Γ.occupancySeries S ∅ R (i + 1) +
          ((1 - X) ^ (Γ.degree v - 1) - (1 - ((Γ.degree v : ℤ⟦X⟧) - 1) * X)) *
            Γ.occupancySeries S ∅ R i := by
  have h1 : (otherEdges h₀).card = Γ.degree v - 1 := by
    have := card_otherEdges h₀ hl
    omega
  have h2 : ∀ e ∈ otherEdges h₀, Γ.IsUntouched S e := fun e he => by
    obtain ⟨h, h3, rfl⟩ := Finset.mem_image.1 he
    exact hS h (Finset.ne_of_mem_erase h3)
  have h3 := (h.occupancySeries_eq h2).2
  rw [h1] at h3
  have h4 := fun n => finrank_occupancyPart_insert_vertex (n := n) h₀ hv hl hS h
  refine ⟨fun n i => ?_, ?_, fun i => ?_⟩
  · cases n with
    | zero =>
      have := (nonempty_unique_occupancyPart_zero (Γ := Γ) (S := Insert.insert v S) (J := ∅)).some
      have h5 := free_and_finrank_orderHomology_of_unique R i
        (Γ.occupancyPart (Insert.insert v S) ∅ 0)
      exact ⟨h5.1, h5.2.1⟩
    | succ n => exact (h4 n).1 i
  · rw [← h3]
    ext n
    cases n with
    | zero => rw [coeff_zero_occupancySeries, coeff_zero_occupancySeries]
    | succ n => rw [occupancySeries, occupancySeries, coeff_mk, coeff_mk, (h4 n).2.1]
  · have key : Γ.occupancySeries (Insert.insert v S) ∅ R (i + 1) + Γ.occupancySeries S ∅ R i +
        X * Γ.occupancySeries S ∅ R i = Γ.occupancySeries S (otherEdges h₀) R (i + 1) +
          Γ.occupancySeries S (otherEdges h₀) R i +
            X * ((Γ.degree v : ℤ⟦X⟧) * Γ.occupancySeries S ∅ R i) := by
      ext n
      cases n with
      | zero =>
        simp only [map_add, coeff_zero_X_mul, coeff_zero_occupancySeries]
      | succ n =>
        have h5 := (h4 n).2.2 i
        simp only [map_add, coeff_succ_X_mul, ← nsmul_eq_mul, map_nsmul]
        simp only [occupancySeries, coeff_mk, nsmul_eq_mul]
        exact_mod_cast h5
    rw [h3, h3] at key
    linear_combination key

variable (Γ R) in
/-- The ranks if there are no states. -/
theorem isFreePart_empty : Γ.IsFreePart ∅ R ∧
    ∀ i, (1 - X) ^ Fintype.card E * Γ.occupancySeries ∅ ∅ R i = if i = 0 then 1 else 0 := by
  have h1 : Γ.IsFreePart ∅ R := fun n i => by
    have hf : ∀ p q : Γ.occupancyPart ∅ ∅ n, p ≤ q → id p = id q := fun p q h =>
      Subtype.ext (Occupancy.ext (funext fun v => by
        rw [id, id, p.2.2.1 v (Finset.notMem_empty v), q.2.2.1 v (Finset.notMem_empty v)])
          (funext fun e => count_eq_of_isUntouched q.2 h fun _ => Finset.notMem_empty _))
    have : Fintype (Γ.occupancyPart ∅ ∅ n) := Fintype.ofFinite _
    let e := orderHomologyPiEquiv (R := R) (i := i) hf
    have h2 := fun d : Γ.occupancyPart ∅ ∅ n => by
      let : Unique {p : Γ.occupancyPart ∅ ∅ n | id p = d} := inferInstanceAs (Unique {p // p = d})
      exact free_and_finrank_orderHomology_of_unique R i {p : Γ.occupancyPart ∅ ∅ n | id p = d}
    have := fun d => (h2 d).1
    have := fun d => (h2 d).2.1
    exact ⟨.of_equiv e, .equiv e⟩
  refine ⟨h1, fun i => ?_⟩
  rw [← Finset.card_univ, ← (h1.occupancySeries_eq fun _ _ _ => Finset.notMem_empty _).2]
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_occupancySeries]
    split_ifs <;> simp
  | succ n =>
    have : IsEmpty (Γ.occupancyPart ∅ Finset.univ (n + 1)) := ⟨fun ⟨s, h2, h3, h4⟩ => by
      rw [Occupancy.total, Finset.sum_eq_zero fun v _ => ite_eq_left (h3 v (Finset.notMem_empty v)),
        Finset.sum_eq_zero h4] at h2
      cases h2⟩
    have := subsingleton_orderHomology_of_isEmpty R i (Γ.occupancyPart ∅ Finset.univ (n + 1))
    rw [occupancySeries, coeff_mk, finrank_zero_of_subsingleton]
    split_ifs <;> simp [coeff_one]

/-- The power series `1 - (1 - (d - 1) X) / (1 - X) ^ (d - 1)` of a vertex of degree `d`. -/
def starSeries (d : ℕ) : ℤ⟦X⟧ :=
  1 - (1 - ((d : ℤ⟦X⟧) - 1) * X) * (invOneSubPow ℤ (d - 1)).val

theorem pow_mul_starSeries (d : ℕ) :
    (1 - X) ^ (d - 1) * starSeries d = (1 - X) ^ (d - 1) - (1 - ((d : ℤ⟦X⟧) - 1) * X) := by
  have h : (1 - X) ^ (d - 1) * (invOneSubPow ℤ (d - 1)).val = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℤ (d - 1)).inv_mul
  rw [starSeries]
  linear_combination -(1 - ((d : ℤ⟦X⟧) - 1) * X) * h

/-- The power series of the ranks for a tree, before the powers of `1 - X` are cancelled. -/
theorem isFreePart_univ (hT : Fintype.card V = Fintype.card E + 1) [Nonempty E]
    [ConnectedSpace Γ.Realization] : Γ.IsFreePart Finset.univ R ∧
      C ((1 - X) ^ Fintype.card E) * PowerSeries.mk (Γ.occupancySeries Finset.univ ∅ R) =
        ∏ v, C ((1 - X) ^ (Γ.degree v - 1)) * (1 + X * C (starSeries (Γ.degree v))) := by
  refine Γ.tree_induction hT (motive := fun S => Γ.IsFreePart S R ∧
    C ((1 - X) ^ Fintype.card E) * PowerSeries.mk (Γ.occupancySeries S ∅ R) =
      ∏ v ∈ S, C ((1 - X) ^ (Γ.degree v - 1)) * (1 + X * C (starSeries (Γ.degree v)))) ?_ ?_
  · refine ⟨(Γ.isFreePart_empty R).1, ?_⟩
    rw [Finset.prod_empty]
    ext1 i
    rw [coeff_C_mul, coeff_mk, (Γ.isFreePart_empty R).2, coeff_one]
  · rintro S v h₀ hv hl hS ⟨h1, h2⟩
    obtain ⟨h3, h4, h5⟩ := h1.insert h₀ hv hl hS
    refine ⟨h3, ?_⟩
    rw [Finset.prod_insert hv, ← h2]
    have key : PowerSeries.mk (Γ.occupancySeries (insert v S) ∅ R) =
        C ((1 - X) ^ (Γ.degree v - 1)) * (1 + X * C (starSeries (Γ.degree v))) *
          PowerSeries.mk (Γ.occupancySeries S ∅ R) := by
      rw [mul_assoc, add_mul, one_mul, mul_assoc]
      ext1 i
      cases i with
      | zero => rw [coeff_mk, h4, coeff_C_mul, map_add, coeff_zero_X_mul, add_zero, coeff_mk]
      | succ i =>
        rw [coeff_mk, h5, coeff_C_mul, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_mk,
          ← pow_mul_starSeries]
        ring
    rw [key]
    ring

/-- The number of the edges in terms of the degrees, for a tree. -/
theorem sum_degree_sub_one (hT : Fintype.card V = Fintype.card E + 1) [Nonempty E]
    [ConnectedSpace Γ.Realization] : ∑ v, (Γ.degree v - 1) + 1 = Fintype.card E := by
  have h1 : ∀ v, Γ.degree v - 1 + 1 = Γ.degree v := fun v => by
    obtain ⟨e, b, h⟩ := (Γ.exists_reachable_edgeGraph (Classical.arbitrary E)).1 v
    have : Nonempty (Γ.HalfEdge v) := ⟨⟨(e, b), h⟩⟩
    exact Nat.sub_add_cancel (Nat.card_pos (α := Γ.HalfEdge v))
  have h2 := sum_degree Γ
  rw [← Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at h2
  omega

end Series

/-! ### The spaces of unordered points -/

section Unordered

variable [Fintype V] [Fintype E] (R : Type u) [CommRing R]

variable (Γ) in
/-- The homology of the space of `n` unordered points on a graph, as homology of the poset of the
occupation numbers. -/
def unorderedHomologyEquiv (n i : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints n)) ≃ₗ[R]
        orderHomology R i (Γ.occupancyPart Finset.univ ∅ n) :=
  ((nonempty_homotopyEquiv_unordered_occupancy Γ n).some.singularHomologyIso
    (ModuleCat.of R R) i).toLinearEquiv.trans (orderHomologyCongr (Set.orderIsoOfEq _ _ (by
      ext s
      simp [occupancyPart])))

variable (Γ) in
/-- **The power series of the ranks of the homology of the spaces of unordered points** on a graph.
The exponent of the outer variable is the degree of the homology, and the exponent of the inner
variable is the number of the points. -/
def braidPoincareSeries : ℤ⟦X⟧⟦X⟧ :=
  PowerSeries.mk fun i => PowerSeries.mk fun n =>
    (finrank R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints n))) : ℤ)

theorem braidPoincareSeries_eq :
    Γ.braidPoincareSeries R = PowerSeries.mk (Γ.occupancySeries Finset.univ ∅ R) := by
  ext i n
  rw [braidPoincareSeries, coeff_mk, coeff_mk, coeff_mk, occupancySeries, coeff_mk,
    (Γ.unorderedHomologyEquiv R n i).finrank_eq]

variable [IsDomain R] [IsPrincipalIdealRing R] [ConnectedSpace Γ.Realization] [Nonempty E]
  (hT : Fintype.card V = Fintype.card E + 1)

include hT

/-- **The homology of tree braid groups is free** (D. Farley, *Homology of tree braid groups*,
2006): for a tree, the homology of the space of `n` unordered points with coefficients
in a principal ideal domain is free and finitely generated in every degree. -/
theorem free_homology_unordered_of_tree (n i : ℕ) :
    Module.Free R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints n))) ∧
    Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints n))) := by
  obtain ⟨h1, h2⟩ := (Γ.isFreePart_univ (R := R) hT).1 n i
  exact ⟨.of_equiv (Γ.unorderedHomologyEquiv R n i).symm,
    .equiv (Γ.unorderedHomologyEquiv R n i).symm⟩

/-- **The ranks of the homology of tree braid groups** (D. Farley, *Homology of tree braid groups*,
2006), as identity of power series in the degree `U` and the number `X` of points: the
series of the ranks is `(1 - X)⁻¹ ∏ (1 + U g(v))`, where the product is over the vertices `v` and
`g(v) = 1 - (1 - (d - 1) X) / (1 - X) ^ (d - 1)` for a vertex `v` of degree `d`. -/
theorem braidPoincareSeries_of_tree :
    C (1 - X) * Γ.braidPoincareSeries R = ∏ v, (1 + X * C (starSeries (Γ.degree v))) := by
  have h1 := (Γ.isFreePart_univ (R := R) hT).2
  rw [← braidPoincareSeries_eq, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    ← Γ.sum_degree_sub_one hT, pow_succ, map_mul, mul_assoc] at h1
  refine mul_left_cancel₀ ?_ h1
  rw [map_ne_zero_iff _ PowerSeries.C_injective]
  refine pow_ne_zero _ fun h => ?_
  simpa using congrArg (coeff 0) h

/-- **The ranks of the homology of tree braid groups in a fixed degree** `i`: their power series is
the sum of the products `∏ g(v)` over the sets of `i` vertices, divided by `1 - X`. -/
theorem mk_finrank_homology_unordered_of_tree (i : ℕ) :
    (PowerSeries.mk fun n => (finrank R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj
      (ModuleCat.of R R)).obj (TopCat.of (Γ.UnorderedPoints n))) : ℤ)) =
    (invOneSubPow ℤ 1).val *
      ∑ A ∈ Finset.powersetCard i Finset.univ, ∏ v ∈ A, starSeries (Γ.degree v) := by
  have h1 := congrArg (coeff i) (Γ.braidPoincareSeries_of_tree R hT)
  rw [coeff_C_mul, braidPoincareSeries, coeff_mk, Finset.prod_one_add, map_sum] at h1
  have h2 : ∀ A : Finset V, coeff i (∏ v ∈ A, X * C (starSeries (Γ.degree v))) =
      if A.card = i then ∏ v ∈ A, starSeries (Γ.degree v) else 0 := fun A => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, mul_comm, coeff_C_mul, coeff_X_pow]
    simp [eq_comm]
  rw [Finset.sum_congr rfl fun A _ => h2 A, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    at h1
  have h3 : (invOneSubPow ℤ 1).val * (1 - X) = 1 := by
    rw [← pow_one (1 - X : ℤ⟦X⟧), ← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℤ 1).mul_inv
  rw [← h1, ← mul_assoc, h3, one_mul]

/-- **The ranks depend only on the degrees of the vertices.** -/
theorem finrank_homology_unordered_eq_of_degree {V' E' : Type u} [Fintype V'] [Fintype E']
    [Nonempty E'] {Γ' : Multigraph V' E'} [ConnectedSpace Γ'.Realization]
    (hT' : Fintype.card V' = Fintype.card E' + 1)
    (h : Finset.univ.val.map Γ.degree = Finset.univ.val.map Γ'.degree) (n i : ℕ) :
    finrank R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints n))) =
    finrank R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ'.UnorderedPoints n))) := by
  have h1 := Γ.braidPoincareSeries_of_tree R hT
  have h2 := Γ'.braidPoincareSeries_of_tree R hT'
  have h3 : ∏ v, (1 + X * C (starSeries (Γ.degree v))) =
      ∏ v, (1 + X * C (starSeries (Γ'.degree v))) := by
    have h4 := congrArg (fun m => (m.map fun d => 1 + X * C (starSeries d)).prod) h
    rw [Multiset.map_map, Multiset.map_map] at h4
    exact h4
  rw [← h1, ← h2] at h3
  have h4 := mul_left_cancel₀ (by
    rw [map_ne_zero_iff _ PowerSeries.C_injective]
    exact fun h => by simpa using congrArg (coeff 0) h) h3
  have h5 := congrArg (fun f => coeff n (coeff i f)) h4
  simp only [braidPoincareSeries, coeff_mk] at h5
  exact_mod_cast h5

/-- **The homology of the braid groups of a tree is free**, and it is isomorphic to the homology of
the space of unordered points, whose ranks are given in `mk_finrank_homology_unordered_of_tree`. -/
theorem free_groupHomology_braidGroup_of_tree (n i : ℕ)
    (x : OrderedConfiguration Γ.Realization n) :
    Module.Free R (groupHomology (Rep.trivial R (Γ.BraidGroup n x) R) i) ∧
      Module.Finite R (groupHomology (Rep.trivial R (Γ.BraidGroup n x) R) i) ∧
      finrank R (groupHomology (Rep.trivial R (Γ.BraidGroup n x) R) i) =
        finrank R (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
          (TopCat.of (Γ.UnorderedPoints n))) := by
  have := pathConnectedSpace_unorderedPoints (Γ := Γ) n
  let e : ((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints n)) ≃ₗ[R]
        groupHomology (Rep.trivial R (Γ.BraidGroup n x) R) i :=
    (nonempty_homology_iso_braidGroup Γ n x R i).some.toLinearEquiv
  obtain ⟨h1, h2⟩ := Γ.free_homology_unordered_of_tree R hT n i
  exact ⟨.of_equiv e, .equiv e, e.finrank_eq.symm⟩

end Unordered

/-! ### The coefficients -/

/-- The coefficients of the power series of a vertex. For a star with `d + 2` legs, the coefficient
of `X ^ (n + 1)` is the number `(d + 1) * (d + n).choose d - (d + n + 1).choose d`. -/
theorem coeff_starSeries (d n : ℕ) : coeff (n + 1) (starSeries (d + 2)) =
    (d + 1) * ((d + n).choose d : ℤ) - ((d + n + 1).choose d : ℤ) := by
  have h : ((d + 2 : ℕ) : ℤ⟦X⟧) - 1 = C (d + 1 : ℤ) := by
    simp
    ring
  rw [starSeries, h, show d + 2 - 1 = d + 1 from rfl, invOneSubPow_val_succ_eq_mk_add_choose,
    sub_mul, one_mul, mul_assoc, map_sub, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk,
    coeff_mk, coeff_one, ite_eq_right n.succ_ne_zero, ← add_assoc]
  ring

theorem coeff_zero_starSeries (d : ℕ) : coeff 0 (starSeries d) = 0 := by
  rcases d with _ | _ | d
  · simp [starSeries, invOneSubPow_zero]
  · simp [starSeries, invOneSubPow_zero]
  · rw [starSeries, show d + 2 - 1 = d + 1 from rfl, invOneSubPow_val_succ_eq_mk_add_choose,
      sub_mul, one_mul, mul_assoc, map_sub, map_sub, coeff_mk]
    simp

/-- Leaves do not contribute. -/
@[simp]
theorem starSeries_one : starSeries 1 = 0 := by
  simp [starSeries, invOneSubPow_zero]

/-- Vertices of degree two do not contribute. -/
@[simp]
theorem starSeries_two : starSeries 2 = 0 := by
  ext n
  cases n with
  | zero => rw [coeff_zero_starSeries, map_zero]
  | succ n => rw [coeff_starSeries 0 n]; simp

end Multigraph

end TopComb
