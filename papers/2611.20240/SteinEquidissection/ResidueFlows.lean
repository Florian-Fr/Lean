module

public import SteinEquidissection.Flows

/-!
# Lifting residue flows

This file contains Proposition 8 of arXiv:2611.20240. Let `A'` be a subgroup of an abelian group
`A`, and let `g` be an antisymmetric function on the oriented edges of a graph with values in `A`
whose sum at every vertex is in `A'`. Then `g` is congruent to a flow modulo `A'`.

The difference of `g` and the flow is a function with values in `A'` and with the same vertex sums
as `g`. The functions on the vertices that are vertex sums of antisymmetric functions with values in
`A'` form a group. It contains the functions that are `a` at a vertex, `-a` at another vertex of the
same component, and zero at the other vertices, for `a ∈ A'`. Since the sum of the vertex sums of
`g` over each component is zero, they are a sum of such functions.

## Main results

* `SteinEquidissection.exists_antisymmetric_sum_eq`: functions on the vertices with the sum zero
  over each component are vertex sums.
* `SteinEquidissection.proposition_8`: Proposition 8.

## References

* D. Krachun, *A proof of Stein's equidissection conjecture*, arXiv:2611.20240.
-/

@[expose] public section

open TopComb Finset

namespace SteinEquidissection

variable {V E A : Type*} [Fintype V] [Fintype E] [AddCommGroup A]

/-- Two vertices are in the same component if they are connected by a sequence of edges. -/
def component (Γ : Multigraph V E) : Setoid V :=
  Relation.EqvGen.setoid fun u v => ∃ e, Γ.ends e true = u ∧ Γ.ends e false = v

open scoped Classical in
/-- A function on the vertices whose sum over each component is zero is the function of the vertex
sums of an antisymmetric function on the oriented edges. -/
theorem exists_antisymmetric_sum_eq (Γ : Multigraph V E) {d : V → A}
    (hd : ∀ u, ∑ v with component Γ v u, d v = 0) :
    ∃ h : E × Bool → A, (∀ e b, h (e, b) + h (e, !b) = 0) ∧
      ∀ v, ∑ x with Γ.ends x.1 x.2 = v, h x = d v := by
  let B : AddSubgroup (V → A) :=
    { carrier := {d | ∃ h : E × Bool → A, (∀ e b, h (e, b) + h (e, !b) = 0) ∧
        ∀ v, ∑ x with Γ.ends x.1 x.2 = v, h x = d v}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro d d' ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
        refine ⟨h + h', fun e b => ?_, fun v => ?_⟩
        · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, h1, h1', add_zero]
        · simp only [Pi.add_apply, sum_add_distrib, h2, h2']
      neg_mem' := by
        rintro d ⟨h, h1, h2⟩
        refine ⟨-h, fun e b => ?_, fun v => ?_⟩
        · rw [Pi.neg_apply, Pi.neg_apply, ← neg_add, h1, neg_zero]
        · simp only [Pi.neg_apply, sum_neg_distrib, h2] }
  -- the two ends of an edge
  have hedge (e : E) (a : A) :
      Pi.single (Γ.ends e true) a - Pi.single (Γ.ends e false) a ∈ B := by
    refine ⟨Pi.single (e, true) a - Pi.single (e, false) a, fun e' b => ?_, fun v => ?_⟩
    · by_cases he : e' = e
      · subst he
        cases b <;> simp
      · simp [he]
    · simp only [Pi.sub_apply, sum_sub_distrib, sum_filter]
      simp only [Pi.single_apply, ← ite_and, and_comm (b := (_ : E × Bool) = _)]
      simp only [ite_and, sum_ite_eq', mem_univ, ite_true, eq_comm]
  have hpath {u v : V} (huv : component Γ u v) (a : A) :
      (Pi.single u a - Pi.single v a : V → A) ∈ B := by
    induction huv with
    | rel u v h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact hedge e a
    | refl u => rw [sub_self]; exact B.zero_mem
    | symm u v _ ih => rw [← neg_sub]; exact B.neg_mem ih
    | trans u v w _ _ ih1 ih2 => rw [← sub_add_sub_cancel]; exact B.add_mem ih1 ih2
  -- collect the values of a component at one of its vertices
  let r (v : V) : V := (Quotient.mk (component Γ) v).out
  have hr (v : V) : component Γ v (r v) := (component Γ).symm (Quotient.mk_out v)
  have hsum : d = ∑ v, (Pi.single v (d v) - Pi.single (r v) (d v)) := by
    rw [sum_sub_distrib, univ_sum_single, eq_comm, sub_eq_self]
    funext u
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.single_apply, ← sum_filter]
    by_cases hu : r u = u
    · rw [← hd u]
      refine sum_congr (filter_congr fun v _ => ⟨fun h => ?_, fun h => ?_⟩) fun _ _ => rfl
      · rw [h]
        exact hr v
      · rw [← hu]
        exact congrArg Quotient.out (Quotient.sound h).symm
    · refine sum_eq_zero fun v hv => absurd ?_ hu
      have h1 : u = r v := (mem_filter.1 hv).2
      have h2 : Quotient.mk (component Γ) u = Quotient.mk (component Γ) v := by
        rw [h1]
        exact Quotient.out_eq _
      change (Quotient.mk (component Γ) u).out = u
      rw [h2]
      exact h1.symm
  change d ∈ B
  rw [hsum]
  exact B.sum_mem fun v _ => hpath (hr v) _

open scoped Classical in
/-- **Proposition 8 of arXiv:2611.20240 (lifting a residue flow).** Let `A'` be a subgroup of the
abelian group `A`, and let `g` be an antisymmetric function on the oriented edges of a finite graph
with values in `A`, such that for every vertex the sum of the values at the oriented edges with this
source is in `A'`. Then there is a flow `z` with values in `A` with `z x ≡ g x` modulo `A'` for
every oriented edge `x`. -/
theorem proposition_8 (Γ : Multigraph V E) (A' : AddSubgroup A) {g : E × Bool → A}
    (hg : ∀ e b, g (e, b) + g (e, !b) = 0)
    (hg' : ∀ v, ∑ x with Γ.ends x.1 x.2 = v, g x ∈ A') :
    ∃ z : E × Bool → A, IsFlow Γ z ∧ ∀ x, z x - g x ∈ A' := by
  let d (v : V) : A' := ⟨_, hg' v⟩
  have hd (u : V) : ∑ v with component Γ v u, d v = 0 := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    simp only [d]
    -- the sum of the vertex sums over a component is the sum over the edges of the component
    rw [← sum_biUnion fun v _ w _ hvw => disjoint_left.2 fun x hx hx' =>
      hvw ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2)]
    have h1 : (univ.filter fun v => component Γ v u).biUnion
        (fun v => univ.filter fun x : E × Bool => Γ.ends x.1 x.2 = v) =
        univ.filter fun x : E × Bool => component Γ (Γ.ends x.1 x.2) u := by
      ext x
      simp
    rw [h1, sum_filter, Fintype.sum_prod_type]
    refine sum_eq_zero fun e _ => ?_
    have h2 : component Γ (Γ.ends e true) u ↔ component Γ (Γ.ends e false) u := by
      have h3 : component Γ (Γ.ends e true) (Γ.ends e false) := .rel _ _ ⟨e, rfl, rfl⟩
      exact ⟨fun h => (component Γ).trans ((component Γ).symm h3) h, (component Γ).trans h3⟩
    rw [Fintype.sum_bool]
    simp only [h2]
    split_ifs
    · exact hg e true
    · exact add_zero 0
  obtain ⟨h, h1, h2⟩ := exists_antisymmetric_sum_eq Γ hd
  refine ⟨fun x => g x - h x, ⟨fun e b => ?_, fun v => ?_⟩, fun x => ?_⟩
  · have h3 := congrArg (Subtype.val : A' → A) (h1 e b)
    rw [AddMemClass.coe_add, ZeroMemClass.coe_zero] at h3
    rw [sub_add_sub_comm, hg, h3, sub_zero]
  · have h3 := congrArg (Subtype.val : A' → A) (h2 v)
    rw [AddSubmonoidClass.coe_finsetSum] at h3
    rw [sum_sub_distrib, h3]
    exact sub_self _
  · rw [sub_sub_cancel_left]
    exact A'.neg_mem (h x).2

end SteinEquidissection
