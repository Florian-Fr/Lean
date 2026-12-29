module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Closure
public import Mathlib.Order.Iterate
public import Mathlib.Dynamics.FixedPoints.Basic

/-!
# The Möbius function and closure operators

Let `c` be a closure operator on a finite poset `P` with least element `0`, and let `Q` be a set of
elements that contains the closed ones. For a closed element `q` the sum of `μ(0, z)` over all `z`
with `c z = q` is `μ_C(0, q)`, where `C` is the poset of closed elements, if `0` is closed, and it
is `0` otherwise. This is Crapo's closure theorem. The set `Q` is closed under `c`, so the theorem
for `Q` compares the sums over `P` and over `Q`; if `q` is the only element of `Q` with closure `q`,
the sum over `P` is `μ_Q(0, q)`.

An order-preserving map `φ` with `x ≤ φ x` need not be a closure operator, but its iterate
`φ^[|P|]` is one, with the same fixed points. This gives the generalization of the closure theorem
of D. N. Kozlov, *Collapsing along monotone poset maps*, Corollary 3.4 (arXiv:math/0503416).

* `TopComb.sum_mu_closure_eq`, `TopComb.sum_mu_closure_eq_zero`: the closure theorem.
* `TopComb.sum_mu_closure_eq_sum_subtype`: the comparison with a set that contains the closed
  elements.
* `TopComb.iterateClosure`: the closure operator `φ^[|P|]`.
* `TopComb.sum_mu_iterate_eq_top`, `TopComb.sum_mu_iterate_eq_zero`: the two cases of Corollary 3.4
  of arXiv:math/0503416.
-/

@[expose] public section

open Finset IncidenceAlgebra Function

namespace TopComb

section Closure

variable {P : Type*} [PartialOrder P] [OrderBot P] [Fintype P] [DecidableEq P]
  [LocallyFiniteOrder P] (k : Type*) [Ring k]

/-- The sum of `μ(0, z)` over the elements `z ≤ x` is `1` for `x = 0`, and `0` otherwise. -/
theorem sum_mu_bot_le [DecidableLE P] (x : P) :
    ∑ z with z ≤ x, mu k (⊥ : P) z = if x = ⊥ then 1 else 0 := by
  rw [show ({z | z ≤ x} : Finset P) = Icc ⊥ x by ext; simp, sum_Icc_mu_right]
  exact if_congr eq_comm rfl rfl

variable (c : ClosureOperator P)

/-- For a closed element `q`, the sums over the fibres of the closed elements below `q` add up to
the sum over all elements below `q`. -/
private theorem sum_sum_closure [DecidableLE P] [DecidablePred c.IsClosed] {q : P}
    (hq : c.IsClosed q) :
    ∑ r with c.IsClosed r ∧ r ≤ q, ∑ z with c z = r, mu k (⊥ : P) z =
      if q = ⊥ then 1 else 0 := by
  have hmaps : ∀ z ∈ ({z | z ≤ q} : Finset P), c z ∈ ({r | c.IsClosed r ∧ r ≤ q} : Finset P) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨c.isClosed_closure z, hq.closure_le_iff.2 hz⟩
  rw [← sum_mu_bot_le k q, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact ⟨fun h => ⟨(c.le_closure z).trans (h.trans_le hr.2), h⟩, fun h => h.2⟩

/-- **Crapo's closure theorem, `0` not closed.** If the least element is not closed, the sum of
`μ(0, z)` over the elements `z` with closure `q` vanishes for every `q`. -/
theorem sum_mu_closure_eq_zero (h0 : ¬ c.IsClosed (⊥ : P)) (q : P) :
    ∑ z with c z = q, mu k (⊥ : P) z = 0 := by
  classical
  induction q using WellFoundedLT.induction with
  | _ q ih =>
    by_cases hq : c.IsClosed q
    · have h := sum_sum_closure k c hq
      have hne : q ≠ ⊥ := fun e => h0 (e ▸ hq)
      rwa [ite_eq_right hne, sum_eq_single_of_mem q (by simpa using hq)
        fun r hr hne => ih r (lt_of_le_of_ne (mem_filter.1 hr).2.2 hne)] at h
    · refine sum_eq_zero fun z hz => (hq ?_).elim
      exact (mem_filter.1 hz).2 ▸ c.isClosed_closure z

/-- The closure theorem for a poset `C` that is embedded in `P` with the closed elements as
image. -/
private theorem sum_mu_closure_eq_of_embedding {C : Type*} [PartialOrder C] [DecidableEq C]
    [LocallyFiniteOrder C] (i : C ↪o P) (hi : ∀ x, x ∈ Set.range i ↔ c.IsClosed x) {o : C}
    (h0 : i o = ⊥) (q : C) : ∑ z with c z = i q, mu k (⊥ : P) z = mu k o q := by
  classical
  have : Fintype C := Fintype.ofInjective i i.injective
  let _ : OrderBot C := { bot := o, bot_le := fun x => i.le_iff_le.1 (h0 ▸ bot_le) }
  change _ = mu k (⊥ : C) q
  induction q using WellFoundedLT.induction with
  | _ q ih =>
    have h₁ := sum_sum_closure k c ((hi (i q)).1 ⟨q, rfl⟩)
    have h₂ := sum_mu_bot_le k q
    have h₃ : ∑ r with c.IsClosed r ∧ r ≤ i q, ∑ z with c z = r, mu k (⊥ : P) z =
        ∑ r : C with r ≤ q, ∑ z with c z = i r, mu k (⊥ : P) z := by
      symm
      refine sum_nbij (fun r : C => i r) ?_ (fun _ _ _ _ h => i.injective h) ?_ fun _ _ => rfl
      · intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact ⟨(hi _).1 ⟨r, rfl⟩, i.le_iff_le.2 hr⟩
      · intro r hr
        rw [mem_coe, mem_filter] at hr
        obtain ⟨r, rfl⟩ := (hi r).2 hr.2.1
        exact ⟨r, mem_coe.2 (mem_filter.2 ⟨mem_univ _, i.le_iff_le.1 hr.2.2⟩), rfl⟩
    have h₄ : (if i q = ⊥ then (1 : k) else 0) = if q = ⊥ then 1 else 0 :=
      if_congr ⟨fun h => i.injective (h.trans h0.symm), fun h => h ▸ h0⟩ rfl rfl
    rw [h₃, h₄, ← h₂, ← add_sum_erase _ _ (a := q) (by simp),
      ← add_sum_erase _ (fun r => mu k (⊥ : C) r) (a := q) (by simp)] at h₁
    rw [sum_congr rfl fun r hr => ih r ?_] at h₁
    · exact add_right_cancel h₁
    · simp only [mem_erase, mem_filter, mem_univ, true_and] at hr
      exact lt_of_le_of_ne hr.2 hr.1

/-- **Crapo's closure theorem.** Let `C` be the poset of the closed elements of a closure operator
on a finite poset, and let the least element `0` be closed. Then for every closed element `q` the
sum of `μ(0, z)` over the elements `z` with closure `q` is `μ_C(0, q)`. -/
theorem sum_mu_closure_eq {C : Set P} [LocallyFiniteOrder C]
    (hC : ∀ x, x ∈ C ↔ c.IsClosed x) (h0 : (⊥ : P) ∈ C) (q : C) :
    ∑ z with c z = q, mu k (⊥ : P) z = mu k (⟨⊥, h0⟩ : C) q :=
  sum_mu_closure_eq_of_embedding k c (OrderEmbedding.subtype (· ∈ C))
    (fun x => by simpa using hC x) rfl q

/-- **The closure theorem for a set that contains the closed elements.** Let `Q` contain all closed
elements of the closure operator `c`, among them `0`. For every closed `q`, the sum of `μ_P(0, z)`
over all `z` in `P` with closure `q` is the sum of `μ_Q(0, z)` over all `z` in `Q` with closure
`q`. -/
theorem sum_mu_closure_eq_sum_subtype {Q : Set P} [Fintype Q] [LocallyFiniteOrder Q]
    (hQ : ∀ x, c.IsClosed x → x ∈ Q) (h0 : c.IsClosed (⊥ : P)) {q : P} (hq : c.IsClosed q) :
    ∑ z with c z = q, mu k (⊥ : P) z =
      ∑ z ∈ ({z | c (z : P) = q} : Finset Q), mu k (⟨⊥, hQ _ h0⟩ : Q) z := by
  classical
  let _ : OrderBot Q := { bot := ⟨⊥, hQ _ h0⟩, bot_le := fun x => (bot_le : (⊥ : P) ≤ x) }
  -- the restriction of `c` to `Q`
  let d : ClosureOperator Q := ClosureOperator.mk'
    (fun x => ⟨c x, hQ _ (c.isClosed_closure x)⟩) (fun x y h => c.monotone h)
    (fun x => c.le_closure x) fun x => (Subtype.ext (c.idempotent x)).le
  have hd : ∀ x : Q, d.IsClosed x ↔ c.IsClosed (x : P) := fun x =>
    d.isClosed_iff.trans (Subtype.ext_iff.trans c.isClosed_iff.symm)
  let C : Set P := {x | c.IsClosed x}
  let _ : LocallyFiniteOrder C := Fintype.toLocallyFiniteOrder
  have h := sum_mu_closure_eq_of_embedding k d (C := C)
    (OrderEmbedding.ofMapLEIff (fun x => ⟨x.1, hQ _ x.2⟩) fun _ _ => Iff.rfl)
    (fun x => ⟨fun ⟨y, hy⟩ => (hd x).2 (hy ▸ y.2), fun hx => ⟨⟨x, (hd x).1 hx⟩, rfl⟩⟩)
    (o := ⟨⊥, h0⟩) rfl ⟨q, hq⟩
  rw [sum_mu_closure_eq k c (C := C) (fun _ => Iff.rfl) h0 ⟨q, hq⟩, ← h]
  exact sum_congr (filter_congr fun z _ => Subtype.ext_iff) fun _ _ => rfl

end Closure

/-! ### Iterates of increasing maps -/

section Iterate

variable {P : Type*} [PartialOrder P] [Fintype P] (φ : P →o P)

/-- If `x ≤ φ x` for all `x`, the iterate `φ^[|P|]` maps every element to a fixed point of `φ`. -/
theorem isFixedPt_iterate_card (hφ : ∀ x, x ≤ φ x) (x : P) :
    IsFixedPt φ (φ^[Fintype.card P] x) := by
  by_contra h
  have hlt : ∀ n ≤ Fintype.card P, φ^[n] x < φ^[n + 1] x := fun n hn => by
    rw [iterate_succ_apply']
    refine lt_of_le_of_ne (hφ _) fun e => h ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    have he : φ^[Fintype.card P] x = φ^[n] x := by
      rw [hm, iterate_add_apply]
      exact iterate_fixed e.symm m
    rw [he]
    exact e.symm
  have hinj : Injective fun n : Fin (Fintype.card P + 1) => φ^[(n : ℕ)] x := by
    refine StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun n => ?_)
    exact hlt n n.2.le
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at this
  exact Nat.not_succ_le_self _ this

/-- **The stabilization of an increasing map.** If `x ≤ φ x` for all `x`, the iterate `φ^[|P|]` is
a closure operator. -/
def iterateClosure (hφ : ∀ x, x ≤ φ x) : ClosureOperator P :=
  ClosureOperator.mk' φ^[Fintype.card P] (φ.monotone.iterate _)
    (fun x => id_le_iterate_of_id_le hφ _ x)
    fun x => (iterate_fixed (isFixedPt_iterate_card φ hφ x) _).le

theorem iterateClosure_apply (hφ : ∀ x, x ≤ φ x) (x : P) :
    iterateClosure φ hφ x = φ^[Fintype.card P] x := rfl

/-- The closed elements of the stabilization of `φ` are the fixed points of `φ`. -/
theorem isClosed_iterateClosure_iff (hφ : ∀ x, x ≤ φ x) {x : P} :
    (iterateClosure φ hφ).IsClosed x ↔ φ x = x := by
  rw [ClosureOperator.isClosed_iff]
  change φ^[Fintype.card P] x = x ↔ _
  refine ⟨fun h => ?_, fun h => iterate_fixed h _⟩
  have := isFixedPt_iterate_card φ hφ x
  rwa [h] at this

variable [BoundedOrder P] [DecidableEq P] [LocallyFiniteOrder P] (k : Type*) [Ring k]

/-- **A generalization of Crapo's closure theorem**, the case `φ(0) = 0`: D. N. Kozlov, *Collapsing
along monotone poset maps*, Corollary 3.4 (arXiv:math/0503416). Let `P` be a finite poset with `0`
and `1`, let `φ` be an order-preserving map with `x ≤ φ x` for all `x`, and let `Q` contain the
fixed points of `φ`, such that `1` is the only element of `Q` that is mapped to `1` by the
stabilization `φ^∞ = φ^[|P|]`. If `0` is a fixed point, the sum of `μ_P(0, z)` over all `z` with
`φ^∞(z) = 1` is `μ_Q(0, 1)`. -/
theorem sum_mu_iterate_eq_top (hφ : ∀ x, x ≤ φ x) {Q : Set P} [LocallyFiniteOrder Q]
    (hQ : fixedPoints φ ⊆ Q) (hQ1 : Q ∩ {z | φ^[Fintype.card P] z = ⊤} = {⊤})
    (h0 : (⊥ : P) ∈ fixedPoints φ) :
    ∑ z with φ^[Fintype.card P] z = ⊤, mu k (⊥ : P) z =
      mu k (⟨⊥, hQ h0⟩ : Q) ⟨⊤, hQ (top_le_iff.1 (hφ ⊤))⟩ := by
  classical
  have h1 : φ ⊤ = ⊤ := top_le_iff.1 (hφ ⊤)
  have hcl {x : P} : (iterateClosure φ hφ).IsClosed x ↔ φ x = x :=
    isClosed_iterateClosure_iff φ hφ
  refine (sum_mu_closure_eq_sum_subtype k (iterateClosure φ hφ) (Q := Q)
    (fun x hx => hQ (hcl.1 hx)) (hcl.2 h0) (hcl.2 h1)).trans ?_
  refine sum_eq_single_of_mem _ (mem_filter.2 ⟨mem_univ _, hcl.2 h1 |>.closure_eq⟩)
    fun z hz hne => (hne (Subtype.ext ?_)).elim
  have hz' : (z : P) ∈ Q ∩ {z | φ^[Fintype.card P] z = ⊤} := ⟨z.2, (mem_filter.1 hz).2⟩
  rwa [hQ1] at hz'

omit [BoundedOrder P] in
/-- **A generalization of Crapo's closure theorem**, the case `φ(0) ≠ 0`: D. N. Kozlov, *Collapsing
along monotone poset maps*, Corollary 3.4 (arXiv:math/0503416). If `0` is not a fixed point of the
order-preserving map `φ` with `x ≤ φ x` for all `x`, the sum of `μ_P(0, z)` over all `z` with
`φ^∞(z) = q` vanishes, for every `q`, and in particular for `q = 1`. -/
theorem sum_mu_iterate_eq_zero [OrderBot P] (hφ : ∀ x, x ≤ φ x) (h0 : (⊥ : P) ∉ fixedPoints φ)
    (q : P) : ∑ z with φ^[Fintype.card P] z = q, mu k (⊥ : P) z = 0 :=
  sum_mu_closure_eq_zero k (iterateClosure φ hφ)
    (fun h => h0 ((isClosed_iterateClosure_iff φ hφ).1 h)) q

end Iterate

end TopComb
