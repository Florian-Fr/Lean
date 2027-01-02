module

public import TopComb.Girth.MooreBound
public import TopComb.Simplicial.AlternatingCochains
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Sums along short walks in graphs of large girth

Let `G` be a graph and `c` an antisymmetric function on the pairs of vertices, with values in a
commutative ring.

* `SimpleGraph.Walk.sumDarts c p`: the sum of `c` over the steps of a walk `p`.
* `SimpleGraph.Walk.sumDarts_eq_zero_of_lt_egirth`: the sum over a closed walk with fewer steps than
  the girth of `G` is zero.
* `geodesicSum G c j`: the function of pairs `(u, v)` at a distance of at most `j` that is the sum
  of `c` along a shortest walk. If the girth is greater than `3 j` it is an alternating cocycle on
  the complexes whose simplices have diameter at most `j`, and it extends `c`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex
open AbstractSimplicialComplex (RealizationCell)

universe u v

namespace SimpleGraph.Walk

variable {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R] (c : V → V → R)

/-- The sum of a function of pairs over the steps of a walk. -/
def sumDarts {u v : V} (p : G.Walk u v) : R := (p.darts.map fun d => c d.fst d.snd).sum

@[simp] theorem sumDarts_nil (u : V) : (nil : G.Walk u u).sumDarts c = 0 := rfl

@[simp] theorem sumDarts_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).sumDarts c = c u v + p.sumDarts c := by
  simp [sumDarts]

theorem sumDarts_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).sumDarts c = p.sumDarts c + q.sumDarts c := by
  simp [sumDarts]

variable {c}

theorem sumDarts_reverse (hc : ∀ u v, c v u = -c u v) {u v : V} (p : G.Walk u v) :
    p.reverse.sumDarts c = -p.sumDarts c := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [reverse_cons, sumDarts_append, ih, sumDarts_cons, sumDarts_cons, sumDarts_nil, hc]
    ring

/-- A walk and a path with the same ends and together fewer steps than the girth have the same
sum. -/
theorem sumDarts_eq_of_isPath (hc : ∀ u v, c v u = -c u v) {u v : V} (p : G.Walk u v) :
    ∀ q : G.Walk u v, q.IsPath → ((p.length + q.length : ℕ) : ℕ∞) < G.egirth →
      p.sumDarts c = q.sumDarts c := by
  classical
  induction p with
  | nil =>
    intro q hq _
    rw [(isPath_iff_nil.1 hq).eq_nil]
  | @cons u w v h p ih =>
    intro q hq hlt
    rw [length_cons] at hlt
    by_cases hw : w ∈ q.support
    · have h₁ : (cons h nil : G.Walk u w).IsPath := by simp [h.ne]
      have h₂ := q.length_takeUntil_le_length hw
      have h₃ := q.length_dropUntil_le_length hw
      have h₄ : (cons h nil : G.Walk u w) = q.takeUntil w hw :=
        TopComb.Girth.eq_of_isPath_of_add_lt_egirth h₁ (hq.takeUntil hw)
          (lt_of_le_of_lt (Nat.cast_le.2 (by simp; omega)) hlt)
      have h₅ := ih (q.dropUntil w hw) (hq.dropUntil hw)
        (lt_of_le_of_lt (Nat.cast_le.2 (by omega)) hlt)
      have h₆ := congrArg (sumDarts c) (q.take_spec hw)
      rw [sumDarts_append, ← h₄] at h₆
      rw [← h₆, sumDarts_cons, sumDarts_cons, h₅, sumDarts_nil, add_zero]
    · have h₁ := ih (cons h.symm q) (hq.cons hw)
        (lt_of_le_of_lt (Nat.cast_le.2 (by rw [length_cons]; omega)) hlt)
      rw [sumDarts_cons, h₁, sumDarts_cons, hc]
      ring

/-- **The sum over a short closed walk is zero.** -/
theorem sumDarts_eq_zero_of_lt_egirth (hc : ∀ u v, c v u = -c u v) {u : V} (p : G.Walk u u)
    (h : (p.length : ℕ∞) < G.egirth) : p.sumDarts c = 0 :=
  sumDarts_eq_of_isPath hc p nil IsPath.nil (by simpa using h)

/-- Two walks with the same ends and together fewer steps than the girth have the same sum. -/
theorem sumDarts_eq_of_add_lt_egirth (hc : ∀ u v, c v u = -c u v) {u v : V} (p q : G.Walk u v)
    (h : ((p.length + q.length : ℕ) : ℕ∞) < G.egirth) : p.sumDarts c = q.sumDarts c := by
  have h₁ := sumDarts_eq_zero_of_lt_egirth hc (p.append q.reverse) (by simpa using h)
  rw [sumDarts_append, sumDarts_reverse hc] at h₁
  exact add_neg_eq_zero.1 h₁

end SimpleGraph.Walk

namespace TopComb

open SimpleGraph

variable {V : Type u} {R : Type v} [CommRing R]

/-- Alternating functions of two vertices. -/
theorem isAlternating_two {F : V → V → R} (h : ∀ u v, F v u = -F u v) (h₀ : ∀ u, F u u = 0) :
    IsAlternating fun w : Fin 2 → V => F (w 0) (w 1) where
  comp_perm w σ := by
    have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rcases hσ σ with rfl | rfl
    · simp
    · simp [h (w 0) (w 1)]
  eq_zero w hw := by
    have h₁ : w 0 = w 1 := by
      by_contra hne
      refine hw fun i j hij => ?_
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd hij hne, absurd hij.symm hne, rfl]
    rw [h₁]
    exact h₀ _

variable (G : SimpleGraph V) (c : V → V → R) (j : ℕ)

open Classical in
/-- The sum of `c` along a shortest walk from `u` to `v`, if the distance is at most `j`, and zero
otherwise. -/
def geodesicSum (u v : V) : R :=
  if h : G.edist u v ≤ j then
    (exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top j) h)).choose.sumDarts c
  else 0

variable {G c j}

theorem geodesicSum_eq (hc : ∀ u v, c v u = -c u v) (hG : ((2 * j : ℕ) : ℕ∞) < G.egirth) {u v : V}
    (p : G.Walk u v) (hp : p.length ≤ j) : geodesicSum G c j u v = p.sumDarts c := by
  have h : G.edist u v ≤ j := (edist_le p).trans (Nat.cast_le.2 hp)
  have h₁ := (exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top j) h)).choose_spec
  rw [geodesicSum, dite_eq_left h]
  refine Walk.sumDarts_eq_of_add_lt_egirth hc _ _ (lt_of_le_of_lt ?_ hG)
  rw [← h₁, Nat.cast_le] at h
  exact Nat.cast_le.2 (by omega)

theorem isAlternating_geodesicSum (hc : ∀ u v, c v u = -c u v)
    (hG : ((2 * j : ℕ) : ℕ∞) < G.egirth) :
    IsAlternating fun w : Fin 2 → V => geodesicSum G c j (w 0) (w 1) := by
  refine isAlternating_two (fun u v => ?_) fun u => ?_
  · by_cases h : G.edist u v ≤ j
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top j) h)
      have hp' : p.length ≤ j := by rwa [← hp, Nat.cast_le] at h
      rw [geodesicSum_eq hc hG p hp', geodesicSum_eq hc hG p.reverse (by simpa using hp'),
        Walk.sumDarts_reverse hc]
    · have h' : ¬ G.edist v u ≤ j := by rwa [G.edist_comm]
      rw [geodesicSum, geodesicSum, dite_eq_right h, dite_eq_right h', neg_zero]
  · exact geodesicSum_eq hc hG Walk.nil (by simp)

/-- The sums along the shortest walks between three vertices with pairwise distance at most `j`
satisfy the cocycle condition if the girth is greater than `3 j`. -/
theorem geodesicSum_cocycle (hc : ∀ u v, c v u = -c u v) (hG : ((3 * j : ℕ) : ℕ∞) < G.egirth)
    (w : Fin 3 → V) (h : ∀ a b, G.edist (w a) (w b) ≤ j) :
    ∑ i : Fin 3, (-1 : R) ^ (i : ℕ) *
      geodesicSum G c j ((w ∘ i.succAbove) 0) ((w ∘ i.succAbove) 1) = 0 := by
  have hG' : ((2 * j : ℕ) : ℕ∞) < G.egirth := lt_of_le_of_lt (Nat.cast_le.2 (by omega)) hG
  have key (a b) : ∃ p : G.Walk (w a) (w b), p.length ≤ j := by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top j) (h a b))
    exact ⟨p, by simpa [← hp] using h a b⟩
  obtain ⟨p, hp⟩ := key 0 1
  obtain ⟨q, hq⟩ := key 1 2
  obtain ⟨r, hr⟩ := key 0 2
  have h₁ := Walk.sumDarts_eq_of_add_lt_egirth hc (p.append q) r
    (lt_of_le_of_lt (Nat.cast_le.2 (by rw [Walk.length_append]; omega)) hG)
  rw [Walk.sumDarts_append] at h₁
  have h₂ : geodesicSum G c j (w 0) (w 1) = _ := geodesicSum_eq hc hG' p hp
  have h₃ : geodesicSum G c j (w 1) (w 2) = _ := geodesicSum_eq hc hG' q hq
  have h₄ : geodesicSum G c j (w 0) (w 2) = _ := geodesicSum_eq hc hG' r hr
  rw [Fin.sum_univ_three]
  change (-1 : R) ^ 0 * geodesicSum G c j (w 1) (w 2) + (-1 : R) ^ 1 *
    geodesicSum G c j (w 0) (w 2) + (-1 : R) ^ 2 * geodesicSum G c j (w 0) (w 1) = 0
  rw [h₂, h₃, h₄, ← h₁]
  ring

end TopComb
