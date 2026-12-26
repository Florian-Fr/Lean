module

public import TopComb.EmbeddedComplexes.CrossingNumber
public import TopComb.Incidences.Drawing
public import TopComb.Piercing.RandomFunctions

@[expose] public section

/-!
# The crossing lemma

Let a graph with `v` vertices and `e ≥ 4 v` edges be drawn in the plane such that edges with a
common end do not cross (`TopComb.Incidences.CrossingDrawing.IsProper`). The edges are arbitrary
simple curves. Then at least `e³ / (64 v²)` pairs of edges cross.

* `TopComb.Incidences.CrossingDrawing.card_pow_three_le`: **the crossing lemma** for simple graphs,
  `e³ ≤ 64 v² cr`; `TopComb.Incidences.CrossingDrawing.div_le_ncard_crossingPairs` with the
  quotient, and `TopComb.Incidences.CrossingDrawing.card_edgeSet_pow_three_le` for `SimpleGraph`.
* `TopComb.Incidences.CrossingDrawing.card_pow_three_le_of_multiplicity`: **the crossing lemma for
  multigraphs** without loops and with at most `m` edges between two vertices:
  `e³ ≤ 64 m v² cr` for `e ≥ 4 m v`.

Here `cr` is the number of pairs of edges that cross. The number of crossings is at least as large
(`TopComb.Incidences.CrossingDrawing.ncard_crossingPairs_le_sum`).

The proof is the usual one: the bound `cr ≥ e - 3 v` is applied to the subgraph induced on a random
set of vertices, which contains each vertex independently with probability `4 m v / e`. For
multigraphs, one of `m` colours is moreover chosen at random for each pair of vertices, and of the
edges between two vertices, which have different colours, only the one with the chosen colour is
taken.

## References

* M. Ajtai, V. Chvátal, M. M. Newborn, E. Szemerédi, *Crossing-free subgraphs*, Theory and practice
  of combinatorics, North-Holland Math. Stud. 60 (1982), 9–12.
* F. T. Leighton, *Complexity issues in VLSI*, MIT Press, 1983.
* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

namespace CrossingDrawing

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X]
  {D : CrossingDrawing ends X}

section Fintype

variable [Fintype V] [Fintype E]

/-- The average over random sets of vertices of the bound `e ≤ 3 v + cr`. -/
theorem sq_mul_card_le (h : X ≃ₜ ℂ) (hD : D.IsProper) (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * Fintype.card E ≤ 3 * (p * Fintype.card V) + p ^ 4 * D.crossingPairs.ncard := by
  classical
  set C : Finset (Sym2 E) := D.crossingPairs.toFinite.toFinset with hC
  have hCc : D.crossingPairs.ncard = #C := Set.ncard_eq_toFinset_card _ _
  rw [hCc, ← card_univ, ← card_univ]
  have key := EmbeddedComplexes.pow_mul_card_le_of_forall_subset (A := (univ : Finset E))
    (B := (univ : Finset V)) (C := C) (u := fun e => (ends e).toFinset) (v := fun x => {x})
    (w := fun z => {x | ∃ e ∈ z, x ∈ ends e}) (a := 2) (b := 1) (c := 4) (k := 3) (p := p)
    (fun e _ => Sym2.card_toFinset_of_not_isDiag _ (hloop e)) (fun x _ => card_singleton x)
    (fun z hz => ?_) (fun W => ?_) hp0 hp1
  · simpa using key
  · rw [hC, Set.Finite.mem_toFinset] at hz
    induction z using Sym2.ind with | _ e e' => ?_
    have h1 : ({x | ∃ f ∈ s(e, e'), x ∈ ends f} : Finset V) =
        (ends e).toFinset ∪ (ends e').toFinset := by
      ext x
      simp
    rw [h1, card_union_of_disjoint (disjoint_left.2 fun x hx hx' =>
      hD e e' hz x (Sym2.mem_toFinset.1 hx) (Sym2.mem_toFinset.1 hx')),
      Sym2.card_toFinset_of_not_isDiag _ (hloop e), Sym2.card_toFinset_of_not_isDiag _ (hloop e')]
  · -- the subgraph induced on `W`
    let E' := {e // (ends e).toFinset ⊆ W}
    let ends' : E' → Sym2 {x // x ∈ W} := fun e =>
      (ends e).attachWith fun x hx => e.2 (Sym2.mem_toFinset.2 hx)
    have hends (e : E') : ends e = (ends' e).map Subtype.val :=
      (Sym2.attachWith_map_subtypeVal _).symm
    let D' : CrossingDrawing ends' X :=
      D.restrict Subtype.val Subtype.val Subtype.val_injective hends
    have h1 := D'.card_le_add_ncard_crossingPairs h
      (fun e e' hee => Subtype.ext (hinj (by rw [hends, hends, hee])))
      fun e he => hloop e (by
        rw [hends]
        exact (Sym2.isDiag_map Subtype.val_injective).2 he)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Fintype.card_subtype] at h1
    have h2 : #{x : V | {x} ⊆ W} = #W := by
      congr 1
      ext x
      simp
    rw [h2]
    refine h1.trans (Nat.add_le_add_left ?_ _)
    rw [crossingPairs_restrict _ Subtype.val_injective, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) (fun z hz => ?_)
      (Sym2.map.injective Subtype.val_injective).injOn (Finset.finite_toSet _)
    refine mem_coe.2 (mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hz, fun x hx => ?_⟩)
    obtain ⟨e, he, hxe⟩ := (mem_filter.1 hx).2
    obtain ⟨e', -, rfl⟩ := Sym2.mem_map.1 he
    exact e'.2 (Sym2.mem_toFinset.2 hxe)

/-- The average over random sets of vertices and random choices of one of the parallel edges. -/
theorem sq_mul_card_div_le (h : X ≃ₜ ℂ) (hD : D.IsProper) (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ}
    (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) (hm0 : 0 < m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (Fintype.card E / m) ≤
      3 * (p * Fintype.card V) + p ^ 4 * (D.crossingPairs.ncard / m ^ 2) := by
  classical
  -- parallel edges get different labels
  have hl (z : Sym2 V) : Nonempty ((ends ⁻¹' {z} : Set E) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hm z)
  let f (z : Sym2 V) := (hl z).some
  let l (e : E) : Fin m := f (ends e) ⟨e, rfl⟩
  have hl' (e e' : E) (h1 : ends e = ends e') (h2 : l e = l e') : e = e' := by
    have h3 (z : Sym2 V) (hz : ends e = z) : l e = f z ⟨e, hz⟩ := by
      subst hz
      rfl
    exact congrArg Subtype.val ((f (ends e')).injective ((h3 _ h1).symm.trans h2))
  set C : Finset (Sym2 E) := D.crossingPairs.toFinite.toFinset with hC
  have hCc : D.crossingPairs.ncard = #C := Set.ncard_eq_toFinset_card _ _
  let S := Sym2 V → Fin m
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  -- the bound for the subgraph of the edges chosen by `σ`
  have h1 (σ : S) : p ^ 2 * #{e | σ (ends e) = l e} ≤ 3 * (p * Fintype.card V) +
      p ^ 4 * #{z ∈ C | ∀ e ∈ z, σ (ends e) = l e} := by
    let D' : CrossingDrawing (fun e : {e // σ (ends e) = l e} => ends e) X :=
      D.restrict id Subtype.val Function.injective_id fun e => by rw [Sym2.map_id]; rfl
    have h2 := sq_mul_card_le (D := D') h (hD.restrict _ Subtype.val_injective _)
      (fun e e' hee => Subtype.ext (hl' e e' hee (by rw [← e.2, ← e'.2]; exact congrArg σ hee)))
      (fun e => hloop e) hp0 hp1
    rw [Fintype.card_subtype] at h2
    refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)))
    rw [crossingPairs_restrict _ Subtype.val_injective, Nat.cast_le, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) (fun z hz => ?_)
      (Sym2.map.injective Subtype.val_injective).injOn (Finset.finite_toSet _)
    refine mem_coe.2 (mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hz, fun e he => ?_⟩)
    obtain ⟨e', -, rfl⟩ := Sym2.mem_map.1 he
    exact e'.2
  -- the sums over all choices
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ σ : S, (#{e | σ (ends e) = l e} : ℝ) = Fintype.card S * (Fintype.card E / m) := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm]
    have h3 (e : E) : ∑ σ : S, ((if σ (ends e) = l e then 1 else 0 : ℕ) : ℝ) =
        Fintype.card S / m := by
      have := Piercing.card_filter_eqOn_mul_pow (α := Fin m) {ends e} fun _ => l e
      simp only [mem_singleton, forall_eq, card_singleton, pow_one, Fintype.card_fin] at this
      rw [eq_div_iff hm'.ne', ← Nat.cast_sum, ← card_filter]
      exact_mod_cast this
    rw [sum_congr rfl fun e _ => h3 e, sum_const, card_univ, nsmul_eq_mul]
    ring
  have h3 : ∑ σ : S, (#{z ∈ C | ∀ e ∈ z, σ (ends e) = l e} : ℝ) =
      Fintype.card S * (#C / m ^ 2) := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm]
    have h3 (z : Sym2 E) (hz : z ∈ C) :
        ∑ σ : S, ((if ∀ e ∈ z, σ (ends e) = l e then 1 else 0 : ℕ) : ℝ) =
          Fintype.card S / m ^ 2 := by
      rw [hC, Set.Finite.mem_toFinset] at hz
      induction z using Sym2.ind with | _ e e' => ?_
      have hne : ends e ≠ ends e' := fun hee =>
        hD e e' hz _ (Sym2.out_fst_mem _) (hee ▸ Sym2.out_fst_mem _)
      have := Piercing.card_filter_eqOn_mul_pow (α := Fin m) {ends e, ends e'}
        fun z => if z = ends e then l e else l e'
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true, hne.symm,
        ite_false, card_pair hne, Fintype.card_fin] at this
      rw [eq_div_iff (by positivity), ← Nat.cast_sum, ← card_filter]
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact_mod_cast this
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
    ring
  have h4 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset S)) => h1 σ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_sum, h2, h3] at h4
  rw [hCc]
  refine le_of_mul_le_mul_left ?_ hS
  calc _ = _ := by ring
    _ ≤ _ := h4
    _ = _ := by ring

end Fintype

variable [Finite V] [Finite E]

/-- **The crossing lemma for multigraphs** (L. A. Székely, *Crossing numbers and hard Erdős problems
in discrete geometry*, 1997). Let a multigraph with `v` vertices and `e` edges, without loops and
with at most `m` edges between any two vertices, be drawn in the plane such that edges with a common
end do not cross. If `e ≥ 4 m v`, then `e³ ≤ 64 m v² cr`, where `cr` is the number of pairs of edges
that cross. -/
theorem card_pow_three_le_of_multiplicity (h : X ≃ₜ ℂ) (hD : D.IsProper)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m)
    (he : 4 * m * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * m * Nat.card V ^ 2 * D.crossingPairs.ncard := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · simp
  have hm0 : 0 < m := lt_of_lt_of_le ((Set.ncard_pos).2 ⟨e₀, rfl⟩) (hm (ends e₀))
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨(ends e₀).out.1⟩
  have hE : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e₀⟩
  have key (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) := sq_mul_card_div_le h hD hloop hm hm0 hp0 hp1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at *
  generalize Fintype.card V = x at *
  generalize Fintype.card E = y at *
  generalize D.crossingPairs.ncard = c at *
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hx : (0 : ℝ) < x := by exact_mod_cast hV
  have hy : (0 : ℝ) < y := by exact_mod_cast hE
  have h1 := key (4 * m * x / y) (by positivity) ((div_le_one hy).2 (by exact_mod_cast he))
  have h2 : (4 * m * x / y : ℝ) ^ 2 * (y / m) = 16 * (m * x ^ 2 / y) := by
    field_simp
    ring
  have h3 : 3 * (4 * m * x / y * x : ℝ) = 12 * (m * x ^ 2 / y) := by ring
  have h4 : (4 * m * x / y : ℝ) ^ 4 * (c / m ^ 2) =
      4 * (m * x ^ 2 / y) * (64 * m * x ^ 2 * c / y ^ 3) := by
    field_simp
    ring
  rw [h2, h3, h4] at h1
  have h5 : (0 : ℝ) < m * x ^ 2 / y := by positivity
  have h6 : (1 : ℝ) ≤ 64 * m * x ^ 2 * c / y ^ 3 := by nlinarith
  rw [one_le_div (by positivity)] at h6
  exact_mod_cast h6

/-- **The crossing lemma** (M. Ajtai, V. Chvátal, M. M. Newborn, E. Szemerédi, *Crossing-free
subgraphs*, 1982; F. T. Leighton, *Complexity issues in VLSI*, 1983). Let a simple graph with `v`
vertices and `e ≥ 4 v` edges be drawn in the plane such that edges with a common end do not cross.
Then `e³ ≤ 64 v² cr`, where `cr` is the number of pairs of edges that cross. -/
theorem card_pow_three_le (h : X ≃ₜ ℂ) (hD : D.IsProper) (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (he : 4 * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * Nat.card V ^ 2 * D.crossingPairs.ncard := by
  have := card_pow_three_le_of_multiplicity (m := 1) h hD hloop
    (fun z => (Set.ncard_le_one_iff (Set.toFinite _)).2 fun ha hb => hinj (ha.trans hb.symm))
    (by simpa using he)
  simpa using this

/-- **The crossing lemma** with the quotient: at least `e³ / (64 v²)` pairs of edges cross. -/
theorem div_le_ncard_crossingPairs (h : X ≃ₜ ℂ) (hD : D.IsProper) (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (he : 4 * Nat.card V ≤ Nat.card E) :
    (Nat.card E : ℝ) ^ 3 / (64 * (Nat.card V : ℝ) ^ 2) ≤ D.crossingPairs.ncard := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm (D.crossingPairs.ncard : ℝ)]
  exact_mod_cast card_pow_three_le h hD hinj hloop he

omit [Finite E] in
/-- **The crossing lemma** for a drawing in the Euclidean plane of a finite graph `G`. -/
theorem card_edgeSet_pow_three_le {G : SimpleGraph V}
    {D : CrossingDrawing (Subtype.val : G.edgeSet → Sym2 V) (EuclideanSpace ℝ (Fin 2))}
    (hD : D.IsProper) (he : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard ^ 3 ≤ 64 * Nat.card V ^ 2 * D.crossingPairs.ncard := by
  rw [← Nat.card_coe_set_eq] at he ⊢
  exact card_pow_three_le euclideanPlaneHomeomorph hD Subtype.val_injective
    (fun e => G.not_isDiag_of_mem_edgeSet e.2) he

end CrossingDrawing

end TopComb.Incidences
