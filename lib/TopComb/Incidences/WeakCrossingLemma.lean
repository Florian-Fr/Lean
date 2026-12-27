module

public import TopComb.EmbeddedComplexes.CrossingNumber
public import TopComb.Incidences.WeakDrawing
public import TopComb.Piercing.RandomFunctions

@[expose] public section

/-!
# The crossing lemma for arbitrary drawings

Let a graph with `v` vertices and `e ≥ 4 v` edges be drawn in the plane. Then at least
`e³ / (64 v²)` pairs of edges **without a common end** cross. Pairs of edges with a common end may
cross as well; they are not counted. The edges are arbitrary continuous curves, which may have
self-intersections and may pass through points of vertices
(`TopComb.Incidences.WeakDrawing`).

* `TopComb.Incidences.WeakDrawing.card_pow_three_le`: `e³ ≤ 64 v² c` for a simple graph with
  `e ≥ 4 v`, where `c` is the number of pairs of edges without a common end whose curves have a
  common point; `TopComb.Incidences.WeakDrawing.div_le_ncard_meetingPairs` with the quotient.
* `TopComb.Incidences.WeakDrawing.card_pow_three_le_of_multiplicity`: `e³ ≤ 64 m v² c` for
  multigraphs without loops, with at most `m` edges between two vertices and `e ≥ 4 m v`.
* `TopComb.Incidences.WeakDrawing.card_pow_three_le_add`: `e³ ≤ 64 m v² (c + m² v)` without a
  condition for `e`; `TopComb.Incidences.WeakDrawing.div_sub_le_ncard_meetingPairs`: with
  quotients, `e³ / (64 m v²) - m² v ≤ c`.
* `TopComb.Incidences.CrossingDrawing.card_pow_three_le_independentPairs`,
  `TopComb.Incidences.CrossingDrawing.card_pow_three_le_independentPairs_of_multiplicity`: the
  inequalities for drawings, with the number of crossing pairs of edges without a common end.

In `TopComb.Incidences.CrossingLemma` the same inequalities are proved for drawings in which edges
with a common end do not cross. The random choice of vertices and of parallel edges is the same
here: the expected number of meeting pairs of the subgraph induced on a random set of vertices is
`p⁴ c`, because the edges of a meeting pair have four different ends. For edges with a common end
that cross the factor would be `p³`. The bound `c ≥ e - 3 v` for all graphs is
`TopComb.Incidences.WeakDrawing.card_le_add_ncard_meetingPairs`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 4.3.1 and Lemma 4.4.2.
* M. Ajtai, V. Chvátal, M. M. Newborn, E. Szemerédi, *Crossing-free subgraphs*, Theory and practice
  of combinatorics, North-Holland Math. Stud. 60 (1982), 9–12.
* F. T. Leighton, *Complexity issues in VLSI*, MIT Press, 1983.
* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X]

/-- A multigraph with injective `ends` has no parallel edges. -/
theorem ncard_preimage_ends_le_one (hinj : Function.Injective ends) (z : Sym2 V) :
    (ends ⁻¹' {z}).ncard ≤ 1 := by
  rcases (ends ⁻¹' {z}).eq_empty_or_nonempty with h | ⟨e, he⟩
  · simp [h]
  · rw [Set.eq_singleton_iff_unique_mem.2 ⟨he, fun e' he' => hinj (he'.trans he.symm)⟩,
      Set.ncard_singleton]

namespace WeakDrawing

section Fintype

variable [Fintype V] [Fintype E]

/-- The average over random sets of vertices of the bound `e ≤ 3 v + cr`. -/
theorem sq_mul_card_le (h : X ≃ₜ ℂ) (D : WeakDrawing ends X) (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * Fintype.card E ≤ 3 * (p * Fintype.card V) + p ^ 4 * D.meetingPairs.ncard := by
  classical
  set C : Finset (Sym2 E) := D.meetingPairs.toFinite.toFinset with hC
  have hCc : D.meetingPairs.ncard = #C := Set.ncard_eq_toFinset_card _ _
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
      (mk_mem_meetingPairs.1 hz).1 x (Sym2.mem_toFinset.1 hx) (Sym2.mem_toFinset.1 hx')),
      Sym2.card_toFinset_of_not_isDiag _ (hloop e), Sym2.card_toFinset_of_not_isDiag _ (hloop e')]
  · -- the subgraph induced on `W`
    let E' := {e // (ends e).toFinset ⊆ W}
    let ends' : E' → Sym2 {x // x ∈ W} := fun e =>
      (ends e).attachWith fun x hx => e.2 (Sym2.mem_toFinset.2 hx)
    have hends (e : E') : ends e = (ends' e).map Subtype.val :=
      (Sym2.attachWith_map_subtypeVal _).symm
    let D' : WeakDrawing ends' X :=
      D.restrict Subtype.val Subtype.val hends
    have h1 := D'.card_le_add_ncard_meetingPairs h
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
    rw [meetingPairs_restrict Subtype.val_injective, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) (fun z hz => ?_)
      (Sym2.map.injective Subtype.val_injective).injOn (Finset.finite_toSet _)
    refine mem_coe.2 (mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hz, fun x hx => ?_⟩)
    obtain ⟨e, he, hxe⟩ := (mem_filter.1 hx).2
    obtain ⟨e', -, rfl⟩ := Sym2.mem_map.1 he
    exact e'.2 (Sym2.mem_toFinset.2 hxe)

/-- The average over random sets of vertices and random choices of one of the parallel edges. -/
theorem sq_mul_card_div_le (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) (hm0 : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (Fintype.card E / m) ≤
      3 * (p * Fintype.card V) + p ^ 4 * (D.meetingPairs.ncard / m ^ 2) := by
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
  set C : Finset (Sym2 E) := D.meetingPairs.toFinite.toFinset with hC
  have hCc : D.meetingPairs.ncard = #C := Set.ncard_eq_toFinset_card _ _
  let S := Sym2 V → Fin m
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  -- the bound for the subgraph of the edges chosen by `σ`
  have h1 (σ : S) : p ^ 2 * #{e | σ (ends e) = l e} ≤ 3 * (p * Fintype.card V) +
      p ^ 4 * #{z ∈ C | ∀ e ∈ z, σ (ends e) = l e} := by
    let D' : WeakDrawing (fun e : {e // σ (ends e) = l e} => ends e) X :=
      D.restrict id Subtype.val fun e => by rw [Sym2.map_id]; rfl
    have h2 := D'.sq_mul_card_le h
      (fun e e' hee => Subtype.ext (hl' e e' hee (by rw [← e.2, ← e'.2]; exact congrArg σ hee)))
      (fun e => hloop e) hp0 hp1
    rw [Fintype.card_subtype] at h2
    refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)))
    rw [meetingPairs_restrict Function.injective_id, Nat.cast_le, ← Set.ncard_coe_finset]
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
        (mk_mem_meetingPairs.1 hz).1 _ (Sym2.out_fst_mem _) (hee ▸ Sym2.out_fst_mem _)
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

/-- **The crossing lemma for weak drawings of multigraphs.** Let a multigraph with `v` vertices and
`e` edges, without loops and with at most `m` edges between any two vertices, have a weak drawing in
the plane. If `e ≥ 4 m v`, then `e³ ≤ 64 m v² c`, where `c` is the number of pairs of edges without
a common end whose curves have a common point. -/
theorem card_pow_three_le_of_multiplicity (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m)
    (he : 4 * m * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * m * Nat.card V ^ 2 * D.meetingPairs.ncard := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · simp
  have hm0 : 0 < m := lt_of_lt_of_le ((Set.ncard_pos).2 ⟨e₀, rfl⟩) (hm (ends e₀))
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨(ends e₀).out.1⟩
  have hE : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e₀⟩
  have key (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) := D.sq_mul_card_div_le h hloop hm hm0 hp0 hp1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at *
  generalize Fintype.card V = x at *
  generalize Fintype.card E = y at *
  generalize D.meetingPairs.ncard = c at *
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

/-- **The crossing lemma for weak drawings.** Let a simple graph with `v` vertices and `e ≥ 4 v`
edges have a weak drawing in the plane. Then `e³ ≤ 64 v² c`, where `c` is the number of pairs of
edges without a common end whose curves have a common point. -/
theorem card_pow_three_le (h : X ≃ₜ ℂ) (D : WeakDrawing ends X) (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (he : 4 * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * Nat.card V ^ 2 * D.meetingPairs.ncard := by
  have := D.card_pow_three_le_of_multiplicity (m := 1) h hloop
    (ncard_preimage_ends_le_one hinj)
    (by simpa using he)
  simpa using this

/-- **The crossing lemma for weak drawings** with the quotient: there are at least `e³ / (64 v²)`
meeting pairs. -/
theorem div_le_ncard_meetingPairs (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hinj : Function.Injective ends) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (he : 4 * Nat.card V ≤ Nat.card E) :
    (Nat.card E : ℝ) ^ 3 / (64 * (Nat.card V : ℝ) ^ 2) ≤ D.meetingPairs.ncard := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm (D.meetingPairs.ncard : ℝ)]
  exact_mod_cast D.card_pow_three_le h hinj hloop he

/-- **The crossing lemma for weak drawings of multigraphs**, without a condition for the number of
edges: `e³ ≤ 64 m v² (c + m² v)`. -/
theorem card_pow_three_le_add (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) :
    Nat.card E ^ 3 ≤
      64 * m * Nat.card V ^ 2 * (D.meetingPairs.ncard + m ^ 2 * Nat.card V) := by
  rcases le_total (4 * m * Nat.card V) (Nat.card E) with he | he
  · exact (D.card_pow_three_le_of_multiplicity h hloop hm he).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · calc _ ≤ (4 * m * Nat.card V) ^ 3 := Nat.pow_le_pow_left he 3
      _ = 64 * m * Nat.card V ^ 2 * (m ^ 2 * Nat.card V) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- **The crossing lemma for weak drawings of multigraphs**, with quotients:
`e³ / (64 m v²) - m² v ≤ c`. -/
theorem div_sub_le_ncard_meetingPairs (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) :
    (Nat.card E : ℝ) ^ 3 / (64 * m * (Nat.card V : ℝ) ^ 2) - (m : ℝ) ^ 2 * Nat.card V ≤
      D.meetingPairs.ncard := by
  rw [sub_le_iff_le_add]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm]
  exact_mod_cast D.card_pow_three_le_add h hloop hm

end WeakDrawing

namespace CrossingDrawing

variable [Finite V] [Finite E]

/-- **The crossing lemma for drawings of multigraphs** with at most `m` edges between two vertices
and with `e ≥ 4 m v`: at least `e³ / (64 m v²)` pairs of edges without a common end cross. Edges
with a common end may cross. -/
theorem card_pow_three_le_independentPairs_of_multiplicity (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m)
    (he : 4 * m * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * m * Nat.card V ^ 2 * D.independentPairs.ncard := by
  rw [← meetingPairs_toWeakDrawing]
  exact D.toWeakDrawing.card_pow_three_le_of_multiplicity h hloop hm he

/-- **The crossing lemma for drawings of simple graphs** with `e ≥ 4 v`: at least `e³ / (64 v²)`
pairs of edges without a common end cross. Edges with a common end may cross. -/
theorem card_pow_three_le_independentPairs (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X)
    (hinj : Function.Injective ends) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (he : 4 * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * Nat.card V ^ 2 * D.independentPairs.ncard := by
  rw [← meetingPairs_toWeakDrawing]
  exact D.toWeakDrawing.card_pow_three_le h hinj hloop he

end CrossingDrawing

end TopComb.Incidences
