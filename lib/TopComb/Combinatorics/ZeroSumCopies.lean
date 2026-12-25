module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Zero-sum copies of hypergraphs and zero-sum delta-systems

A hypergraph with vertex set `W` is given by its finite set `E` of edges. The Ramsey property
`TopComb.HasZeroSumCopies E m α` says that for every map `c` from the finite subsets of `α` to
`ℤ/m` there is a copy of `E` in `α` whose edges have values with sum `0`; the least number of
elements of such a set `α` is the zero-sum Ramsey number `R(E, ℤ/m)`.

* `TopComb.HasZeroSumCopies.copies`: if every set with `n` elements has this property for `E` and
  `ℤ/M`, and `α` has it for the hypergraph of `t` disjoint edges with `n` elements and `ℤ/k`, then
  `α` has it for `t` disjoint copies of `E` and `ℤ/(Mk)`. This is the step from matchings to
  multiple copies of a hypergraph in a theorem of Y. Caro: with the value `tn + k - 1` of the
  Ramsey number of `t` disjoint edges for `k ∣ t` it reads
  `R(tE, ℤ/(Mk)) ≤ t R(E, ℤ/M) + k - 1`.
* `TopComb.exists_coloring_no_zero_sum_deltaSystem`: a delta-system of `t` sets with `r` elements
  and a core with `q < r` elements has zero-sum Ramsey number at least `(r - q)t + max(q, k - 1)`
  for `ℤ/k` if `k ∣ t`.

## References

* Y. Caro, *On zero-sum delta-systems and multiple copies of hypergraphs*, Journal of Graph Theory
  15 (1991), 511–521.
* Y. Caro and C. Provstgaard, *Zero-sum delta-systems and multiple copies of graphs*, Journal of
  Graph Theory 32 (1999), 207–216.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### Multiple copies -/

/-- For every map `c` from the finite subsets of `α` to `ℤ/m` there is a copy of the hypergraph with
the edges `E` in `α` such that the values of its edges have sum `0`. Only the values of `c` on sets
with as many elements as some edge of `E` matter. -/
def HasZeroSumCopies {W : Type*} (E : Finset (Finset W)) (m : ℕ) (α : Type*) : Prop :=
  ∀ c : Finset α → ZMod m, ∃ φ : W ↪ α, ∑ e ∈ E, c (e.map φ) = 0

open scoped Classical in
/-- The hypergraph of `t` disjoint copies of the hypergraph with the edges `E`. -/
noncomputable def copies {W : Type*} (t : ℕ) (E : Finset (Finset W)) :
    Finset (Finset (Fin t × W)) :=
  univ.biUnion fun i => E.image fun e => e.map (.sectR i W)

variable {W α : Type*} {E : Finset (Finset W)} {M k n t : ℕ}

theorem sum_copies {β : Type*} [AddCommMonoid β] (hE : ∅ ∉ E) (f : Finset (Fin t × W) → β) :
    ∑ e ∈ copies t E, f e = ∑ i, ∑ e ∈ E, f (e.map (.sectR i W)) := by
  classical
  have hfst {i : Fin t} {e : Finset W} {x : Fin t × W} (h : x ∈ e.map (.sectR i W)) : x.1 = i := by
    obtain ⟨w, -, rfl⟩ := mem_map.1 h
    rfl
  rw [copies, sum_biUnion]
  · exact sum_congr rfl fun i _ => sum_image fun e _ e' _ h => map_injective _ h
  · intro i _ j _ hij
    refine disjoint_left.2 fun x hx hx' => hij ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    obtain ⟨e', -, h⟩ := mem_image.1 hx'
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 fun h0 => hE (h0 ▸ he)
    have hm := mem_map_of_mem (.sectR i W) hw
    exact (hfst hm).symm.trans (hfst (h ▸ hm))

/-- **Zero-sum copies from zero-sum matchings** (Y. Caro, *On zero-sum delta-systems and multiple
copies of hypergraphs*, 1991). Let `E` be a hypergraph with nonempty edges such that every set with
`n` elements has a zero-sum copy of `E` modulo `M`. If `α` has zero-sum copies modulo `k` of the
hypergraph of `t` disjoint edges with `n` elements, it has zero-sum copies modulo `Mk` of the
hypergraph of `t` disjoint copies of `E`. -/
theorem HasZeroSumCopies.copies (hM : 0 < M) (hk : 0 < k) (hE : ∅ ∉ E)
    (h : HasZeroSumCopies E M (Fin n))
    (h' : HasZeroSumCopies (copies t {(univ : Finset (Fin n))}) k α) :
    HasZeroSumCopies (copies t E) (M * k) α := by
  classical
  intro c
  have : NeZero (M * k) := ⟨(Nat.mul_pos hM hk).ne'⟩
  -- a copy of `E` in every set with `n` elements, with sum divisible by `M`
  have key (S : Finset α) (hS : S.card = n) : ∃ ψ : W ↪ α, (∀ w, ψ w ∈ S) ∧
      M ∣ (∑ e ∈ E, c (e.map ψ)).val := by
    let g : Fin n ↪ α := (S.equivFinOfCardEq hS).symm.toEmbedding.trans (.subtype _)
    obtain ⟨φ, hφ⟩ := h fun e => ZMod.castHom (Dvd.intro k rfl) (ZMod M) (c (e.map g))
    refine ⟨φ.trans g, fun w => Subtype.property _, ?_⟩
    rw [← map_sum, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff] at hφ
    simpa only [map_map] using hφ
  choose ψ hψ hdvd using key
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨φ, -⟩ := h 0
    have : IsEmpty W := φ.toFun.isEmpty
    refine ⟨.ofIsEmpty, ?_⟩
    have hE0 : E = ∅ := eq_empty_of_forall_notMem fun e he => hE (e.eq_empty_of_isEmpty ▸ he)
    rw [sum_copies hE, hE0]
    simp
  have hu : ∅ ∉ ({univ} : Finset (Finset (Fin n))) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa using (univ_nonempty (α := Fin n)).ne_empty.symm
  obtain ⟨Φ, hΦ⟩ := h' fun S => if hS : S.card = n then
    ((∑ e ∈ E, c (e.map (ψ S hS))).val / M : ℕ) else 0
  rw [sum_copies hu] at hΦ
  let S (i : Fin t) : Finset α := ((univ : Finset (Fin n)).map (.sectR i (Fin n))).map Φ
  have hS (i) : (S i).card = n := by simp [S]
  have hdis {i j : Fin t} {x : α} (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
    obtain ⟨_, ha, rfl⟩ := mem_map.1 hi
    obtain ⟨a, -, rfl⟩ := mem_map.1 ha
    obtain ⟨_, hb, h⟩ := mem_map.1 hj
    obtain ⟨b, -, rfl⟩ := mem_map.1 hb
    exact (congrArg Prod.fst (Φ.injective h)).symm
  let Ψ : Fin t × W ↪ α := ⟨fun p => ψ (S p.1) (hS p.1) p.2, by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    dsimp only at h
    have hij : i = j := hdis (hψ _ (hS i) v) (h ▸ hψ _ (hS j) w)
    subst hij
    exact Prod.ext rfl ((ψ _ (hS i)).injective h)⟩
  refine ⟨Ψ, ?_⟩
  have hsum : ∑ i, (((∑ e ∈ E, c (e.map (ψ (S i) (hS i)))).val / M : ℕ) : ZMod k) = 0 := by
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hΦ
    rw [sum_singleton]
    split_ifs with hi
    · rfl
    · exact absurd (hS i) hi
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hsum
  have hval (i) : ∑ e ∈ E, c ((e.map (.sectR i W)).map Ψ) =
      ((M * ((∑ e ∈ E, c (e.map (ψ (S i) (hS i)))).val / M) : ℕ) : ZMod (M * k)) := by
    rw [Nat.mul_div_cancel' (hdvd _ (hS i)), ZMod.natCast_val, ZMod.cast_id]
    exact sum_congr rfl fun e _ => by rw [map_map]; rfl
  rw [sum_copies hE, sum_congr rfl fun i _ => hval i, ← Nat.cast_sum, ← mul_sum,
    ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_left M hsum

/-! ### Delta-systems -/

/-- **Lower bound for zero-sum delta-systems** (Y. Caro, *On zero-sum delta-systems and multiple
copies of hypergraphs*, 1991). Let `k ∣ t` and `q < r`. On a set with fewer than
`(r - q)t + max(q, k - 1)` elements there is a coloring of the subsets with values in `ℤ/k` for
which no `t` sets with `r` elements, any two of which intersect in the same set with `q` elements,
have sum `0`. The color of a set is its number of marked elements, for `k - 1` marked elements. -/
theorem exists_coloring_no_zero_sum_deltaSystem [Fintype α] [DecidableEq α] {q r : ℕ} (hk : 0 < k)
    (ht : 0 < t) (hkt : k ∣ t) (hqr : q < r)
    (hα : Fintype.card α < (r - q) * t + max q (k - 1)) :
    ∃ c : Finset α → ZMod k, ∀ (Q : Finset α) (A : Fin t → Finset α), Q.card = q →
      (∀ i, (A i).card = r) → (∀ i, Q ⊆ A i) → (∀ i j, i ≠ j → A i ∩ A j = Q) →
        ∑ i, c (A i) ≠ 0 := by
  obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (n := min (Fintype.card α) (k - 1)) (by rw [card_univ]; exact min_le_left _ _)
  refine ⟨fun e => ((e ∩ M).card : ZMod k), fun Q A hQ hA hQA hAA => ?_⟩
  let U := univ.biUnion fun i => A i \ Q
  have hU : U.card = (r - q) * t := by
    rw [card_biUnion]
    · simp [card_sdiff_of_subset (hQA _), hA, hQ, mul_comm]
    · intro i _ j _ hij
      refine disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 ?_
      rw [← hAA i j hij]
      exact mem_inter.2 ⟨(mem_sdiff.1 hx).1, (mem_sdiff.1 hx').1⟩
  have hUQ : Disjoint U Q := by
    refine disjoint_left.2 fun x hx hxQ => ?_
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
    exact (mem_sdiff.1 hi).2 hxQ
  have h₁ : (r - q) * t + q ≤ Fintype.card α := by
    rw [← hU, ← hQ, ← card_union_of_disjoint hUQ]
    exact card_le_univ _
  have hpos : 0 < (r - q) * t := Nat.mul_pos (Nat.sub_pos_of_lt hqr) ht
  have h₂ := card_le_univ (U ∪ M)
  have h₃ := card_union_add_card_inter U M
  have h₄ : (U ∩ M).card ≤ M.card := card_le_card inter_subset_right
  have h₅ : (U ∩ M).card = ∑ i, ((A i \ Q) ∩ M).card := by
    unfold U
    rw [biUnion_inter, card_biUnion]
    intro i _ j _ hij
    refine disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_inter.1 hx).1).2 ?_
    rw [← hAA i j hij]
    exact mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hx).1).1, (mem_sdiff.1 (mem_inter.1 hx').1).1⟩
  have h₆ (i) : (A i ∩ M).card = (Q ∩ M).card + ((A i \ Q) ∩ M).card := by
    rw [← card_union_of_disjoint, ← union_inter_distrib_right, union_sdiff_of_subset (hQA i)]
    exact disjoint_sdiff.mono inter_subset_left inter_subset_left
  rw [← Nat.cast_sum, sum_congr rfl fun i _ => h₆ i, sum_add_distrib, ← h₅, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff t k).2 hkt, zero_mul, zero_add, ne_eq, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

end TopComb
