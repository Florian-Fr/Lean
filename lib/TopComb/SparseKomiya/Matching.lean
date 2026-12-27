module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import TopComb.Combinatorics.Furedi
import PaperLib.Combinatorics.Hypergraph.FractionalRyser
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large matchings in families with constant load

A finite family of nonempty sets `E a ⊆ V` with weights `μ a ≥ 0` has load one if the weights of the
sets that contain `v` add up to `1`, for every `v ∈ V`. The weights form a perfect fractional
matching of the hypergraph of the sets `E a`, so Füredi's bounds give many pairwise disjoint sets.

* `exists_pairwiseDisjoint_of_ncard_le`: if the sets have at most `r` elements, then there are at
  least `|V| / (r² - r + 1)` pairwise disjoint sets.
* `exists_pairwiseDisjoint_of_bijOn`: if `V` is colored with `r ≥ 2` colors and every set
  contains exactly one point of every color, then there are at least `|V| / (r (r - 1))` pairwise
  disjoint sets.
* `exists_pairwise_forall_ne`: the second statement for tuples `T a ∈ [m]^d`, `d ≥ 2`. If weights
  `μ a ≥ 0` satisfy `∑ μ a = 1 / m`, the sum over the tuples with `T a t = j`, for all `t` and `j`,
  then there are at least `m / (d - 1)` tuples which differ pairwise in every coordinate.

These are the combinatorial parts of the proofs in Section 5 of D. McGinnis and S. Zerbib, *A sparse
colorful polytopal KKM theorem*, arXiv:2112.14421.
-/

@[expose] public section

open Hypergraph

namespace TopComb.SparseKomiya

variable {V κ : Type*} [Fintype V] [Fintype κ]

open scoped Classical in
/-- A family of load one gives a fractional matching of the hypergraph of its members, whose weight
is the sum of all weights, and matchings of this hypergraph give pairwise disjoint members of the
family. -/
private theorem exists_hypergraph {E : κ → Set V} {μ : κ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hload : ∀ v, ∑ a with v ∈ E a, μ a = 1) :
    ∃ (H : Hypergraph V) (w : Set V → ℝ) (M : Finset κ), E(H) = Set.range E ∧
      H.IsFracMatching' w ∧ H.fracMatchingWeight w = ∑ a, μ a ∧
      (M : Set κ).PairwiseDisjoint E ∧ H.matchingNum ≤ (M.card : ℕ∞) := by
  let H : Hypergraph V :=
    { vertexSet := Set.univ
      edgeSet := Set.range E
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  let w : Set V → ℝ := fun e => ∑ a with E a = e, μ a
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M : Finset κ => (M : Set κ).PairwiseDisjoint E) Finset.card
    ⟨∅, by simp⟩
  refine ⟨H, w, M, rfl, isFracMatching_iff'.2 ⟨fun e => Finset.sum_nonneg fun a _ => hμ a,
    fun e he => ?_, fun v => ?_⟩, ?_, (Finset.mem_filter.1 hM).2, ?_⟩
  · exact Finset.sum_eq_zero fun a ha => absurd ⟨a, (Finset.mem_filter.1 ha).2⟩ he
  · rw [← hload v, ← Finset.sum_fiberwise_of_maps_to (g := E)
      (t := (Set.toFinite (H.incEdges v)).toFinset) fun a ha =>
        (Set.Finite.mem_toFinset _).2 ⟨⟨a, rfl⟩, (Finset.mem_filter.1 ha).2⟩]
    refine (Finset.sum_congr rfl fun e he => ?_).le
    have hve : v ∈ e := ((Set.Finite.mem_toFinset _).1 he).2
    simp only [w, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
    exact ⟨fun h => ⟨h ▸ hve, h⟩, fun h => h.2⟩
  · rw [fracMatchingWeight_def]
    exact Finset.sum_fiberwise_of_maps_to
      (fun a _ => (Set.Finite.mem_toFinset _).2 (Set.mem_range_self a)) μ
  · rw [matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨N, hN, rfl⟩
    choose a ha using fun e : N => hN.1 e.2
    have hinj : Function.Injective a := fun e e' h => Subtype.ext <| by rw [← ha e, ← ha e', h]
    have hN' := hmax (Finset.univ.image a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hN'
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
      exact_mod_cast hN'
    · intro b hb c hc hbc
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      simp only [Function.onFun, ha]
      exact hN.2 e.2 e'.2 fun h => hbc (by rw [Subtype.ext h])

open scoped Classical in
/-- Double counting: if the sets of a family of load one have at most `r` elements, then `|V|` is
at most `r` times the sum of the weights. -/
private theorem card_le_mul_sum {E : κ → Set V} {μ : κ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hload : ∀ v, ∑ a with v ∈ E a, μ a = 1) {r : ℕ} (hr : ∀ a, (E a).ncard ≤ r) :
    (Fintype.card V : ℝ) ≤ r * ∑ a, μ a := by
  calc (Fintype.card V : ℝ) = ∑ v : V, ∑ a, if v ∈ E a then μ a else 0 := by
        simp_rw [← Finset.sum_filter, hload]
        simp
    _ = ∑ a, (E a).ncard * μ a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
        congr 3
        ext v
        simp
    _ ≤ ∑ a, r * μ a := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr a) (hμ a)
    _ = r * ∑ a, μ a := (Finset.mul_sum _ _ _).symm

open scoped Classical in
/-- **Large matchings in families of small sets.** Let `E a` be nonempty subsets of `V` with at
most `r ≥ 1` elements, with weights `μ a ≥ 0` of load one. Then at least `|V| / (r² - r + 1)` of the
sets `E a` are pairwise disjoint (Section 5 of arXiv:2112.14421, by Füredi's bound
`ν* ≤ (r - 1 + 1/r) ν`). -/
theorem exists_pairwiseDisjoint_of_ncard_le {E : κ → Set V} {μ : κ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hload : ∀ v, ∑ a with v ∈ E a, μ a = 1) {r : ℕ} (hr : 1 ≤ r) (hE : ∀ a, (E a).Nonempty)
    (hEr : ∀ a, (E a).ncard ≤ r) :
    ∃ M : Finset κ, (M : Set κ).PairwiseDisjoint E ∧
      (Fintype.card V : ℝ) / ((r : ℝ) ^ 2 - r + 1) ≤ M.card := by
  obtain ⟨H, w, M, hH, hw, hwμ, hM, hν⟩ := exists_hypergraph hμ hload
  have h1 := fracMatchingWeight_le_of_rank_le_of_matchingNum_le hr
    (H := H) (by rw [hasNonemptyEdges_def, hH]; rintro _ ⟨a, rfl⟩; exact hE a)
    (by rw [hH]; rintro _ ⟨a, rfl⟩; exact hEr a) hν hw
  have h2 := card_le_mul_sum hμ hload hEr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨M, hM, ?_⟩
  rw [div_le_iff₀ (by nlinarith)]
  calc (Fintype.card V : ℝ) ≤ r * (((r : ℝ) - 1 + 1 / r) * M.card) :=
        h2.trans (mul_le_mul_of_nonneg_left (hwμ ▸ h1) (by linarith))
    _ = M.card * ((r : ℝ) ^ 2 - r + 1) := by field_simp

open scoped Classical in
/-- **Large matchings in partite families.** Let `V` be colored with `r ≥ 2` colors, let every set
`E a` contain exactly one point of every color, and let the weights `μ a ≥ 0` have load one. Then at
least `|V| / (r (r - 1))` of the sets `E a` are pairwise disjoint (Section 5 of arXiv:2112.14421, by
Füredi's bound `ν* ≤ (r - 1) ν` for `r`-partite hypergraphs). -/
theorem exists_pairwiseDisjoint_of_bijOn {E : κ → Set V} {μ : κ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hload : ∀ v, ∑ a with v ∈ E a, μ a = 1) {r : ℕ} (hr : 2 ≤ r) {c : V → Fin r}
    (hE : ∀ a, Set.BijOn c (E a) Set.univ) :
    ∃ M : Finset κ, (M : Set κ).PairwiseDisjoint E ∧
      (Fintype.card V : ℝ) / (r * (r - 1)) ≤ M.card := by
  obtain ⟨H, w, M, hH, hw, hwμ, hM, hν⟩ := exists_hypergraph hμ hload
  have hcard : ∀ a, (E a).ncard ≤ r := fun a => by
    rw [← (hE a).injOn.ncard_image, (hE a).image_eq, Set.ncard_univ]
    simp
  have h1 := HasNonemptyEdges.fracMatchingWeight_le_of_injOn_edgeSet hr (H := H)
    (by
      rw [hasNonemptyEdges_def, hH]
      rintro _ ⟨a, rfl⟩
      obtain ⟨v, hv, -⟩ := (hE a).surjOn (Set.mem_univ ⟨0, by omega⟩)
      exact ⟨v, hv⟩) hν (c := c) (by rw [hH]; rintro _ ⟨a, rfl⟩; exact (hE a).injOn) hw
  have h2 := card_le_mul_sum hμ hload hcard
  have hr1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨M, hM, ?_⟩
  rw [div_le_iff₀ (by nlinarith)]
  rw [hwμ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1
  calc (Fintype.card V : ℝ) ≤ r * ((r - 1) * M.card) :=
        h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    _ = M.card * (r * (r - 1)) := by ring

/-- **Large matchings of tuples** (proofs of Theorems 1.8 (2) and 1.10 of arXiv:2112.14421). Let
`T a ∈ [m]^d`, `d ≥ 2`, be tuples with weights `μ a ≥ 0` such that for all `t` and `j` the weights
of the tuples with `T a t = j` add up to `1 / m`. Then at least `m / (d - 1)` of these tuples differ
pairwise in every coordinate. -/
theorem exists_pairwise_forall_ne {d m : ℕ} (hd : 2 ≤ d) {T : κ → Fin d → Fin m} {μ : κ → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hT : ∀ t j, ∑ a with T a t = j, μ a = 1 / m) :
    ∃ M : Finset κ, (M : Set κ).Pairwise (fun a b => ∀ t, T a t ≠ T b t) ∧
      (m : ℝ) / (d - 1) ≤ M.card := by
  classical
  obtain ⟨M, hM, hMc⟩ := exists_pairwiseDisjoint_of_bijOn (V := Fin d × Fin m)
    (E := fun a => {q | T a q.1 = q.2}) (μ := fun a => m * μ a)
    (fun a => mul_nonneg (Nat.cast_nonneg m) (hμ a)) (fun ⟨t, j⟩ => by
      have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
      rw [← Finset.mul_sum]
      simp only [Set.mem_ofPred_eq]
      rw [hT, mul_one_div_cancel hm]) hd (c := Prod.fst) fun a =>
        ⟨fun _ _ => Set.mem_univ _, fun q hq q' hq' h => Prod.ext h (by
          rw [← show T a q.1 = q.2 from hq, ← show T a q'.1 = q'.2 from hq', h]),
          fun t _ => ⟨(t, T a t), rfl, rfl⟩⟩
  refine ⟨M, fun a ha b hb hab t h => ?_, le_trans (le_of_eq ?_) hMc⟩
  · exact Set.disjoint_left.1 (hM ha hb hab) (show (t, T a t) ∈ _ from rfl) h.symm
  · have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      mul_div_mul_left _ _ this]

end TopComb.SparseKomiya
