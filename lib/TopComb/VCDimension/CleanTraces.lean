module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TopComb.VCDimension.CleanTracesDefs
public import TopComb.VCDimension.UnitDistanceGraph
import Mathlib.Analysis.SpecificLimits.Normed
import TopComb.Piercing.EpsilonNets

/-!
# Sampling and packing for partial Boolean classes

A finite family `R` of rows has a value `x i ω ∈ {0, 1}` for every test `ω ∈ Ω` and marks some
tests, `M i ω`. On a tuple of tests, `cleanTraces x M` is the set of the traces of the rows without
a mark on the tuple. The partial class has VC dimension at most `v` (`PartialVC x M v`) if no
`v + 1` tests have all patterns as such traces. The tests have a probability distribution `μ`; the
exceptional mass of a row is the probability of a marked test, and the distance of two rows is the
probability of a test where their values differ.

* `TopComb.VCDimension.card_cleanTraces_le`: the Sauer–Shelah lemma for partial classes, with the
  form `card_cleanTraces_le_pow`; conversely `partialVC_of_card_cleanTraces_lt`.
* `TopComb.VCDimension.mul_card_sub_le_sum_card_cleanTraces`: for `N` rows at pairwise distance at
  least `δ`, with total exceptional mass `e`, the expected number `E` of traces without marks on `l`
  independent tests satisfies `δ (N - l e) ≤ δ E + 2 v N / (l + 1) + 2 e`.
* `TopComb.VCDimension.half_card_le_sum_card_cleanTraces`: **Lemma 5.1** of the source: on
  `⌈16 (v + 1) / δ⌉` tests at least `N / 2` traces are expected, if `e ≤ δ N / (60 (v + 1))`.
* `TopComb.VCDimension.exists_card_le_mul_inv_pow`: at most `C₀ (1 + l) ^ k` traces without marks on
  any `l` tests give at most `C δ⁻ᵏ` rows; `exists_card_le_mul_div_pow` is the form for the uniform
  distribution on a finite set.

For the second statement, `l + 1` tests are drawn. The rows without marks on `l` of them that have
the same trace there are split by the last test, on average into two parts the smaller of which has
at least `δ / 2` times the number of these rows, less one. The numbers of rows of the two parts are
weights of the endpoints of an edge of the unit distance graph of the traces on all `l + 1` tests,
and `sum_sum_min_erase_le` bounds the sum of these edge weights over all choices of the last test.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Lemma 5.1. The proof there uses the one-inclusion predictor of N. Alon,
S. Hanneke, R. Holzman and S. Moran.
-/

@[expose] public section

open Finset

namespace TopComb.VCDimension

variable {R Ω : Type} [Fintype R] {x : R → Ω → Bool} {M : R → Ω → Prop} {v l : ℕ}

/-! ### The Sauer–Shelah lemma -/

open Classical in
theorem mem_cleanTraces {ω : Fin l → Ω} {t : Fin l → Bool} :
    t ∈ cleanTraces x M ω ↔ ∃ i, (∀ j, ¬ M i (ω j)) ∧ (fun j => x i (ω j)) = t := by
  simp [cleanTraces]

/-- The sets of tests with value `1`, for the traces of the rows without marks. -/
private noncomputable def traceSets (x : R → Ω → Bool) (M : R → Ω → Prop) (ω : Fin l → Ω) :
    Finset (Finset (Fin l)) :=
  (cleanTraces x M ω).image fun t => ({j | t j = true} : Finset (Fin l))

private theorem setOf_injective : Function.Injective
    fun t : Fin l → Bool => ({j | t j = true} : Finset (Fin l)) := fun t t' h => by
  ext j
  have := congrArg (j ∈ ·) h
  rw [Bool.eq_iff_iff]
  simpa using this

private theorem card_traceSets (ω : Fin l → Ω) : #(traceSets x M ω) = #(cleanTraces x M ω) :=
  card_image_of_injective _ setOf_injective

private theorem mem_traceSets {ω : Fin l → Ω} {S : Finset (Fin l)} :
    S ∈ traceSets x M ω ↔ ∃ i, (∀ j, ¬ M i (ω j)) ∧ ∀ j, x i (ω j) = true ↔ j ∈ S := by
  simp only [traceSets, mem_image, mem_cleanTraces]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, fun j => by simp⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by ext j; simp [h]⟩

private theorem vcDim_traceSets_le (hv : PartialVC x M v) (ω : Fin l → Ω) :
    (traceSets x M ω).vcDim ≤ v := by
  refine Finset.sup_le fun S hS => ?_
  by_contra hSv
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hSv))
  have hT' := (mem_shatterer.1 hS).mono_right hTS
  let e := T.orderEmbOfFin hT
  refine hv (ω ∘ e) (eq_univ_iff_forall.2 fun t => ?_)
  obtain ⟨U, hU, hTU⟩ := hT' (t := {j ∈ T | ∃ k, e k = j ∧ t k = true}) (filter_subset _ _)
  obtain ⟨i, hi, hiU⟩ := mem_traceSets.1 hU
  refine mem_cleanTraces.2 ⟨i, fun j => hi _, funext fun k => ?_⟩
  have h1 : e k ∈ U ↔ t k = true := by
    have h2 : e k ∈ T := orderEmbOfFin_mem T hT k
    have h3 := congrArg (e k ∈ ·) hTU
    simp only [mem_inter, h2, true_and, mem_filter, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_left, eq_iff_iff] at h3
    exact h3
  rw [Function.comp_apply, Bool.eq_iff_iff, hiU, h1]

/-- **The Sauer–Shelah lemma for partial classes.** If no `v + 1` tests are shattered by the rows
without marks, then these rows have at most `∑_{i ≤ v} C(l, i)` traces on `l` tests. -/
theorem card_cleanTraces_le (hv : PartialVC x M v) (ω : Fin l → Ω) :
    #(cleanTraces x M ω) ≤ ∑ i ∈ range (v + 1), l.choose i := by
  rw [← card_traceSets]
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  rw [Fintype.card_fin, ← Nat.range_succ_eq_Iic]
  exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ (vcDim_traceSets_le hv ω)))

/-- If no `v + 1` tests are shattered by the rows without marks, then these rows have at most
`(l + 1) ^ v` traces on `l` tests. -/
theorem card_cleanTraces_le_pow (hv : PartialVC x M v) (ω : Fin l → Ω) :
    #(cleanTraces x M ω) ≤ (l + 1) ^ v := by
  refine (card_cleanTraces_le hv ω).trans ?_
  rw [Nat.range_succ_eq_Iic]
  exact TopComb.Piercing.sum_choose_le_pow l v

/-- Fewer than `2 ^ (v + 1)` traces on any `v + 1` tests: no `v + 1` tests are shattered. -/
theorem partialVC_of_card_cleanTraces_lt
    (h : ∀ ω : Fin (v + 1) → Ω, #(cleanTraces x M ω) < 2 ^ (v + 1)) : PartialVC x M v := by
  intro ω hω
  have := h ω
  rw [hω, card_univ] at this
  simp at this

/-! ### Edge weights of the traces on one more test -/

open Classical in
/-- The weight of the edges in the direction of the test `a`: for every trace `t` on the tests `ω`,
the smaller of the numbers of the rows without marks on `ω` and `a`, with trace `t` on `ω`, and with
value `1` or `0` at `a`. -/
private noncomputable def edgeWeight (x : R → Ω → Bool) (M : R → Ω → Prop) (ω : Fin l → Ω)
    (a : Ω) : ℕ :=
  ∑ t : Fin l → Bool,
    min #{i | (∀ j, ¬ M i (ω j) ∧ x i (ω j) = t j) ∧ ¬ M i a ∧ x i a = true}
      #{i | (∀ j, ¬ M i (ω j) ∧ x i (ω j) = t j) ∧ ¬ M i a ∧ x i a = false}

open Classical in
/-- The total weight of the edges of the unit distance graph of the traces on `l + 1` tests. -/
private theorem sum_edgeWeight_le (hv : PartialVC x M v) (ω : Fin (l + 1) → Ω) :
    ∑ j, edgeWeight x M (j.removeNth ω) (ω j) ≤ v * Fintype.card R := by
  -- the weight of a set of tests is the number of rows without marks with this trace
  set w : Finset (Fin (l + 1)) → ℕ :=
    fun S => #{i | ∀ j, ¬ M i (ω j) ∧ (x i (ω j) = true ↔ j ∈ S)} with hw
  have hw0 : ∀ S, w S ≠ 0 → S ∈ traceSets x M ω := fun S hS => by
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hS)
    have hi := (mem_filter.1 hi).2
    exact mem_traceSets.2 ⟨i, fun j => (hi j).1, fun j => (hi j).2⟩
  have hsum : ∑ S ∈ traceSets x M ω, w S ≤ Fintype.card R := by
    rw [← card_biUnion]
    · exact card_le_univ _
    · intro S _ S' _ hSS'
      refine disjoint_left.2 fun i hi hi' => hSS' ?_
      ext j
      rw [← ((mem_filter.1 hi).2 j).2, ((mem_filter.1 hi').2 j).2]
  refine le_trans ?_ ((sum_sum_min_erase_le (vcDim_traceSets_le hv ω) w).trans
    (Nat.mul_le_mul_left v hsum))
  -- the sets with an element `j` correspond to the traces on the other tests
  let ins : Fin (l + 1) → Bool → (Fin l → Bool) → Finset (Fin (l + 1)) :=
    fun j b t => {k | (j.insertNth b t : Fin (l + 1) → Bool) k = true}
  have hins : ∀ j b t, #{i | (∀ k, ¬ M i (j.removeNth ω k) ∧ x i (j.removeNth ω k) = t k) ∧
      ¬ M i (ω j) ∧ x i (ω j) = b} = w (ins j b t) := fun j b t => by
    refine congrArg card (filter_congr fun i _ => ?_)
    rw [Fin.forall_iff_succAbove j]
    simp [ins, Fin.removeNth, and_comm]
  have herase : ∀ j t, (ins j true t).erase j = ins j false t := fun j t => by
    ext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩ <;> simp [ins]
  have hinj : ∀ j, Function.Injective (ins j true) := fun j t t' h => by
    have := setOf_injective h
    exact Fin.insertNth_right_injective (α := fun _ => Bool) (x := true) this
  have h1 : ∑ S ∈ traceSets x M ω, ∑ a ∈ S with S.erase a ∈ traceSets x M ω,
      min (w S) (w (S.erase a)) = ∑ j, ∑ S ∈ traceSets x M ω with
        j ∈ S ∧ S.erase j ∈ traceSets x M ω, min (w S) (w (S.erase j)) := by
    refine sum_comm' fun S a => ?_
    simp only [mem_filter, mem_univ]
    tauto
  rw [h1]
  refine sum_le_sum fun j _ => ?_
  rw [edgeWeight]
  simp_rw [hins]
  rw [← sum_filter_of_ne (p := fun t => ins j true t ∈ traceSets x M ω ∧
    ins j false t ∈ traceSets x M ω) fun t _ ht =>
      ⟨hw0 _ fun h => ht (by simp [h]), hw0 _ fun h => ht (by simp [h])⟩]
  refine sum_le_sum_of_injOn (ins j true) ((hinj j).injOn) (image_subset_iff.2 fun t ht => ?_)
    (fun t _ => by rw [herase]) fun _ _ _ => Nat.zero_le _
  have ht := (mem_filter.1 ht).2
  exact mem_filter.2 ⟨ht.1, by simp [ins], by rw [herase]; exact ht.2⟩

variable [Fintype Ω] {μ : Ω → ℝ} {δ : ℝ}

open Classical in
omit [Fintype R] in
/-- Rows with pairwise distance at least `δ` are split by a random test: the expected size of the
smaller part, counted without the rows with a mark, is at least `δ (n - 1) / 2` less the expected
number of marks. -/
private theorem mul_card_le_add_sum_min (hμ : ∀ ω, 0 ≤ μ ω)
    (hsep : ∀ i j, i ≠ j → δ ≤ ∑ ω with x i ω ≠ x j ω, μ ω) (F : Finset R) (hF : F.Nonempty) :
    δ * #F ≤ δ + 2 * ∑ a, μ a * (min #{i ∈ F | ¬ M i a ∧ x i a = true}
      #{i ∈ F | ¬ M i a ∧ x i a = false} + #{i ∈ F | M i a} : ℕ) := by
  have hF0 : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  -- count the pairs of rows that differ at the test `a`
  have h1 : (#F.offDiag : ℝ) * δ ≤ ∑ a, μ a * #{e ∈ F.offDiag | x e.1 a ≠ x e.2 a} := by
    calc (#F.offDiag : ℝ) * δ = ∑ e ∈ F.offDiag, δ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ F.offDiag, ∑ a with x e.1 a ≠ x e.2 a, μ a :=
          sum_le_sum fun e he => hsep _ _ (mem_offDiag.1 he).2.2
      _ = _ := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∀ a, #{e ∈ F.offDiag | x e.1 a ≠ x e.2 a} ≤ #F * (2 *
      (min #{i ∈ F | ¬ M i a ∧ x i a = true} #{i ∈ F | ¬ M i a ∧ x i a = false} +
        #{i ∈ F | M i a})) := fun a => by
    set b := #{i ∈ F | x i a = true} with hb
    set c := #{i ∈ F | x i a = false} with hc
    set m := #{i ∈ F | M i a} with hm
    have h3 : ({e ∈ F.offDiag | x e.1 a ≠ x e.2 a} : Finset _) ⊆
        {i ∈ F | x i a = true} ×ˢ {i ∈ F | x i a = false} ∪
          {i ∈ F | x i a = false} ×ˢ {i ∈ F | x i a = true} := fun e he => by
      simp only [mem_filter, mem_offDiag, mem_union, mem_product] at he ⊢
      rcases h5 : x e.1 a <;> rcases h6 : x e.2 a <;> simp_all
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    rw [card_product, card_product, ← hb, ← hc] at h4
    have hbF : b ≤ #F := card_filter_le _ _
    have hcF : c ≤ #F := card_filter_le _ _
    have hpart : ∀ β : Bool, #{i ∈ F | x i a = β} ≤ #{i ∈ F | ¬ M i a ∧ x i a = β} + m :=
      fun β => by
        refine le_trans (card_le_card fun i hi => ?_) (card_union_le _ _)
        simp only [mem_union, mem_filter] at hi ⊢
        tauto
    have hb' := hpart true
    have hc' := hpart false
    rw [← hb] at hb'
    rw [← hc] at hc'
    have h5 : min b c ≤ min #{i ∈ F | ¬ M i a ∧ x i a = true}
        #{i ∈ F | ¬ M i a ∧ x i a = false} + m := by omega
    refine h4.trans (le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h5)))
    rcases min_cases b c with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  have h3 : ((#F : ℝ) * #F - #F) * δ ≤ ∑ a, μ a * (#F * (2 *
      (min #{i ∈ F | ¬ M i a ∧ x i a = true} #{i ∈ F | ¬ M i a ∧ x i a = false} +
        #{i ∈ F | M i a} : ℕ))) := by
    have h4 : (#F.offDiag : ℝ) = #F * #F - #F := by
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    rw [← h4]
    refine h1.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hμ a))
    exact_mod_cast h2 a
  have h4 : ∀ f : Ω → ℝ, ∑ a, μ a * (#F * (2 * f a)) = #F * (2 * ∑ a, μ a * f a) := fun f => by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [h4] at h3
  refine le_of_mul_le_mul_left ?_ hF0
  linarith

open Classical in
/-- For fixed tests `ω`, the expected weight of the edges in the direction of a random test is
large, unless there are many traces on `ω`. -/
private theorem mul_card_le_add_sum_edgeWeight (hμ : ∀ ω, 0 ≤ μ ω)
    (hsep : ∀ i j, i ≠ j → δ ≤ ∑ ω with x i ω ≠ x j ω, μ ω) (ω : Fin l → Ω) :
    δ * #{i | ∀ j, ¬ M i (ω j)} ≤ δ * #(cleanTraces x M ω) +
      2 * (∑ a, μ a * edgeWeight x M ω a + ∑ a, μ a * #{i | M i a}) := by
  set F : (Fin l → Bool) → Finset R := fun t => {i | ∀ j, ¬ M i (ω j) ∧ x i (ω j) = t j} with hF
  have hdisj : ∀ T : Finset (Fin l → Bool), (T : Set (Fin l → Bool)).PairwiseDisjoint F :=
    fun T t _ t' _ htt' => disjoint_left.2 fun i hi hi' => htt' (funext fun j => by
      rw [← ((mem_filter.1 hi).2 j).2, ((mem_filter.1 hi').2 j).2])
  have h1 : #{i | ∀ j, ¬ M i (ω j)} = ∑ t ∈ cleanTraces x M ω, #(F t) := by
    rw [← card_biUnion (hdisj _)]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hF, mem_cleanTraces]
    exact ⟨fun h => ⟨_, ⟨i, h, rfl⟩, fun j => ⟨h j, rfl⟩⟩, fun ⟨_, _, h⟩ j => (h j).1⟩
  have h2 := sum_le_sum fun t (ht : t ∈ cleanTraces x M ω) =>
    mul_card_le_add_sum_min (M := M) hμ hsep (F t) (by
      obtain ⟨i, hi, rfl⟩ := mem_cleanTraces.1 ht
      exact ⟨i, mem_filter.2 ⟨mem_univ _, fun j => ⟨hi j, rfl⟩⟩⟩)
  rw [← mul_sum, ← Nat.cast_sum, ← h1, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    sum_comm, mul_comm _ δ] at h2
  refine h2.trans ?_
  rw [← sum_add_distrib]
  gcongr with a _
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hμ a)
  norm_cast
  rw [sum_add_distrib]
  refine Nat.add_le_add ?_ ?_
  · rw [edgeWeight]
    refine (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (le_of_eq ?_)
    simp_rw [hF, filter_filter]
  · rw [← card_biUnion fun t ht t' ht' h => (hdisj _ ht ht' h).mono (filter_subset _ _)
      (filter_subset _ _)]
    refine card_le_card fun i hi => ?_
    obtain ⟨t, -, hi⟩ := mem_biUnion.1 hi
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩

/-! ### Independent tests -/

private theorem sum_prod_eq_one (hμ1 : ∑ ω, μ ω = 1) (l : ℕ) :
    ∑ ω : Fin l → Ω, ∏ j, μ (ω j) = 1 := by
  rw [← Fintype.sum_pow, hμ1, one_pow]

open Classical in
/-- The expected number of rows without marks on `l` independent tests. -/
private theorem card_sub_le_sum_card_unmarked (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (l : ℕ) :
    (Fintype.card R : ℝ) - l * ∑ i, ∑ ω with M i ω, μ ω ≤
      ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * #{i | ∀ j, ¬ M i (ω j)} := by
  have h1 : ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (#{i | ∀ j, ¬ M i (ω j)} : ℝ) =
      ∑ i, (1 - ∑ ω with M i ω, μ ω) ^ l := by
    simp_rw [card_filter, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have h2 : 1 - ∑ ω with M i ω, μ ω = ∑ ω, if M i ω then 0 else μ ω := by
      rw [← hμ1, sum_filter, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by split_ifs <;> simp
    rw [h2, Fintype.sum_pow]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : ∀ j, ¬ M i (ω j)
    · rw [ite_eq_left h, Nat.cast_one, mul_one]
      exact prod_congr rfl fun j _ => (ite_eq_right (h j)).symm
    · rw [ite_eq_right h, Nat.cast_zero, mul_zero]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (prod_eq_zero (f := fun j => if M i (ω j) then 0 else μ (ω j)) (mem_univ j)
        (ite_eq_left hj)).symm
  rw [h1, mul_sum, ← card_univ, ← nsmul_one, ← sum_const, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h2 : ∑ ω with M i ω, μ ω ≤ 1 :=
    hμ1 ▸ sum_le_univ_sum_of_nonneg hμ
  have h3 := one_add_mul_le_pow (a := -∑ ω with M i ω, μ ω) (by linarith) l
  rw [← sub_eq_add_neg] at h3
  linarith

/-- The expected weight of the edges in the direction of the last of `l + 1` tests: by symmetry each
of the tests can be the last one. -/
private theorem mul_sum_edgeWeight_le (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hv : PartialVC x M v) (l : ℕ) :
    (l + 1 : ℝ) * ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * ∑ a, μ a * edgeWeight x M ω a ≤
      v * Fintype.card R := by
  have h1 : ∀ j : Fin (l + 1), ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * ∑ a, μ a * edgeWeight x M ω a =
      ∑ ω : Fin (l + 1) → Ω, (∏ k, μ (ω k)) * edgeWeight x M (j.removeNth ω) (ω j) := fun j => by
    rw [← (Fin.insertNthEquiv (fun _ => Ω) j).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.insertNthEquiv_apply, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    rw [Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  calc (l + 1 : ℝ) * ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * ∑ a, μ a * edgeWeight x M ω a
      = ∑ j : Fin (l + 1), ∑ ω : Fin (l + 1) → Ω,
          (∏ k, μ (ω k)) * edgeWeight x M (j.removeNth ω) (ω j) := by
        rw [← sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    _ = ∑ ω : Fin (l + 1) → Ω, (∏ k, μ (ω k)) *
          (∑ j, edgeWeight x M (j.removeNth ω) (ω j) : ℕ) := by
        rw [sum_comm]
        exact sum_congr rfl fun ω _ => by rw [Nat.cast_sum, mul_sum]
    _ ≤ ∑ ω : Fin (l + 1) → Ω, (∏ k, μ (ω k)) * (v * Fintype.card R) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast sum_edgeWeight_le hv ω) (prod_nonneg fun k _ => hμ _)
    _ = v * Fintype.card R := by rw [← sum_mul, sum_prod_eq_one hμ1, one_mul]

open Classical in
/-- **Sampling for a partial class**, for any number `l` of tests. Let `N` rows have pairwise
distance at least `δ` and total exceptional mass `e`, and let the partial class have VC dimension at
most `v`. Then the expected number `E` of traces without marks on `l` independent tests satisfies
`δ (N - l e) ≤ δ E + 2 v N / (l + 1) + 2 e`. -/
theorem mul_card_sub_le_sum_card_cleanTraces (hv : PartialVC x M v) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (hδ : 0 ≤ δ) (hsep : ∀ i j, i ≠ j → δ ≤ ∑ ω with x i ω ≠ x j ω, μ ω)
    (l : ℕ) :
    δ * (Fintype.card R - l * ∑ i, ∑ ω with M i ω, μ ω) ≤
      δ * ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * #(cleanTraces x M ω) +
        2 * (v * Fintype.card R / (l + 1)) + 2 * ∑ i, ∑ ω with M i ω, μ ω := by
  have h1 := mul_le_mul_of_nonneg_left
    (card_sub_le_sum_card_unmarked (R := R) (M := M) hμ hμ1 l) hδ
  have h2 : ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (∑ a, μ a * edgeWeight x M ω a) ≤
      v * Fintype.card R / (l + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_sum_edgeWeight_le hμ hμ1 hv l
  have h3 : ∑ a, μ a * (#{i | M i a} : ℝ) = ∑ i, ∑ ω with M i ω, μ ω := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h4 := sum_le_sum fun (ω : Fin l → Ω) (_ : ω ∈ univ) => mul_le_mul_of_nonneg_left
    (mul_card_le_add_sum_edgeWeight (M := M) hμ hsep ω)
    (prod_nonneg (s := univ) fun j _ => hμ (ω j))
  have h5 : ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (δ * #(cleanTraces x M ω) +
      2 * (∑ a, μ a * edgeWeight x M ω a + ∑ a, μ a * #{i | M i a})) =
        δ * ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * #(cleanTraces x M ω) +
          2 * ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (∑ a, μ a * edgeWeight x M ω a) +
            2 * ∑ i, ∑ ω with M i ω, μ ω := by
    rw [h3]
    set e := ∑ i, ∑ ω with M i ω, μ ω
    have h6 : ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * e = e := by
      rw [← sum_mul, sum_prod_eq_one hμ1, one_mul]
    nth_rw 2 [← h6]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [← mul_sum]
    ring
  rw [h5] at h4
  have h6 : ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (δ * #{i | ∀ j, ¬ M i (ω j)}) =
      δ * ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * #{i | ∀ j, ¬ M i (ω j)} := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [h6] at h4
  linarith

open Classical in
/-- **Lemma 5.1 of arXiv:2612.30206**, with an explicit constant. Let `N` rows have pairwise
distance at least `δ`, `0 < δ ≤ 1`, let the partial class have VC dimension at most `v`, and let the
mean exceptional mass be at most `δ / (60 (v + 1))`. Then on `⌈16 (v + 1) / δ⌉` independent tests
the expected number of distinct traces without marks is at least `N / 2`. -/
theorem half_card_le_sum_card_cleanTraces (hv : PartialVC x M v) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → δ ≤ ∑ ω with x i ω ≠ x j ω, μ ω)
    (hM : ∑ i, ∑ ω with M i ω, μ ω ≤ δ / (60 * (v + 1)) * Fintype.card R) :
    (Fintype.card R : ℝ) / 2 ≤ ∑ ω : Fin ⌈16 * (v + 1) / δ⌉₊ → Ω,
      (∏ j, μ (ω j)) * #(cleanTraces x M ω) := by
  have h1 := mul_card_sub_le_sum_card_cleanTraces hv hμ hμ1 hδ.le hsep ⌈16 * (v + 1) / δ⌉₊
  have h2 := Nat.le_ceil (16 * (v + 1) / δ)
  have h3 := Nat.ceil_lt_add_one (a := 16 * (v + 1) / δ) (by positivity)
  set l := ⌈16 * (v + 1) / δ⌉₊
  set e := ∑ i, ∑ ω with M i ω, μ ω
  set E := ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (#(cleanTraces x M ω) : ℝ)
  set N : ℝ := (Fintype.card R : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have he : 0 ≤ e := sum_nonneg fun i _ => sum_nonneg fun ω _ => hμ ω
  have he1 : e * (60 * (v + 1)) ≤ δ * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hM
    exact hM
  -- `l e ≤ 17 N / 60`
  have h4 : l * e ≤ 17 / 60 * N := by
    have h5 : l * δ ≤ 17 * (v + 1) := by
      have : (16 * (v + 1) / δ + 1) * δ = 16 * (v + 1) + δ := by field_simp
      nlinarith
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 60 * (v + 1) * δ)
    calc 60 * (v + 1) * δ * (l * e) = (l * δ) * (e * (60 * (v + 1))) := by ring
      _ ≤ (17 * (v + 1)) * (δ * N) := mul_le_mul h5 he1 (by positivity) (by positivity)
      _ = 60 * (v + 1) * δ * (17 / 60 * N) := by ring
  -- `2 v N / (l + 1) ≤ δ N / 8`
  have h5 : v * N / (l + 1) ≤ δ * N / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hδ] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 hN]
  have h6 : e ≤ δ * N / 60 := by nlinarith
  refine le_of_mul_le_mul_left ?_ hδ
  nlinarith [mul_le_mul_of_nonneg_left h4 hδ.le]

/-! ### Packing -/

/-- A polynomial bound for the number of traces bounds the VC dimension. -/
theorem exists_partialVC (C₀ : ℝ) (k : ℕ) : ∃ v : ℕ, ∀ (R Ω : Type) [Fintype R]
    (x : R → Ω → Bool) (M : R → Ω → Prop),
    (∀ (l : ℕ) (ω : Fin l → Ω), (#(cleanTraces x M ω) : ℝ) ≤ C₀ * (1 + l) ^ k) →
      PartialVC x M v := by
  have h1 : Filter.Tendsto (fun n : ℕ => C₀ * 2 * ((n : ℝ) ^ k * (1 / 2) ^ n)) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := (1 / 2 : ℝ))
      (by rw [abs_of_pos] <;> norm_num)).const_mul (C₀ * 2)
  obtain ⟨n, hn, hn1⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and
    (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn1
  refine ⟨v, fun R Ω _ x M h => partialVC_of_card_cleanTraces_lt fun ω => ?_⟩
  have h2 := h _ ω
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)] at hn
  have h3 : (1 + ((v + 1 : ℕ) : ℝ)) = ((2 + v : ℕ) : ℝ) := by push_cast; ring
  rw [h3] at h2
  have h4 : (2 : ℝ) ^ (2 + v) = 2 * 2 ^ (v + 1) := by ring
  have h5 : (#(cleanTraces x M ω) : ℝ) < 2 ^ (v + 1) := by linarith
  exact_mod_cast h5

open Classical in
/-- **A bound for the traces implies a packing bound.** For `C₀` and `k` there are constants `C` and
`c > 0` such that: if the rows without marks have at most `C₀ (1 + l) ^ k` traces on any `l` tests,
if the rows have pairwise distance at least `δ`, `0 < δ ≤ 1`, and mean exceptional mass at most
`c δ`, then there are at most `C / δ ^ k` rows. -/
theorem exists_card_le_mul_inv_pow (C₀ : ℝ) (k : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (R Ω : Type) [Fintype R] [Fintype Ω] (x : R → Ω → Bool) (M : R → Ω → Prop) (μ : Ω → ℝ)
      (δ : ℝ), (∀ (l : ℕ) (ω : Fin l → Ω), (#(cleanTraces x M ω) : ℝ) ≤ C₀ * (1 + l) ^ k) →
      (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 → 0 < δ → δ ≤ 1 →
      (∀ i j, i ≠ j → δ ≤ ∑ ω with x i ω ≠ x j ω, μ ω) →
      ∑ i, ∑ ω with M i ω, μ ω ≤ c * δ * Fintype.card R →
      (Fintype.card R : ℝ) ≤ C * (1 / δ) ^ k := by
  obtain ⟨v, hv⟩ := exists_partialVC C₀ k
  refine ⟨2 * (|C₀| + 1) * (18 * (v + 1)) ^ k, 1 / (60 * (v + 1)), by positivity, by positivity,
    fun R Ω _ _ x M μ δ h hμ hμ1 hδ hδ1 hsep hM => ?_⟩
  have h1 := half_card_le_sum_card_cleanTraces (hv R Ω x M h) hμ hμ1 hδ hδ1 hsep
    (hM.trans_eq (by ring))
  have h3 := Nat.ceil_lt_add_one (a := 16 * (v + 1) / δ) (by positivity)
  set l := ⌈16 * (v + 1) / δ⌉₊
  have h4 : (1 + l : ℝ) ≤ 18 * (v + 1) * (1 / δ) := by
    have h5 : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
    have h6 : 16 * (v + 1) / δ = 16 * (v + 1) * (1 / δ) := by ring
    have h7 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    rw [h6] at h3
    nlinarith
  have h5 : ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * (#(cleanTraces x M ω) : ℝ) ≤
      (|C₀| + 1) * (18 * (v + 1) * (1 / δ)) ^ k := by
    calc _ ≤ ∑ ω : Fin l → Ω, (∏ j, μ (ω j)) * ((|C₀| + 1) * (18 * (v + 1) * (1 / δ)) ^ k) := by
          refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((h l ω).trans ?_)
            (prod_nonneg fun j _ => hμ _)
          exact mul_le_mul ((le_abs_self C₀).trans (by linarith))
            (pow_le_pow_left₀ (by positivity) h4 k) (by positivity) (by positivity)
      _ = _ := by rw [← sum_mul, sum_prod_eq_one hμ1, one_mul]
  rw [mul_pow] at h5
  linarith

open Classical in
/-- **A bound for the traces implies a packing bound**, for the uniform distribution on a finite set
`U`. If the rows without marks have at most `C₀ (1 + l) ^ k` traces on any `l` points, if the rows
differ pairwise in at least `h` points of `U`, `1 ≤ h ≤ |U|`, and have at most `c h` marks in `U`,
then there are at most `C (|U| / h) ^ k` rows. -/
theorem exists_card_le_mul_div_pow (C₀ : ℝ) (k : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (R S : Type) [Fintype R] (x : R → S → Bool) (M : R → S → Prop) (U : Finset S) (h : ℕ),
      (∀ (l : ℕ) (ω : Fin l → S), (#(cleanTraces x M ω) : ℝ) ≤ C₀ * (1 + l) ^ k) →
      1 ≤ h → h ≤ #U → (∀ i j, i ≠ j → h ≤ #{s ∈ U | x i s ≠ x j s}) →
      (∀ i, (#{s ∈ U | M i s} : ℝ) ≤ c * h) →
      (Fintype.card R : ℝ) ≤ C * ((#U : ℝ) / h) ^ k := by
  obtain ⟨C, c, hC, hc, key⟩ := exists_card_le_mul_inv_pow C₀ k
  refine ⟨C, c, hC, hc, fun R S _ x M U h htr hh hhU hsep hM => ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hh.trans hhU
  -- the tests are the points of `U`
  have hsum : ∀ (p : S → Prop) [DecidablePred p],
      ∑ s : U with p s.1, (1 / #U : ℝ) = #{s ∈ U | p s} / #U := fun p _ => by
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    congr 2
    rw [← card_map (Function.Embedding.subtype (· ∈ U))]
    congr 1
    ext s
    simp [and_comm]
  have h1 := key R U (fun i s => x i s) (fun i s => M i s) (fun _ => 1 / #U) (h / #U)
    (fun l ω => (htr l fun j => ω j)) (fun _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; field_simp)
    (by positivity) ((div_le_one hU0).2 (by exact_mod_cast hhU))
    (fun i j hij => by
      rw [hsum fun s => x i s ≠ x j s]
      gcongr
      exact_mod_cast hsep i j hij)
    (by
      calc ∑ i, ∑ s : U with M i s.1, (1 / #U : ℝ) ≤ ∑ _i : R, c * (h / #U) :=
            sum_le_sum fun i _ => by
              rw [hsum fun s => M i s, ← mul_div_assoc]
              gcongr
              exact hM i
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm])
  rwa [one_div_div] at h1

end TopComb.VCDimension
