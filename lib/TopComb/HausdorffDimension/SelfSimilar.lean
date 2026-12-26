module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.Isometry.Group
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The dimension of self-similar spaces

A compact space `X` is split into the disjoint images of finitely many maps `φ i : X → X` that
multiply all distances by constants `c i > 0`. Then the Hausdorff dimension `d` of `X` satisfies
Moran's equation `∑ i, c i ^ d = 1`.

* `IsSplitting φ c`: the assumption on the maps.
* `isometry_of_edist_le`: a map of a compact space to itself that does not decrease distances is a
  surjective isometry.
* `IsSplitting.hausdorffMeasure_pos`, `IsSplitting.hausdorffMeasure_lt_top`: if there are at least
  two maps and `∑ i, c i ^ s = 1`, then the `s`-dimensional Hausdorff measure of `X` is positive and
  finite.
* `IsSplitting.sum_rpow_dimH`: Moran's equation; `IsSplitting.dimH_lt_top`: the dimension is finite
  if there are at least two maps.

The distances are in `[0, ∞]`. The lower bound for the measure is proved with coverings. The pieces
have distances at least `δ > 0` from each other. A finite covering of `X` contains a set of diameter
at least `δ`, or each of its sets lies in one piece; in the second case the coverings of the pieces
give coverings of `X` with fewer sets, and one of them has at most the same weight.
-/

@[expose] public section

open Set Filter MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace TopComb.HausdorffDimension

/-! ### Expanding maps -/

/-- A map of a compact space to itself that does not decrease distances is a surjective isometry. -/
theorem isometry_of_edist_le {X : Type*} [EMetricSpace X] [CompactSpace X] {f : X → X}
    (hf : ∀ x y, edist x y ≤ edist (f x) (f y)) : Isometry f ∧ Function.Surjective f := by
  have hit (n : ℕ) (x y : X) : edist x y ≤ edist (f^[n] x) (f^[n] y) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.trans (hf _ _)
  have hiso : Isometry f := fun x y => by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (hf x y)
    have hε2 : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := by exact_mod_cast half_pos hε
    obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq fun n => (f^[n] x, f^[n] y)
    obtain ⟨n₀, hn₀⟩ := EMetric.cauchySeq_iff.1 ha.cauchySeq _ hε2
    have h1 := hn₀ n₀ le_rfl (n₀ + 1) n₀.le_succ
    have h0 : φ n₀ < φ (n₀ + 1) := hφ n₀.lt_succ_self
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h0
    have hk : φ (n₀ + 1) = φ n₀ + (j + 1) := by omega
    have key (z : X) (h : edist (f^[φ n₀] z) (f^[φ (n₀ + 1)] z) < (ε / 2 : ℝ≥0)) :
        edist z (f^[j + 1] z) ≤ (ε / 2 : ℝ≥0) := by
      rw [hk, Function.iterate_add_apply] at h
      exact (hit _ _ _).trans h.le
    rw [Prod.edist_eq, max_lt_iff] at h1
    calc edist (f x) (f y) ≤ edist (f^[j + 1] x) (f^[j + 1] y) := by
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact hit j _ _
      _ ≤ edist (f^[j + 1] x) x + edist x y + edist y (f^[j + 1] y) := edist_triangle4 _ _ _ _
      _ ≤ (ε / 2 : ℝ≥0) + edist x y + (ε / 2 : ℝ≥0) := by
          rw [edist_comm _ x]
          exact add_le_add (add_le_add (key x h1.1) le_rfl) (key y h1.2)
      _ = edist x y + ε := by
          rw [add_comm _ (edist x y), add_assoc, ← ENNReal.coe_add, add_halves]
  exact ⟨hiso, Isometry.surjective_of_compactSpace hiso⟩

/-! ### Splittings -/

/-- The space `X` is the disjoint union of the images of the maps `φ i : X → X`, and `φ i`
multiplies the distances by `c i > 0`. -/
structure IsSplitting {X ι : Type*} [EMetricSpace X] (φ : ι → X → X) (c : ι → ℝ≥0) : Prop where
  pos : ∀ i, 0 < c i
  edist_map : ∀ i x y, edist (φ i x) (φ i y) = c i * edist x y
  disjoint : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))
  cover : ⋃ i, range (φ i) = univ

/-- The composition of the maps `φ (w 0), …, φ (w (k - 1))` for a word `w` of length `k`. -/
def wordMap {X ι : Type*} (φ : ι → X → X) : (k : ℕ) → (Fin k → ι) → X → X
  | 0, _ => id
  | k + 1, w => φ (w 0) ∘ wordMap φ k (Fin.tail w)

namespace IsSplitting

variable {X ι : Type*} [EMetricSpace X] {φ : ι → X → X} {c : ι → ℝ≥0}

theorem lipschitzWith (h : IsSplitting φ c) (i : ι) : LipschitzWith (c i) (φ i) :=
  fun x y => (h.edist_map i x y).le

theorem exists_eq (h : IsSplitting φ c) (x : X) : ∃ i y, φ i y = x := by
  obtain ⟨i, y, hy⟩ := mem_iUnion.1 (h.cover.symm ▸ mem_univ x : x ∈ ⋃ i, range (φ i))
  exact ⟨i, y, hy⟩

theorem eq_of_apply_eq (h : IsSplitting φ c) {i j : ι} {x y : X} (hxy : φ i x = φ j y) : i = j := by
  by_contra hij
  exact disjoint_left.1 (h.disjoint hij) (mem_range_self x) (hxy ▸ mem_range_self y)

theorem edist_wordMap (h : IsSplitting φ c) (k : ℕ) (w : Fin k → ι) (x y : X) :
    edist (wordMap φ k w x) (wordMap φ k w y) = (∏ j, c (w j) : ℝ≥0) * edist x y := by
  induction k with
  | zero => simp [wordMap]
  | succ k ih =>
    rw [wordMap, Function.comp, Function.comp, h.edist_map, ih, Fin.prod_univ_succ, ENNReal.coe_mul,
      mul_assoc]
    rfl

theorem exists_wordMap_eq (h : IsSplitting φ c) (k : ℕ) (x : X) :
    ∃ (w : Fin k → ι) (y : X), wordMap φ k w y = x := by
  induction k generalizing x with
  | zero => exact ⟨Fin.elim0, x, rfl⟩
  | succ k ih =>
    obtain ⟨i, y, rfl⟩ := h.exists_eq x
    obtain ⟨w, z, rfl⟩ := ih y
    exact ⟨Fin.cons i w, z, rfl⟩

/-- The preimage of `A` under `φ i` has diameter at most `diam A / c i`. -/
theorem mul_ediam_preimage_le (h : IsSplitting φ c) (i : ι) (A : Set X) :
    c i * Metric.ediam (φ i ⁻¹' A) ≤ Metric.ediam A := by
  have hc : (c i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hc) (.inl ENNReal.coe_ne_top)]
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [ENNReal.le_div_iff_mul_le (.inl hc) (.inl ENNReal.coe_ne_top), mul_comm, ← h.edist_map]
  exact Metric.edist_le_ediam_of_mem hx hy

variable [CompactSpace X] [Fintype ι]

/-- The pieces have positive distances from each other. -/
theorem exists_separation (h : IsSplitting φ c) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i j x y, i ≠ j → (δ : ℝ≥0∞) ≤ edist (φ i x) (φ j y) := by
  have hclosed (i : ι) : IsClosed (range (φ i)) :=
    (isCompact_range (h.lipschitzWith i).continuous).isClosed
  have hopen (i : ι) : IsOpen (range (φ i)) := by
    have h1 : range (φ i) = (⋃ j ∈ {j | j ≠ i}, range (φ j))ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro ⟨y, rfl⟩ j hj ⟨z, hz⟩
        exact hj (h.eq_of_apply_eq hz)
      · intro hx
        obtain ⟨j, y, rfl⟩ := h.exists_eq x
        rcases eq_or_ne j i with rfl | hj
        · exact mem_range_self y
        · exact absurd (mem_range_self y) (hx j hj)
    rw [h1, isOpen_compl_iff]
    exact (toFinite _).isClosed_biUnion fun j _ => hclosed j
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_emetric isCompact_univ hopen h.cover.ge
  obtain ⟨δ', hδ'0, hδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ0
  refine ⟨δ', by exact_mod_cast hδ'0, fun i j x y hij => ?_⟩
  by_contra! hlt
  obtain ⟨k, hk⟩ := hδ (φ i x) (mem_univ _)
  obtain ⟨u, hu⟩ := hk (Metric.mem_eball_self hδ0)
  obtain ⟨v, hv⟩ := hk (Metric.mem_eball'.2 (hlt.trans hδ'))
  exact hij ((h.eq_of_apply_eq hu).symm.trans (h.eq_of_apply_eq hv))

omit [CompactSpace X] in
/-- The estimate for finite coverings: the weight of a covering is at least `δ ^ s` for the number
`δ` of `exists_separation`. -/
theorem le_sum_ediam_rpow (h : IsSplitting φ c) [Nonempty X] [Nontrivial ι] {s : ℝ} (hs : 0 ≤ s)
    (hsum : ∑ i, (c i : ℝ≥0∞) ^ s = 1) {δ : ℝ≥0}
    (hδ : ∀ i j x y, i ≠ j → (δ : ℝ≥0∞) ≤ edist (φ i x) (φ j y)) (F : Finset ℕ) (A : ℕ → Set X)
    (hne : ∀ n ∈ F, (A n).Nonempty) (hA : univ ⊆ ⋃ n ∈ F, A n) :
    (δ : ℝ≥0∞) ^ s ≤ ∑ n ∈ F, Metric.ediam (A n) ^ s := by
  classical
  induction F using Finset.strongInduction generalizing A with
  | H F ih =>
    by_cases hbig : ∃ n ∈ F, ∃ i j x y, i ≠ j ∧ φ i x ∈ A n ∧ φ j y ∈ A n
    · obtain ⟨n, hn, i, j, x, y, hij, hx, hy⟩ := hbig
      calc (δ : ℝ≥0∞) ^ s ≤ Metric.ediam (A n) ^ s := by
            gcongr
            exact (hδ i j x y hij).trans (Metric.edist_le_ediam_of_mem hx hy)
        _ ≤ _ := Finset.single_le_sum (f := fun n => Metric.ediam (A n) ^ s)
            (fun _ _ => zero_le) hn
    push Not at hbig
    let G (i : ι) : Finset ℕ := F.filter fun n => ∃ x, φ i x ∈ A n
    have hG (i : ι) : (c i : ℝ≥0∞) ^ s * (δ : ℝ≥0∞) ^ s ≤ ∑ n ∈ G i, Metric.ediam (A n) ^ s := by
      have hlt : G i ⊂ F := by
        refine Finset.filter_ssubset.2 ?_
        obtain ⟨j, hj⟩ := exists_ne i
        obtain ⟨y⟩ := ‹Nonempty X›
        obtain ⟨n, hn, hy⟩ := mem_iUnion₂.1 (hA (mem_univ (φ j y)))
        exact ⟨n, hn, fun ⟨x, hx⟩ => hbig n hn i j x y hj.symm hx hy⟩
      have h1 := ih (G i) hlt (fun n => φ i ⁻¹' A n) (fun n hn => (Finset.mem_filter.1 hn).2)
        fun x _ => by
          obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 (hA (mem_univ (φ i x)))
          exact mem_iUnion₂.2 ⟨n, Finset.mem_filter.2 ⟨hn, x, hx⟩, hx⟩
      calc (c i : ℝ≥0∞) ^ s * (δ : ℝ≥0∞) ^ s
          ≤ (c i : ℝ≥0∞) ^ s * ∑ n ∈ G i, Metric.ediam (φ i ⁻¹' A n) ^ s := by gcongr
        _ = ∑ n ∈ G i, (c i * Metric.ediam (φ i ⁻¹' A n)) ^ s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => (ENNReal.mul_rpow_of_nonneg _ _ hs).symm
        _ ≤ _ := by
          gcongr with n hn
          exact h.mul_ediam_preimage_le i (A n)
    have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint G := fun i _ j _ hij => by
      refine Finset.disjoint_left.2 fun n hi hj => ?_
      obtain ⟨hn, x, hx⟩ := Finset.mem_filter.1 hi
      obtain ⟨-, y, hy⟩ := Finset.mem_filter.1 hj
      exact hbig n hn i j x y hij hx hy
    calc (δ : ℝ≥0∞) ^ s = ∑ i, (c i : ℝ≥0∞) ^ s * (δ : ℝ≥0∞) ^ s := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i, ∑ n ∈ G i, Metric.ediam (A n) ^ s := Finset.sum_le_sum fun i _ => hG i
      _ = ∑ n ∈ Finset.univ.biUnion G, Metric.ediam (A n) ^ s := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.biUnion_subset.2 fun i _ =>
          Finset.filter_subset _ _)

omit [CompactSpace X] [Fintype ι] in
/-- A set of finite diameter is contained in an open set whose weight is only slightly larger. -/
theorem exists_isOpen_ediam_rpow_le {A : Set X} (hA : Metric.ediam A ≠ ∞) {s : ℝ} (hs : 0 ≤ s)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ Metric.ediam U ^ s ≤ Metric.ediam A ^ s + ε := by
  have h1 : Tendsto (fun η : ℝ≥0 => (Metric.ediam A + 2 * η) ^ s) (𝓝[>] 0)
      (𝓝 ((Metric.ediam A + 2 * (0 : ℝ≥0)) ^ s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ 0)
    refine ENNReal.continuous_rpow_const.comp (continuous_const.add ?_)
    exact ENNReal.continuous_const_mul (by simp) |>.comp ENNReal.continuous_coe
  rw [ENNReal.coe_zero, mul_zero, add_zero] at h1
  have hlt : Metric.ediam A ^ s < Metric.ediam A ^ s + ε :=
    ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg hs hA) (by exact_mod_cast hε.ne')
  obtain ⟨η, hη, hη0⟩ := ((h1.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
  have hη0 : (0 : ℝ) < η := hη0
  refine ⟨Metric.thickening η A, Metric.isOpen_thickening, Metric.self_subset_thickening hη0 A,
    le_trans ?_ hη.le⟩
  gcongr
  exact Metric.ediam_thickening_le η

variable [MeasurableSpace X] [BorelSpace X]

/-- For at least two maps, `∑ i, c i ^ s = 1` implies that the `s`-dimensional Hausdorff measure is
positive. -/
theorem hausdorffMeasure_pos (h : IsSplitting φ c) [Nonempty X] [Nontrivial ι] {s : ℝ} (hs : 0 ≤ s)
    (hsum : ∑ i, (c i : ℝ≥0∞) ^ s = 1) : 0 < μH[s] (univ : Set X) := by
  obtain ⟨δ, hδ0, hδ⟩ := h.exists_separation
  refine (ENNReal.rpow_pos (p := s) (by exact_mod_cast hδ0) ENNReal.coe_ne_top).trans_le
    (b := (δ : ℝ≥0∞) ^ s) ?_
  rw [hausdorffMeasure_apply]
  refine le_iSup₂_of_le 1 one_pos (le_iInf₂ fun t ht => le_iInf fun hd => ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose U hUo hU hUd using fun n => exists_isOpen_ediam_rpow_le
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hd n)) hs (hε'0 n)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun n => ⋃ _ : (t n).Nonempty, U n)
    (fun n => isOpen_iUnion fun _ => hUo n) fun x hx => by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨x, hn⟩, hU n hn⟩⟩
  classical
  let F' := F.filter fun n => (t n).Nonempty
  have h1 := h.le_sum_ediam_rpow hs hsum hδ F' U
    (fun n hn => (Finset.mem_filter.1 hn).2.mono (hU n)) fun x hx => by
      obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 (hF hx)
      obtain ⟨hne, hx⟩ := mem_iUnion.1 hx
      exact mem_iUnion₂.2 ⟨n, Finset.mem_filter.2 ⟨hn, hne⟩, hx⟩
  calc (δ : ℝ≥0∞) ^ s ≤ ∑ n ∈ F', Metric.ediam (U n) ^ s := h1
    _ ≤ ∑ n ∈ F', ((⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + ε' n) := by
      refine Finset.sum_le_sum fun n hn => (hUd n).trans ?_
      gcongr
      exact le_iSup (fun _ : (t n).Nonempty => Metric.ediam (t n) ^ s) (Finset.mem_filter.1 hn).2
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + ε' n) := sum_le_tsum _
    _ = (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + ∑' n, (ε' n : ℝ≥0∞) :=
      tsum_add
    _ ≤ _ := by gcongr

/-- If the constants are less than `1` and `∑ i, c i ^ s = 1`, then the `s`-dimensional Hausdorff
measure is finite. -/
theorem hausdorffMeasure_lt_top (h : IsSplitting φ c) (hc : ∀ i, c i < 1) {s : ℝ} (hs : 0 ≤ s)
    (hsum : ∑ i, (c i : ℝ≥0∞) ^ s = 1) : μH[s] (univ : Set X) < ∞ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => Metric.eball x 1)
    (fun x => Metric.isOpen_eball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_eball_self one_pos⟩
  let M : ℝ≥0 := Finset.univ.sup c
  have hM : M < 1 := (Finset.sup_lt_iff one_pos).2 fun i _ => hc i
  have hMw (k : ℕ) (w : Fin k → ι) : ∏ j, c (w j) ≤ M ^ k := by
    refine (Finset.prod_le_pow_card _ _ M fun j _ => Finset.le_sup (Finset.mem_univ (w j))).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  let T (k : ℕ) (p : (Fin k → ι) × t) : Set X := wordMap φ k p.1 '' Metric.eball (p.2 : X) 1
  have hT (k : ℕ) (p : (Fin k → ι) × t) :
      Metric.ediam (T k p) ≤ (∏ j, c (p.1 j) : ℝ≥0) * 2 := by
    have hL : LipschitzWith (∏ j, c (p.1 j)) (wordMap φ k p.1) := fun x y =>
      (h.edist_wordMap k p.1 x y).le
    refine (hL.ediam_image_le _).trans ?_
    gcongr
    simpa using Metric.ediam_eball_le (x := (p.2 : X)) (r := 1)
  have hr : Tendsto (fun k : ℕ => ((M ^ k : ℝ≥0) : ℝ≥0∞) * 2) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := 2)
      (ENNReal.tendsto_coe.2 (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hM)) (.inr (by simp))
    simpa using this
  have hsum' (k : ℕ) : ∑ p, Metric.ediam (T k p) ^ s ≤ t.card * (2 : ℝ≥0∞) ^ s := by
    calc ∑ p, Metric.ediam (T k p) ^ s
        ≤ ∑ p : (Fin k → ι) × t, (∏ j, (c (p.1 j) : ℝ≥0∞) ^ s) * (2 : ℝ≥0∞) ^ s := by
          refine Finset.sum_le_sum fun p _ => (ENNReal.rpow_le_rpow (hT k p) hs).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.ofNNReal_finsetProd,
            ENNReal.prod_rpow_of_nonneg hs]
      _ = t.card * (2 : ℝ≥0∞) ^ s := by
          have h1 : ∑ w : Fin k → ι, ∏ j, (c (w j) : ℝ≥0∞) ^ s = 1 := by
            rw [← Fintype.sum_pow (fun i => (c i : ℝ≥0∞) ^ s) k, hsum, one_pow]
          rw [Fintype.sum_prod_type_right]
          simp only [← Finset.sum_mul, h1, one_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]
  refine (hausdorffMeasure_le_liminf_sum s univ _ hr T (.of_forall fun k p => (hT k p).trans ?_)
    (.of_forall fun k x _ => ?_)).trans_lt ?_
  · gcongr
    exact hMw k p.1
  · obtain ⟨w, y, rfl⟩ := h.exists_wordMap_eq k x
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact mem_iUnion.2 ⟨(w, ⟨z, hz⟩), mem_image_of_mem _ hy⟩
  · refine (liminf_le_liminf (.of_forall hsum')).trans_lt ?_
    rw [liminf_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.rpow_lt_top_of_nonneg hs (by simp))

omit [Fintype ι] [MeasurableSpace X] [BorelSpace X] in
/-- For at least two maps on a nonempty space the constants are less than `1`. -/
theorem lt_one (h : IsSplitting φ c) [Nonempty X] [Nontrivial ι] (i : ι) : c i < 1 := by
  by_contra! hi
  have h1 := (isometry_of_edist_le (f := φ i) fun x y => by
    rw [h.edist_map]
    exact le_mul_of_one_le_left' (by exact_mod_cast hi)).2
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := h1 (φ j x)
  exact hj (h.eq_of_apply_eq hy).symm

omit [EMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- For at least two numbers `c i` in `(0, 1)` there is an `s > 0` with `∑ i, c i ^ s = 1`. -/
theorem _root_.TopComb.HausdorffDimension.exists_sum_rpow_eq_one [Nontrivial ι]
    (hc0 : ∀ i, 0 < c i) (hc1 : ∀ i, c i < 1) : ∃ s : ℝ≥0, ∑ i, c i ^ (s : ℝ) = 1 := by
  let g : ℝ → ℝ := fun s => ∑ i, (c i : ℝ) ^ s
  have hc0' (i : ι) : (0 : ℝ) < c i := hc0 i
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    Real.continuous_const_rpow (hc0' i).ne'
  have h0 : 1 ≤ g 0 := by
    simp only [g, Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := tendsto_finsetSum (f := fun (i : ι) (s : ℝ) => (c i : ℝ) ^ s) (a := fun _ => 0)
      Finset.univ fun i _ => tendsto_rpow_atTop_of_base_lt_one (c i : ℝ)
        (by linarith [hc0' i]) (hc1 i)
    simpa using this
  obtain ⟨b, hb, hb0⟩ := ((hlim.eventually_lt_const one_pos).and (eventually_ge_atTop 0)).exists
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hb0 hg.continuousOn ⟨hb.le, h0⟩
  refine ⟨⟨s, hs.1⟩, ?_⟩
  rw [← NNReal.coe_inj]
  push_cast
  exact hs'

/-- For at least two maps the `d`-dimensional Hausdorff measure of `X` is positive and finite for
`d = dimH X`. -/
theorem hausdorffMeasure_dimH (h : IsSplitting φ c) [Nonempty X] [Nontrivial ι] :
    ∃ d : ℝ≥0, dimH (univ : Set X) = d ∧ ∑ i, c i ^ (d : ℝ) = 1 ∧
      0 < μH[d] (univ : Set X) ∧ μH[d] (univ : Set X) < ∞ := by
  obtain ⟨s, hs⟩ := exists_sum_rpow_eq_one h.pos h.lt_one
  have hs' : ∑ i, (c i : ℝ≥0∞) ^ (s : ℝ) = 1 := by
    rw [← ENNReal.coe_one, ← hs, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.coe_rpow_of_nonneg _ s.2).symm
  have h0 := h.hausdorffMeasure_pos s.2 hs'
  have h1 := h.hausdorffMeasure_lt_top h.lt_one s.2 hs'
  exact ⟨s, dimH_of_hausdorffMeasure_ne_zero_ne_top h0.ne' h1.ne, hs, h0, h1⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- For at least two maps the Hausdorff dimension of `X` is finite. -/
theorem dimH_lt_top (h : IsSplitting φ c) [Nonempty X] [Nontrivial ι] :
    dimH (univ : Set X) < ∞ := by
  borelize X
  obtain ⟨d, hd, -⟩ := h.hausdorffMeasure_dimH
  exact hd ▸ ENNReal.coe_lt_top

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Moran's equation.** Let a nonempty compact space `X` be the disjoint union of its images under
finitely many maps that multiply all distances by `c i > 0`. Then `∑ i, c i ^ d = 1` for the
Hausdorff dimension `d` of `X`. -/
theorem sum_rpow_dimH (h : IsSplitting φ c) [Nonempty X] :
    ∑ i, (c i : ℝ) ^ (dimH (univ : Set X)).toReal = 1 := by
  borelize X
  rcases subsingleton_or_nontrivial ι with hι | hι
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i, -⟩ := h.exists_eq x
    have : Unique ι := uniqueOfSubsingleton i
    rw [Fintype.sum_unique, Subsingleton.elim default i]
    have hs : Function.Surjective (φ i) := fun y => by
      obtain ⟨j, z, hz⟩ := h.exists_eq y
      exact ⟨z, Subsingleton.elim j i ▸ hz⟩
    have hci : (c i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h.pos i).ne'
    by_cases hc : c i = 1
    · rw [hc, NNReal.coe_one, Real.one_rpow]
    -- all distances are `0` or `∞`
    have hiso (x y : X) : c i * edist x y = edist x y := by
      rcases le_total 1 (c i) with h1 | h1
      · rw [← h.edist_map]
        exact (isometry_of_edist_le (f := φ i) fun x y => by
          rw [h.edist_map]
          exact le_mul_of_one_le_left' (by exact_mod_cast h1)).1 x y
      · obtain ⟨g, hg⟩ := hs.hasRightInverse
        have h2 := isometry_of_edist_le (f := g) fun x y => by
          conv_lhs => rw [← hg x, ← hg y, h.edist_map]
          exact mul_le_of_le_one_left' (by exact_mod_cast h1)
        rw [← h2.1 x y, ← h.edist_map, hg, hg, h2.1 x y]
    have hd (x y : X) (hxy : edist x y < 1) : x = y := by
      by_contra hne
      have h3 : edist x y ≠ 0 := fun h' => hne (edist_eq_zero.1 h')
      have h4 := (ENNReal.mul_eq_right h3 (hxy.trans ENNReal.one_lt_top).ne).1 (hiso x y)
      exact hc (by exact_mod_cast h4)
    have : DiscreteTopology X := by
      refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
      have : ({x} : Set X) = Metric.eball x 1 :=
        (eq_singleton_iff_unique_mem.2 ⟨Metric.mem_eball_self one_pos, fun y hy => hd y x hy⟩).symm
      rw [this]
      exact Metric.isOpen_eball
    have : Finite X := finite_of_compact_of_discrete
    rw [dimH_finite (toFinite _)]
    simp
  · obtain ⟨d, hd, hsum, -⟩ := h.hausdorffMeasure_dimH
    rw [hd, ENNReal.coe_toReal]
    exact_mod_cast hsum

end IsSplitting

end TopComb.HausdorffDimension
