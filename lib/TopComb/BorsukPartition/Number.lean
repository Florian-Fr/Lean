module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Disjointed

@[expose] public section

/-!
# Borsuk numbers

K. Borsuk asked in 1933 into how many parts of smaller diameter a bounded set has to be divided.

* `TopComb.BorsukPartition.IsCoveredBySmaller S n`: the set `S` is covered by `n` sets of smaller
  diameter.
* `TopComb.BorsukPartition.IsPartitionedIntoSmaller S n`: the set `S` is the union of `n` disjoint
  subsets of smaller diameter; some of them may be empty. For a bounded set the two properties are
  equivalent (`isPartitionedIntoSmaller_iff_isCoveredBySmaller`).
* `TopComb.BorsukPartition.borsukNumber S`: the smallest number of parts for the set `S`.
* `TopComb.BorsukPartition.euclideanBorsukNumber d`: the number `f(d)` of arXiv:math/9307229, the
  smallest number `n` such that every set of diameter one in `ℝ^d` can be partitioned into `n` sets
  of diameter smaller than one.

Both numbers are natural numbers, and the sets of numbers in their definitions are nonempty:
`exists_forall_isPartitionedIntoSmaller` gives a finite number of parts that is enough for all sets
of diameter one in `ℝ^d`. The main tool for lower bounds is `lt_euclideanBorsukNumber`: a bounded
set of positive diameter in `ℝ^d` that is not covered by `n` sets of smaller diameter shows
`n < f(d)`.
-/

noncomputable section

open Metric Set Function Bornology
open scoped Pointwise

namespace TopComb.BorsukPartition

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The set `S` is covered by `n` sets of smaller diameter. The diameter is the extended one, so
that all sets of the cover are bounded. -/
def IsCoveredBySmaller (S : Set X) (n : ℕ) : Prop :=
  ∃ P : Fin n → Set X, S ⊆ ⋃ i, P i ∧ ∀ i, ediam (P i) < ediam S

/-- The set `S` is the union of `n` pairwise disjoint subsets of smaller diameter, some of which
may be empty. -/
def IsPartitionedIntoSmaller (S : Set X) (n : ℕ) : Prop :=
  ∃ P : Fin n → Set X, ⋃ i, P i = S ∧ Pairwise (Disjoint on P) ∧ ∀ i, diam (P i) < diam S

/-- The Borsuk number of a set: the smallest number `n` such that the set can be partitioned into
`n` sets of smaller diameter. It is meant for bounded sets of positive diameter in Euclidean
spaces, for which such a number exists. -/
def borsukNumber (S : Set X) : ℕ :=
  sInf {n | IsPartitionedIntoSmaller S n}

theorem diam_lt_diam_iff {S T : Set X} (hS : IsBounded S) (hT : IsBounded T) :
    diam T < diam S ↔ ediam T < ediam S :=
  ENNReal.toReal_lt_toReal (isBounded_iff_ediam_ne_top.1 hT) (isBounded_iff_ediam_ne_top.1 hS)

/-- For bounded sets, partitions and covers by sets of smaller diameter are equivalent. -/
theorem isPartitionedIntoSmaller_iff_isCoveredBySmaller {S : Set X} (hS : IsBounded S) {n : ℕ} :
    IsPartitionedIntoSmaller S n ↔ IsCoveredBySmaller S n := by
  constructor
  · rintro ⟨P, hP, -, hd⟩
    refine ⟨P, hP.ge, fun i => (diam_lt_diam_iff hS (hS.subset ?_)).1 (hd i)⟩
    exact hP ▸ subset_iUnion P i
  · rintro ⟨P, hP, hd⟩
    refine ⟨fun i => disjointed P i ∩ S, ?_, ?_, fun i => ?_⟩
    · rw [← iUnion_inter, iUnion_disjointed]
      exact inter_eq_right.2 hP
    · exact fun i j hij =>
        (disjoint_disjointed P hij).mono inter_subset_left inter_subset_left
    · refine (diam_lt_diam_iff hS (hS.subset inter_subset_right)).2
        ((ediam_mono ?_).trans_lt (hd i))
      exact inter_subset_left.trans (disjointed_subset P i)

/-- A set covered by `m` sets of smaller diameter is covered by `n` such sets for all `n ≥ m`,
if the diameter is positive. -/
theorem IsCoveredBySmaller.mono {S : Set X} (hS : 0 < ediam S) {m n : ℕ}
    (h : IsCoveredBySmaller S m) (hmn : m ≤ n) : IsCoveredBySmaller S n := by
  obtain ⟨P, hP, hd⟩ := h
  refine ⟨fun i => if hi : (i : ℕ) < m then P ⟨i, hi⟩ else ∅, fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hP hx)
    exact mem_iUnion.2 ⟨Fin.castLE hmn i, by simpa using hi⟩
  · dsimp only
    split_ifs
    · exact hd _
    · simpa using hS

theorem ediam_pos_of_diam_pos {S : Set X} (hS : 0 < diam S) : 0 < ediam S := by
  rw [pos_iff_ne_zero]
  intro h
  simp [diam, h] at hS

theorem isBounded_of_diam_pos {S : Set X} (hS : 0 < diam S) : IsBounded S := by
  by_contra h
  exact hS.ne' (diam_eq_zero_of_unbounded h)

end PseudoMetric

/-! ### Finitely many parts are enough -/

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of a covered set under a homothety with a nonzero ratio is covered by the same number
of sets of smaller diameter. -/
theorem IsCoveredBySmaller.smul {S : Set E} {n : ℕ} (h : IsCoveredBySmaller S n) {c : ℝ}
    (hc : c ≠ 0) : IsCoveredBySmaller (c • S) n := by
  obtain ⟨P, hP, hd⟩ := h
  refine ⟨fun i => c • P i, ?_, fun i => ?_⟩
  · rw [← smul_set_iUnion]
    exact smul_set_mono hP
  · rw [ediam_smul₀, ediam_smul₀, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact ENNReal.mul_lt_mul_right (by simpa using hc) ENNReal.coe_ne_top (hd i)

theorem isCoveredBySmaller_smul_iff {S : Set E} {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsCoveredBySmaller (c • S) n ↔ IsCoveredBySmaller S n :=
  ⟨fun h => by simpa [smul_smul, hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩

variable [ProperSpace E]

variable (E) in
omit [NormedSpace ℝ E] in
/-- There is a number `n` such that every set of diameter one in a finite-dimensional normed space
can be partitioned into `n` sets of smaller diameter. -/
theorem exists_forall_isPartitionedIntoSmaller :
    ∃ n : ℕ, ∀ S : Set E, diam S = 1 → IsPartitionedIntoSmaller S n := by
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls
    (show (0 : ℝ) < 1 / 3 by norm_num)
  refine ⟨ht.toFinset.card, fun S hS => ?_⟩
  have hS0 : 0 < diam S := hS ▸ one_pos
  have hb := isBounded_of_diam_pos hS0
  rw [isPartitionedIntoSmaller_iff_isCoveredBySmaller hb]
  obtain ⟨x, hx⟩ : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hS
  refine ⟨fun i => ball (x + (ht.toFinset.equivFin.symm i : E)) (1 / 3), fun y hy => ?_,
    fun i => ?_⟩
  · have hyx : y - x ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, ← hS]
      exact dist_le_diam_of_mem hb hy hx
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hyx)
    refine mem_iUnion.2 ⟨ht.toFinset.equivFin ⟨z, ht.mem_toFinset.2 hz⟩, ?_⟩
    rw [Equiv.symm_apply_apply, mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hyz
    rwa [← sub_sub]
  · rw [← diam_lt_diam_iff hb isBounded_ball, hS]
    exact (diam_ball (by norm_num)).trans_lt (by norm_num)

/-- A bounded set of positive diameter in a finite-dimensional normed space can be partitioned into
finitely many sets of smaller diameter. -/
theorem exists_isPartitionedIntoSmaller {S : Set E} (hS : 0 < diam S) :
    ∃ n, IsPartitionedIntoSmaller S n := by
  obtain ⟨n, hn⟩ := exists_forall_isPartitionedIntoSmaller E
  have hb := isBounded_of_diam_pos hS
  refine ⟨n, (isPartitionedIntoSmaller_iff_isCoveredBySmaller hb).2 ?_⟩
  rw [← isCoveredBySmaller_smul_iff (inv_ne_zero hS.ne'),
    ← isPartitionedIntoSmaller_iff_isCoveredBySmaller (hb.smul₀ _)]
  refine hn _ ?_
  rw [diam_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hS.le), inv_mul_cancel₀ hS.ne']

/-- The Borsuk number of a bounded set of positive diameter is at most `n` if and only if the set
is covered by `n` sets of smaller diameter. -/
theorem borsukNumber_le_iff {S : Set E} (hS : 0 < diam S) {n : ℕ} :
    borsukNumber S ≤ n ↔ IsCoveredBySmaller S n := by
  have hb := isBounded_of_diam_pos hS
  constructor
  · intro h
    have h1 : IsPartitionedIntoSmaller S (borsukNumber S) :=
      Nat.sInf_mem (s := {n | IsPartitionedIntoSmaller S n})
        (exists_isPartitionedIntoSmaller hS)
    exact ((isPartitionedIntoSmaller_iff_isCoveredBySmaller hb).1 h1).mono
      (ediam_pos_of_diam_pos hS) h
  · exact fun h => Nat.sInf_le ((isPartitionedIntoSmaller_iff_isCoveredBySmaller hb).2 h)

end Finite

/-! ### The number `f(d)` -/

/-- The number `f(d)` of arXiv:math/9307229: the smallest number `n` such that every set of diameter
one in `ℝ^d` can be partitioned into `n` sets of diameter smaller than one. -/
def euclideanBorsukNumber (d : ℕ) : ℕ :=
  sInf {n | ∀ S : Set (EuclideanSpace ℝ (Fin d)), diam S = 1 →
    ∃ P : Fin n → Set (EuclideanSpace ℝ (Fin d)),
      ⋃ i, P i = S ∧ Pairwise (Disjoint on P) ∧ ∀ i, diam (P i) < 1}

/-- The Borsuk number of a bounded set of positive diameter in `ℝ^d` is at most `f(d)`. -/
theorem borsukNumber_le_euclideanBorsukNumber {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : 0 < diam S) : borsukNumber S ≤ euclideanBorsukNumber d := by
  have hne : {n | ∀ S : Set (EuclideanSpace ℝ (Fin d)), diam S = 1 →
      ∃ P : Fin n → Set (EuclideanSpace ℝ (Fin d)),
        ⋃ i, P i = S ∧ Pairwise (Disjoint on P) ∧ ∀ i, diam (P i) < 1}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_forall_isPartitionedIntoSmaller (EuclideanSpace ℝ (Fin d))
    refine ⟨n, fun S hS => ?_⟩
    have := hn S hS
    rwa [IsPartitionedIntoSmaller, hS] at this
  have hb := isBounded_of_diam_pos hS
  have h1 : diam ((diam S)⁻¹ • S) = 1 := by
    rw [diam_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hS.le), inv_mul_cancel₀ hS.ne']
  rw [borsukNumber_le_iff hS, ← isCoveredBySmaller_smul_iff (inv_ne_zero hS.ne'),
    ← isPartitionedIntoSmaller_iff_isCoveredBySmaller (hb.smul₀ _), IsPartitionedIntoSmaller, h1]
  exact Nat.sInf_mem hne _ h1

/-- **Lower bounds for `f(d)`.** If a set of positive diameter in `ℝ^d` is not covered by `n` sets
of smaller diameter, then `n < f(d)`. -/
theorem lt_euclideanBorsukNumber {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : 0 < diam S) (h : ¬ IsCoveredBySmaller S n) : n < euclideanBorsukNumber d :=
  (not_le.1 (mt (borsukNumber_le_iff hS).1 h)).trans_le (borsukNumber_le_euclideanBorsukNumber hS)

end TopComb.BorsukPartition
