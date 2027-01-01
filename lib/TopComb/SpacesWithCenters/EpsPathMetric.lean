module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# The `ε`-path metric

An `ε`-path in a metric space `S` is a finite sequence of points whose consecutive distances are
less than `ε`. The `ε`-path distance of two points is the infimum of the lengths of the `ε`-paths
between them. Statement numbers refer to R. Komendarczyk, *Homotopy stability and Vietoris–Rips
reconstruction for spaces with centers*, arXiv:2612.46767.

* `IsEpsPath`, `epsPathLength`, `epsPathEDist` (Definition 3.3): `ε`-paths `a = s₀, …, s_k = b` with
  `k ≥ 1`, their length, and the distance `d_S^ε` with values in `[0, ∞]`.
* `EpsPathSpace ε S h`: the set `S` with the metric `d_S^ε`, for a proof `h` that `d_S^ε` is finite.
* `edist_le_epsPathEDist`, `epsPathEDist_eq_of_dist_lt`, `EpsPathSpace.homeomorph` (Lemma 3.4):
  `d ≤ d_S^ε`, with equality at distances less than `ε`, and `d_S^ε` has the topology of `d`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal

namespace TopComb.SpacesWithCenters

variable {S : Type*} [MetricSpace S] {ε : ℝ} {a b c : S}

/-- The sequence `s 0, …, s k` is an **`ε`-path** from `a` to `b`: `k ≥ 1`, `s 0 = a`, `s k = b` and
consecutive points have distance less than `ε` (Definition 3.3 of arXiv:2612.46767). The values of
`s` after `k` have no meaning. -/
structure IsEpsPath (ε : ℝ) (k : ℕ) (s : ℕ → S) (a b : S) : Prop where
  /-- The sequence has at least two points. -/
  one_le : 1 ≤ k
  /-- The first point is `a`. -/
  zero : s 0 = a
  /-- The last point is `b`. -/
  last : s k = b
  /-- Consecutive points have distance less than `ε`. -/
  dist_lt : ∀ i < k, dist (s i) (s (i + 1)) < ε

/-- The length `∑ d(s_i, s_{i+1})` of the sequence `s 0, …, s k`. -/
def epsPathLength (k : ℕ) (s : ℕ → S) : ℝ≥0∞ :=
  ∑ i ∈ range k, edist (s i) (s (i + 1))

/-- The **`ε`-path distance** `d_S^ε(a, b)`: the infimum of the lengths of the `ε`-paths from `a` to
`b`, and `∞` if there is none (Definition 3.3 of arXiv:2612.46767). -/
def epsPathEDist (ε : ℝ) (a b : S) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (s : ℕ → S) (_ : IsEpsPath ε k s a b), epsPathLength k s

theorem IsEpsPath.epsPathEDist_le {k : ℕ} {s : ℕ → S} (h : IsEpsPath ε k s a b) :
    epsPathEDist ε a b ≤ epsPathLength k s :=
  iInf_le_of_le k (iInf₂_le s h)

theorem epsPathEDist_lt_iff {r : ℝ≥0∞} :
    epsPathEDist ε a b < r ↔ ∃ k s, IsEpsPath ε k s a b ∧ epsPathLength k s < r := by
  simp only [epsPathEDist, iInf_lt_iff, exists_prop]

theorem isEpsPath_pair (h : dist a b < ε) :
    IsEpsPath ε 1 (fun i => if i = 0 then a else b) a b where
  one_le := le_rfl
  zero := by simp
  last := by simp
  dist_lt i hi := by
    obtain rfl : i = 0 := by omega
    simpa using h

/-- Lemma 3.4 of arXiv:2612.46767: `d ≤ d_S^ε`. -/
theorem edist_le_epsPathEDist (a b : S) : edist a b ≤ epsPathEDist ε a b := by
  refine le_iInf fun k => le_iInf₂ fun s hs => ?_
  rw [← hs.zero, ← hs.last]
  exact edist_le_range_sum_edist s k

/-- Lemma 3.4 of arXiv:2612.46767: `d_S^ε(a, b) = d(a, b)` if `d(a, b) < ε`. -/
theorem epsPathEDist_eq_of_dist_lt (h : dist a b < ε) : epsPathEDist ε a b = edist a b := by
  refine le_antisymm ((isEpsPath_pair h).epsPathEDist_le.trans_eq ?_) (edist_le_epsPathEDist a b)
  simp [epsPathLength]

theorem IsEpsPath.symm {k : ℕ} {s : ℕ → S} (h : IsEpsPath ε k s a b) :
    IsEpsPath ε k (fun i => s (k - i)) b a where
  one_le := h.one_le
  zero := by simpa using h.last
  last := by simpa using h.zero
  dist_lt i hi := by
    have := h.dist_lt (k - (i + 1)) (by omega)
    rwa [dist_comm, show k - (i + 1) + 1 = k - i by omega] at this

theorem epsPathEDist_comm (a b : S) : epsPathEDist ε a b = epsPathEDist ε b a := by
  have key : ∀ a b : S, epsPathEDist ε b a ≤ epsPathEDist ε a b := fun a b => by
    refine le_iInf fun k => le_iInf₂ fun s hs => hs.symm.epsPathEDist_le.trans_eq ?_
    rw [epsPathLength, epsPathLength, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [edist_comm]
    congr 2 <;> omega
  exact le_antisymm (key b a) (key a b)

theorem IsEpsPath.trans {k l : ℕ} {s t : ℕ → S} (h : IsEpsPath ε k s a b)
    (h' : IsEpsPath ε l t b c) :
    IsEpsPath ε (k + l) (fun i => if i ≤ k then s i else t (i - k)) a c where
  one_le := h.one_le.trans (Nat.le_add_right _ _)
  zero := by simpa using h.zero
  last := by
    have := h'.one_le
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, h'.last]
  dist_lt i hi := by
    rcases lt_trichotomy i k with hik | rfl | hik
    · simpa only [ite_eq_left hik.le, ite_eq_left (Nat.succ_le_of_lt hik)] using h.dist_lt i hik
    · have := h'.dist_lt 0 (by omega)
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), h.last, Nat.add_sub_cancel_left]
      rwa [h'.zero] at this
    · have := h'.dist_lt (i - k) (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - k = i - k + 1 by omega]

/-- Joining `ε`-paths gives the triangle inequality for `d_S^ε`. -/
theorem epsPathEDist_triangle (a b c : S) :
    epsPathEDist ε a c ≤ epsPathEDist ε a b + epsPathEDist ε b c := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin => ?_
  have hδ' : (0 : ℝ≥0∞) < δ / 2 := by simpa using hδ.ne'
  have h1 := ENNReal.lt_add_right (ENNReal.add_ne_top.1 hfin.ne).1 hδ'.ne'
  have h2 := ENNReal.lt_add_right (ENNReal.add_ne_top.1 hfin.ne).2 hδ'.ne'
  obtain ⟨k, s, hs, hsl⟩ := epsPathEDist_lt_iff.1 h1
  obtain ⟨l, t, ht, htl⟩ := epsPathEDist_lt_iff.1 h2
  refine (hs.trans ht).epsPathEDist_le.trans ?_
  have : epsPathLength (k + l) (fun i => if i ≤ k then s i else t (i - k)) =
      epsPathLength k s + epsPathLength l t := by
    rw [epsPathLength, sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      simp only [ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)]
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (by omega : ¬ k + i + 1 ≤ k), show k + i + 1 - k = i + 1 by omega]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [add_zero, ite_eq_left le_rfl, hs.last, ht.zero]
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [this]
  calc epsPathLength k s + epsPathLength l t
      ≤ (epsPathEDist ε a b + δ / 2) + (epsPathEDist ε b c + δ / 2) := add_le_add hsl.le htl.le
    _ = epsPathEDist ε a b + epsPathEDist ε b c + δ := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- The set `S` with the `ε`-path metric `d_S^ε`, for a proof that `d_S^ε` is finite. -/
@[nolint unusedArguments]
def EpsPathSpace (ε : ℝ) (S : Type*) [MetricSpace S]
    (_h : ∀ a b : S, epsPathEDist ε a b ≠ ∞) : Type _ := S

namespace EpsPathSpace

variable {h : ∀ a b : S, epsPathEDist ε a b ≠ ∞}

/-- The identity from `S` to `S` with the `ε`-path metric. -/
def of : S ≃ EpsPathSpace ε S h := Equiv.refl S

theorem pos_of_ne_top {a b : S} (h : epsPathEDist ε a b ≠ ∞) : 0 < ε := by
  obtain ⟨k, s, hs, -⟩ := epsPathEDist_lt_iff.1 h.lt_top
  exact dist_nonneg.trans_lt (hs.dist_lt 0 hs.one_le)

/-- Lemma 3.4 of arXiv:2612.46767: `d_S^ε` is a metric if it is finite. -/
instance : MetricSpace (EpsPathSpace ε S h) :=
  @EMetricSpace.toMetricSpace S
    { edist := epsPathEDist ε
      edist_self := fun a => by
        have : dist a a < ε := by
          rw [dist_self]
          exact pos_of_ne_top (h a a)
        rw [epsPathEDist_eq_of_dist_lt this, edist_self]
      edist_comm := epsPathEDist_comm
      edist_triangle := epsPathEDist_triangle
      eq_of_edist_eq_zero := fun {a b} hab =>
        edist_eq_zero.1 (nonpos_iff_eq_zero.1 ((edist_le_epsPathEDist a b).trans_eq hab)) } h

theorem edist_of (a b : S) : edist (of a : EpsPathSpace ε S h) (of b) = epsPathEDist ε a b := rfl

theorem dist_of (a b : S) :
    dist (of a : EpsPathSpace ε S h) (of b) = (epsPathEDist ε a b).toReal := by
  rw [dist_edist, edist_of]

/-- Lemma 3.4 of arXiv:2612.46767: `d ≤ d_S^ε`. -/
theorem dist_le_dist_of (a b : S) : dist a b ≤ dist (of a : EpsPathSpace ε S h) (of b) := by
  rw [dist_of, dist_edist]
  exact ENNReal.toReal_mono (h a b) (edist_le_epsPathEDist a b)

/-- Lemma 3.4 of arXiv:2612.46767: `d_S^ε(a, b) = d(a, b)` if `d(a, b) < ε`. -/
theorem dist_of_eq (hab : dist a b < ε) : dist (of a : EpsPathSpace ε S h) (of b) = dist a b := by
  rw [dist_of, dist_edist, epsPathEDist_eq_of_dist_lt hab]

/-- Lemma 3.4 of arXiv:2612.46767: the metrics `d` and `d_S^ε` define the same topology. -/
def homeomorph (h : ∀ a b : S, epsPathEDist ε a b ≠ ∞) : S ≃ₜ EpsPathSpace ε S h where
  toEquiv := of
  continuous_toFun := by
    refine Metric.continuous_iff.2 fun b δ hδ => ?_
    have hε : 0 < ε := pos_of_ne_top (h b b)
    refine ⟨min ε δ, lt_min hε hδ, fun a hab => ?_⟩
    change dist (of a : EpsPathSpace ε S h) (of b) < δ
    rw [dist_of_eq (hab.trans_le (min_le_left _ _))]
    exact hab.trans_le (min_le_right _ _)
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      rw [NNReal.coe_one, one_mul]
      exact dist_le_dist_of (h := h) (of.symm a) (of.symm b)).continuous

/-- Lemma 3.4 of arXiv:2612.46767: `(S, d_S^ε)` is compact if `(S, d)` is. -/
instance [CompactSpace S] : CompactSpace (EpsPathSpace ε S h) :=
  (homeomorph h).compactSpace

end EpsPathSpace

end TopComb.SpacesWithCenters
