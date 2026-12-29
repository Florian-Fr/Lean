module

public import TopComb.MotionPlanning.BorsukUlam
public import TopComb.MotionPlanning.Geometry
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Hobby--Rice partitions from Borsuk--Ulam

The construction of Pinkus assigns intervals to the coordinates of a point `x`
on a sphere, of length `|xᵢ|` for the unit sphere of the `ℓ₁` norm. Here the
length is `xᵢ²` for a point `x` on `Sⁿ`, with the sign of `xᵢ` on the corresponding interval.
When a coordinate vanishes, its interval collapses. Thus each signed
integral remains continuous across the change of sign.

The argument is given for the increments of continuous functions
(`Necklace.exists_sum_sign_mul_increment_eq_zero`); the integrals over the intervals are the
increments of the primitives.

From the formalization of arXiv:1906.04417 (`papers/1906.04417`), Theorem 1.1.
-/

noncomputable section

open Set Metric Topology MeasureTheory
open scoped BigOperators Classical

namespace TopComb

open Examples (Sphere)
open MotionPlanning (exists_zero_of_continuous_odd_sphere)

namespace HobbyRice

/-- The cut positions associated with squared sphere coordinates. -/
def cuts {n : ℕ} (x : Sphere n) : Fin (n + 2) → ℝ :=
  Fin.partialSum (fun i => x.val i ^ 2)

@[simp] theorem cuts_zero {n : ℕ} (x : Sphere n) : cuts x 0 = 0 := by
  simp [cuts]

theorem cuts_succ {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) :
    cuts x i.succ = cuts x i.castSucc + x.val i ^ 2 :=
  Fin.partialSum_succ _ _

@[simp] theorem cuts_last {n : ℕ} (x : Sphere n) : cuts x (Fin.last (n + 1)) = 1 := by
  have hs : ∑ i, x.val i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.property]
    norm_num
  unfold cuts Fin.partialSum
  rw [Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]
  exact hs

theorem cuts_monotone {n : ℕ} (x : Sphere n) : Monotone (cuts x) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [cuts_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem cuts_mem_Icc {n : ℕ} (x : Sphere n) (i : Fin (n + 2)) :
    cuts x i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · simpa using cuts_monotone x (Fin.zero_le i)
  · simpa using cuts_monotone x (Fin.le_last i)

@[simp] theorem cuts_neg {n : ℕ} (x : Sphere n) (i : Fin (n + 2)) :
    cuts (-x) i = cuts x i := by
  simp [cuts, coe_neg_sphere, PiLp.neg_apply]

theorem continuous_cuts {n : ℕ} (i : Fin (n + 2)) :
    Continuous (fun x : Sphere n => cuts x i) := by
  refine Fin.inductionOn i ?_ ?_
  · simpa only [cuts_zero] using (continuous_const : Continuous (fun _ : Sphere n => (0 : ℝ)))
  · intro j hj
    apply (hj.add (((PiLp.continuous_apply _ _ j).comp continuous_subtype_val).pow 2)).congr
    intro x
    exact (cuts_succ x j).symm

theorem cuts_eq_of_coord_zero {n : ℕ} {x : Sphere n} {i : Fin (n + 1)}
    (hi : x.val i = 0) : cuts x i.succ = cuts x i.castSucc := by
  simp [cuts_succ, hi]

theorem integral_to_cut_integrable {n : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (x : Sphere n) (i : Fin (n + 2)) :
    IntervalIntegrable f volume 0 (cuts x i) := by
  apply hf.mono_set
  rw [uIcc_of_le (cuts_mem_Icc x i).1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl (cuts_mem_Icc x i).2

/-- The sign chosen for a coordinate. Either choice would be valid at zero. -/
def sign {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) : ℝ :=
  if 0 ≤ x.val i then 1 else -1

theorem sign_eq_one_or_neg_one {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) :
    sign x i = 1 ∨ sign x i = -1 := by
  unfold sign
  split_ifs <;> simp

end HobbyRice

namespace Necklace

open HobbyRice

/-- Increment of a continuous function on one sphere-parametrized interval. -/
def incrPiece {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) : ℝ :=
  f (cuts x i.succ) - f (cuts x i.castSucc)

theorem incrPiece_zero_of_coord_zero {n : ℕ} (f : ℝ → ℝ)
    {i : Fin (n + 1)} {x : Sphere n} (hi : x.val i = 0) : incrPiece f i x = 0 := by
  simp [incrPiece, cuts_eq_of_coord_zero hi]

@[simp] theorem incrPiece_neg {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) :
    incrPiece f i (-x) = incrPiece f i x := by simp [incrPiece]

theorem continuous_incrPiece {n : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (i : Fin (n + 1)) :
    Continuous (incrPiece f i) :=
  (hf.comp_continuous (continuous_cuts i.succ) (fun x ↦ cuts_mem_Icc x i.succ)).sub
    (hf.comp_continuous (continuous_cuts i.castSucc) (fun x ↦ cuts_mem_Icc x i.castSucc))

/-- The sign discontinuity is cancelled by a collapsed interval. -/
def signedIncr {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) : ℝ :=
  if 0 ≤ x.val i then incrPiece f i x else -incrPiece f i x

theorem continuous_signedIncr {n : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (i : Fin (n + 1)) :
    Continuous (signedIncr f i) := by
  apply (continuous_incrPiece hf i).if_le (continuous_incrPiece hf i).neg
    continuous_const ((PiLp.continuous_apply _ _ i).comp continuous_subtype_val)
  intro x hx
  change incrPiece f i x = -incrPiece f i x
  rw [incrPiece_zero_of_coord_zero f hx.symm, neg_zero]

theorem signedIncr_neg {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) :
    signedIncr f i (-x) = -signedIncr f i x := by
  simp only [signedIncr, coe_neg_sphere, PiLp.neg_apply, neg_nonneg, incrPiece_neg]
  rcases lt_trichotomy (x.val i) 0 with hi | hi | hi
  · simp [hi.le, not_le_of_gt hi]
  · simp [hi, incrPiece_zero_of_coord_zero f hi]
  · simp [hi.le, not_le_of_gt hi]

/-- Signed increments of a function family, forming the sphere test map for two-class splitting. -/
def incrTestMap {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Sphere n) : Fin n → ℝ :=
  fun j ↦ ∑ i, signedIncr (f j) i x

theorem continuous_incrTestMap {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContinuousOn (f j) (Icc 0 1)) : Continuous (incrTestMap f) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun i _ ↦ continuous_signedIncr (hf j) i)

theorem incrTestMap_neg {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Sphere n) :
    incrTestMap f (-x) = -incrTestMap f x := by
  ext j
  simp only [incrTestMap, signedIncr_neg, Finset.sum_neg_distrib, Pi.neg_apply]

theorem signedIncr_eq {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) :
    signedIncr f i x = sign x i * (f (cuts x i.succ) - f (cuts x i.castSucc)) := by
  unfold signedIncr sign incrPiece
  split_ifs <;> simp

/-- For `m` functions that are continuous on `[0, 1]` some point of `Sᵐ` gives cuts and signs with
vanishing signed sums of increments, by the Borsuk--Ulam theorem. -/
theorem exists_sum_sign_mul_increment_eq_zero {m : ℕ} (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ x : Sphere m, ∀ k,
      ∑ j, sign x j * (f k (cuts x j.succ) - f k (cuts x j.castSucc)) = 0 := by
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere
    ⟨incrTestMap f, continuous_incrTestMap hf⟩ (incrTestMap_neg f)
  refine ⟨x, fun k => ?_⟩
  simpa only [ContinuousMap.coe_mk, incrTestMap, signedIncr_eq, Pi.zero_apply] using congrFun hx k

end Necklace

/-- Hobby--Rice in signed-partition form: at most `n` interior cut positions
suffice to annihilate `n` real integrable functions. Repeated cuts are allowed. -/
theorem exists_signed_integral_partition (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ t : Fin (n + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧
      ∃ ε : Fin (n + 1) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ j, ∑ i, ε i * (∫ x in t i.castSucc..t i.succ, f j x) = 0 := by
  obtain ⟨x, hx⟩ := Necklace.exists_sum_sign_mul_increment_eq_zero
    (fun j b => ∫ t in (0 : ℝ)..b, f j t)
    fun j => by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' (hf j) (a := 0) left_mem_uIcc
  refine ⟨HobbyRice.cuts x, HobbyRice.cuts_monotone x, HobbyRice.cuts_zero x,
    HobbyRice.cuts_last x, HobbyRice.sign x, HobbyRice.sign_eq_one_or_neg_one x, fun j => ?_⟩
  simpa only [intervalIntegral.integral_interval_sub_left
    (HobbyRice.integral_to_cut_integrable (hf j) x _)
    (HobbyRice.integral_to_cut_integrable (hf j) x _)] using hx j

end TopComb
