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

Pinkus's construction assigns intervals of length `xᵢ²` to the coordinates
of a point `x` on `Sⁿ`, with the sign of `xᵢ` on the corresponding interval.
When a coordinate vanishes, its interval collapses. Thus each signed
integral remains continuous across the change of sign.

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

/-- Integral over one of the intervals in the partition. -/
def pieceIntegral {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) : ℝ :=
  ∫ t in cuts x i.castSucc..cuts x i.succ, f t

theorem pieceIntegral_zero_of_coord_zero {n : ℕ} (f : ℝ → ℝ)
    {i : Fin (n + 1)} {x : Sphere n} (hi : x.val i = 0) : pieceIntegral f i x = 0 := by
  simp [pieceIntegral, cuts_eq_of_coord_zero hi]

@[simp] theorem pieceIntegral_neg {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) :
    pieceIntegral f i (-x) = pieceIntegral f i x := by simp [pieceIntegral]

theorem integral_to_cut_integrable {n : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (x : Sphere n) (i : Fin (n + 2)) :
    IntervalIntegrable f volume 0 (cuts x i) := by
  apply hf.mono_set
  rw [uIcc_of_le (cuts_mem_Icc x i).1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl (cuts_mem_Icc x i).2

theorem continuous_pieceIntegral {n : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (i : Fin (n + 1)) :
    Continuous (pieceIntegral f i) := by
  have hp : ContinuousOn (fun b => ∫ t in (0 : ℝ)..b, f t) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval' hf (a := 0) left_mem_uIcc)
  have hc (j : Fin (n + 2)) : Continuous (fun x : Sphere n => ∫ t in (0 : ℝ)..cuts x j, f t) :=
    hp.comp_continuous (continuous_cuts j) (fun x => cuts_mem_Icc x j)
  apply ((hc i.succ).sub (hc i.castSucc)).congr
  intro x
  exact (intervalIntegral.integral_interval_sub_left
    (integral_to_cut_integrable hf x i.succ)
    (integral_to_cut_integrable hf x i.castSucc))

/-- The signed integral remains continuous at a sign change because its
integration interval then has length zero. -/
def signedPiece {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) : ℝ :=
  if 0 ≤ x.val i then pieceIntegral f i x else -pieceIntegral f i x

theorem continuous_signedPiece {n : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (i : Fin (n + 1)) :
    Continuous (signedPiece f i) := by
  apply (continuous_pieceIntegral hf i).if_le (continuous_pieceIntegral hf i).neg
    continuous_const ((PiLp.continuous_apply _ _ i).comp continuous_subtype_val)
  intro x hx
  change pieceIntegral f i x = -pieceIntegral f i x
  rw [pieceIntegral_zero_of_coord_zero f hx.symm, neg_zero]

theorem signedPiece_neg {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) :
    signedPiece f i (-x) = -signedPiece f i x := by
  simp only [signedPiece, coe_neg_sphere, PiLp.neg_apply, neg_nonneg, pieceIntegral_neg]
  rcases lt_trichotomy (x.val i) 0 with hi | hi | hi
  · simp [hi.le, not_le_of_gt hi]
  · simp [hi, pieceIntegral_zero_of_coord_zero f hi]
  · simp [hi.le, not_le_of_gt hi]

/-- The test map in Pinkus's Borsuk--Ulam proof. -/
def testMap {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Sphere n) : Fin n → ℝ :=
  fun j => ∑ i, signedPiece (f j) i x

theorem continuous_testMap {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) : Continuous (testMap f) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun i _ => continuous_signedPiece (hf j) i)

theorem testMap_neg {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Sphere n) :
    testMap f (-x) = -testMap f x := by
  ext j
  simp only [testMap, signedPiece_neg, Finset.sum_neg_distrib, Pi.neg_apply]

/-- The sign chosen for a coordinate. Either choice would be valid at zero. -/
def sign {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) : ℝ :=
  if 0 ≤ x.val i then 1 else -1

theorem sign_eq_one_or_neg_one {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) :
    sign x i = 1 ∨ sign x i = -1 := by
  unfold sign
  split_ifs <;> simp

theorem signedPiece_eq {n : ℕ} (f : ℝ → ℝ) (i : Fin (n + 1)) (x : Sphere n) :
    signedPiece f i x = sign x i * (∫ t in cuts x i.castSucc..cuts x i.succ, f t) := by
  unfold signedPiece sign pieceIntegral
  split_ifs <;> simp

end HobbyRice

/-- Hobby--Rice in signed-partition form: at most `n` interior cut positions
suffice to annihilate `n` real integrable functions. Repeated cuts are allowed. -/
theorem exists_signed_integral_partition (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ t : Fin (n + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧
      ∃ ε : Fin (n + 1) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ j, ∑ i, ε i * (∫ x in t i.castSucc..t i.succ, f j x) = 0 := by
  let F : C(Sphere n, Fin n → ℝ) := ⟨HobbyRice.testMap f, HobbyRice.continuous_testMap hf⟩
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere F (HobbyRice.testMap_neg f)
  refine ⟨HobbyRice.cuts x, HobbyRice.cuts_monotone x, HobbyRice.cuts_zero x,
    HobbyRice.cuts_last x, HobbyRice.sign x, HobbyRice.sign_eq_one_or_neg_one x, ?_⟩
  intro j
  have hh := congrFun hx j
  simpa only [F, ContinuousMap.coe_mk, HobbyRice.testMap, HobbyRice.signedPiece_eq,
    Pi.zero_apply] using hh

end TopComb
