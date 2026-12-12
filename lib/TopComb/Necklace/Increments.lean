module

public import TopComb.Necklace.Splitting
public import TopComb.HobbyRice.Cuts

/-!
# Signed continuous increments

The two-class case of Theorem 2.2 of arXiv:1806.02484 in signed form. Squared sphere coordinates
parametrize cut lengths, and the corresponding signs define a continuous odd test map.
-/

@[expose] public section

noncomputable section

open Set Metric Topology
open scoped BigOperators Classical

namespace TopComb.Necklace

open Examples (Sphere)
open HobbyRice (cuts cuts_succ cuts_zero cuts_last cuts_monotone cuts_mem_Icc
  cuts_neg continuous_cuts cuts_eq_of_coord_zero sign sign_eq_one_or_neg_one)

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

/-- The two-class case of Theorem 2.2 of arXiv:1806.02484, expressed with signed increments. -/
theorem exists_signed_increment_partition (m : ℕ) (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ t : Fin (m + 2) → ℝ, IsCutSeq t ∧
      ∃ ε : Fin (m + 1) → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ k, ∑ j, ε j * (f k (t j.succ) - f k (t j.castSucc)) = 0 := by
  let F : C(Sphere m, Fin m → ℝ) := ⟨incrTestMap f, continuous_incrTestMap hf⟩
  obtain ⟨x, hx⟩ := MotionPlanning.exists_zero_of_continuous_odd_sphere F (incrTestMap_neg f)
  refine ⟨cuts x, ⟨cuts_monotone x, cuts_zero x, cuts_last x⟩,
    sign x, sign_eq_one_or_neg_one x, ?_⟩
  intro k
  have hh := congrFun hx k
  simpa only [F, ContinuousMap.coe_mk, incrTestMap, signedIncr_eq, Pi.zero_apply] using hh

/-- The two-class case of Theorem 2.2 of arXiv:1806.02484. -/
theorem splits_two : Splits 2 := by
  intro m f hf
  have hm : (2 - 1) * m = m := by omega
  rw [hm]
  obtain ⟨t, ht, ε, hε, hsum⟩ := exists_signed_increment_partition m f hf
  let T : Fin (m + 1) → Fin 2 := fun j ↦ if ε j = 1 then 0 else 1
  refine ⟨t, ht, T, ?_⟩
  have heq (k : Fin m) : classIncr (f k) t T 0 = classIncr (f k) t T 1 := by
    have h : classIncr (f k) t T 0 - classIncr (f k) t T 1 =
        ∑ j, ε j * (f k (t j.succ) - f k (t j.castSucc)) := by
      unfold classIncr
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases hε j with h | h <;> norm_num [T, h]
    linarith [hsum k]
  intro k i i'
  fin_cases i <;> fin_cases i'
  · rfl
  · exact heq k
  · exact (heq k).symm
  · rfl

end TopComb.Necklace
