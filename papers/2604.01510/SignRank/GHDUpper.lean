module

public import SignRank.Defs

@[expose] public section

/-!
# The upper bound for Gap Hamming Distance

Fact 16 of arXiv:2604.01510 (`fact_16`): `rank^±(GHD_k^n) ≤ 2k + 1` for `k < n/2`, by the first
`2k + 1` coordinates of `(-1)^x`.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace

namespace SignRank

/-- `(-1)^b`. -/
def pm (b : Bool) : ℝ := if b then -1 else 1

theorem pm_mul (a b : Bool) : pm a * pm b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [pm]

/-- The first `m` coordinates of `(-1)^x`. -/
def firstSigns {n : ℕ} (m : ℕ) (h : m ≤ n) (x : Fin n → Bool) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => pm (x (Fin.castLE h i))

/-- The number of the first `m` coordinates where `x` and `y` differ. -/
def firstDist {n : ℕ} (m : ℕ) (h : m ≤ n) (x y : Fin n → Bool) : ℕ :=
  #{i : Fin m | x (Fin.castLE h i) ≠ y (Fin.castLE h i)}

theorem inner_firstSigns {n m : ℕ} (h : m ≤ n) (x y : Fin n → Bool) :
    ⟪firstSigns m h x, firstSigns m h y⟫ = (m : ℝ) - 2 * firstDist m h x y := by
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => x (Fin.castLE h i) = y (Fin.castLE h i))
  simp only [card_univ, Fintype.card_fin] at hc
  have hs : ⟪firstSigns m h x, firstSigns m h y⟫ =
      ∑ i : Fin m, if x (Fin.castLE h i) = y (Fin.castLE h i) then (1 : ℝ) else -1 := by
    simp only [firstSigns, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, pm_mul]
  rw [hs, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    firstDist]
  have hc' : ((#{i : Fin m | x (Fin.castLE h i) = y (Fin.castLE h i)} : ℕ) : ℝ) +
      (#{i : Fin m | ¬ x (Fin.castLE h i) = y (Fin.castLE h i)} : ℕ) = m := by
    exact_mod_cast hc
  simp only [ne_eq]
  linarith

theorem firstDist_le {n m : ℕ} (h : m ≤ n) (x y : Fin n → Bool) :
    firstDist m h x y ≤ hammingDist x y := by
  refine Finset.card_le_card_of_injOn (Fin.castLE h) (fun i hi => ?_)
    (Fin.castLE_injective h).injOn
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi ⊢
  exact hi

theorem le_firstDist {n m : ℕ} (h : m ≤ n) (x y : Fin n → Bool) :
    m - (n - hammingDist x y) ≤ firstDist m h x y := by
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => x (Fin.castLE h i) = y (Fin.castLE h i))
  have hc2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => x i = y i)
  simp only [card_univ, Fintype.card_fin] at hc hc2
  have hle : #{i : Fin m | x (Fin.castLE h i) = y (Fin.castLE h i)} ≤ #{i : Fin n | x i = y i} :=
    Finset.card_le_card_of_injOn (Fin.castLE h) (fun i hi => by simpa using hi)
      (Fin.castLE_injective h).injOn
  have hd : hammingDist x y = #{i : Fin n | ¬ x i = y i} := rfl
  unfold firstDist
  simp only [ne_eq]
  omega

/-- **Fact 16** of arXiv:2604.01510: `rank^±(GHD_k^n) ≤ 2k + 1` for `k < n/2`. -/
theorem fact_16 {n k : ℕ} (h : 2 * k < n) : signRank (ghd n k) ≤ 2 * k + 1 := by
  have hm : 2 * k + 1 ≤ n := h
  have hne (x : Fin n → Bool) : firstSigns (2 * k + 1) hm x ≠ 0 := fun h0 => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin (2 * k + 1)) => z 0) h0
    simp only [firstSigns, PiLp.zero_apply] at this
    unfold pm at this
    split_ifs at this <;> norm_num at this
  refine signRank_le ⟨firstSigns _ hm, firstSigns _ hm, hne, hne, fun x y => ⟨fun h1 => ?_, ?_⟩⟩
  · have hd : hammingDist x y ≤ k := by
      by_contra hd
      unfold ghd at h1
      split_ifs at h1 <;> norm_num at h1
    rw [inner_firstSigns]
    have := (firstDist_le hm x y).trans hd
    have : (firstDist (2 * k + 1) hm x y : ℝ) ≤ k := by exact_mod_cast this
    push_cast
    linarith
  · intro h1
    have hd : n - k ≤ hammingDist x y := by
      unfold ghd at h1
      split_ifs at h1 with ha hb
      · norm_num at h1
      · exact hb
      · norm_num at h1
    have hl := le_firstDist hm x y
    have hdn : hammingDist x y ≤ n := hammingDist_le_card_fintype.trans (by simp)
    have : k + 1 ≤ firstDist (2 * k + 1) hm x y := by omega
    have : (k : ℝ) + 1 ≤ firstDist (2 * k + 1) hm x y := by exact_mod_cast this
    rw [inner_firstSigns]
    push_cast
    linarith

end SignRank
