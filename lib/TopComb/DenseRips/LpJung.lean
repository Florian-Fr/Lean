module

public import TopComb.DenseRips.Barycenter
import Mathlib.Tactic.Linarith

/-!
# Two Jung estimates in coordinate spaces

The bound of Ivanov and Pichugov used in Lemma 19 of arXiv:2406.08664
follows from the weighted-center argument and Helly's theorem.
The other bound uses a point in the coordinate box of the given sites.
-/

@[expose] public section
noncomputable section

open Set Module Metric Function
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

theorem power_radius (hp : p ≠ ∞) {S : Set (Space p n)} (hs : S.Finite) :
    circumradius S ≤ powerBound p.toReal n * diam S := by
  classical
  let R := powerBound p.toReal n * diam S
  have hI : (⋂ x ∈ hs.toFinset, closedBall x R).Nonempty := by
    refine Convex.helly_theorem' (fun x _ => convex_closedBall x R) ?_
    intro s hsub hcard
    rw [rank_space] at hcard
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have : Nonempty s := hne.to_subtype
    obtain ⟨e⟩ : Nonempty (s ↪ Fin (n+1)) :=
      Embedding.nonempty_of_card_le (by simpa using hcard)
    let f (i : Fin (n+1)) : Space p n := (invFun e i).val
    have hmem (i) : f i ∈ S := hs.mem_toFinset.mp (hsub (invFun e i).property)
    obtain ⟨c, hc⟩ := center_of_list hp f (diam_nonneg (s := S))
      (fun i j => dist_le_diam_of_mem hs.isBounded (hmem i) (hmem j))
    refine ⟨c, mem_iInter₂.mpr fun x hx => mem_closedBall.mpr ?_⟩
    have he : f (e ⟨x, hx⟩) = x := congrArg Subtype.val (leftInverse_invFun e.injective ⟨x, hx⟩)
    rw [dist_comm]
    simpa only [he] using hc (e ⟨x, hx⟩)
  obtain ⟨c, hc⟩ := hI
  refine (circumradius_le_radiusAt S c).trans
    (radiusAt_le (mul_nonneg (powerBound_nonneg _ _) diam_nonneg) fun x hx => ?_)
  rw [dist_comm]
  exact mem_closedBall.mp (mem_iInter₂.mp hc x (hs.mem_toFinset.mpr hx))

theorem coordinate_center {S : Set (Space p n)} (hs : S.Finite) (hne : S.Nonempty) :
    ∃ c : Space p n, ∀ x ∈ S, ∀ k, dist (x k) (c k) ≤ diam S / 2 := by
  have hmin (k : Fin n) : ∃ y ∈ S, ∀ x ∈ S, y k ≤ x k := by
    obtain ⟨y, hy, h⟩ := hs.toFinset.exists_min_image (fun y => y k) (by simpa using hne)
    exact ⟨y, hs.mem_toFinset.mp hy, fun x hx => h _ (hs.mem_toFinset.mpr hx)⟩
  choose y hy hm using hmin
  refine ⟨WithLp.toLp p (fun k => y k k + diam S / 2), fun x hx k => ?_⟩
  have hd := (PiLp.dist_apply_le x (y k) k).trans (dist_le_diam_of_mem hs.isBounded hx (hy k))
  rw [Real.dist_eq] at hd ⊢
  change |x k - (y k k + diam S / 2)| ≤ _
  rw [abs_le]
  constructor <;> linarith [hm k x hx, le_abs_self (x k - y k k)]

theorem coordinate_dist (hp : p ≠ ∞) {x y : Space p n} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist x y ≤ (n : ℝ) ^ p.toReal⁻¹ * D := by
  have h₀ := zero_lt_one.trans_le (real_one_le hp)
  rw [PiLp.dist_eq_sum h₀, one_div]
  refine (Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum (fun i _ =>
    Real.rpow_le_rpow dist_nonneg (h i) h₀.le)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hD h₀.ne']

/-- The number jₚ,ₙ of (1) in Wang and Zhou. -/
def lpBound (p : ℝ) (n : ℕ) : ℝ :=
  min (powerBound p n) ((n : ℝ) ^ p⁻¹ / 2)

/-- The reciprocal of max(p,p') is min(1/p,1−1/p), also for p = 1. -/
theorem lpBound_formula {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    lpBound q n = min (2 ^ (-min (1/q) (1 - 1/q)) *
      ((n : ℝ) / (n + 1)) ^ (1/q)) ((n : ℝ) ^ (1/q) / 2) := by
  have hq' : 0 < q := by linarith
  have he : min (q-1) 1 * q⁻¹ = min (1/q) (1-1/q) := by
    rw [min_mul_of_nonneg _ _ (by positivity), min_comm, sub_mul, mul_inv_cancel₀ hq'.ne',
      one_mul, one_div]
  unfold lpBound powerBound momentFactor
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    he, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), one_div, div_eq_mul_inv _ ((2:ℝ) ^ _),
    mul_comm _ (((2:ℝ) ^ _)⁻¹)]

theorem lpBound_lt_one (hp : p ≠ ∞) (n : ℕ) : lpBound p.toReal n < 1 := by
  have hp' := real_one_le hp
  have h : 1 ≤ momentFactor p.toReal :=
    Real.one_le_rpow (by norm_num) (le_min (by linarith) zero_le_one)
  have h' := zero_lt_one.trans_le h
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  unfold powerBound
  exact Real.rpow_lt_one (by positivity) ((div_lt_one h').mpr
    (((div_lt_one (by positivity)).mpr (lt_add_one _)).trans_le h))
    (inv_pos.mpr (zero_lt_one.trans_le hp'))

/-- **Lemma 19 of arXiv:2406.08664**, finite p. -/
theorem jung_lp (hp : p ≠ ∞) (n : ℕ) : jung (Space p n) ≤ lpBound p.toReal n := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨S, hS, hd, rfl⟩)
  · exact le_min (powerBound_nonneg _ _) (by positivity)
  refine le_min ((div_le_iff₀ hd).mpr (power_radius hp hS)) ((div_le_iff₀ hd).mpr ?_)
  have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hd
  obtain ⟨c, hc⟩ := coordinate_center hS hn
  refine (circumradius_le_radiusAt S c).trans (radiusAt_le (by positivity) fun x hx => ?_)
  exact (coordinate_dist hp (by positivity) (hc x hx)).trans_eq (by ring)

/-- **Lemma 19 of arXiv:2406.08664**, sup norm. -/
theorem jung_top (n : ℕ) [NeZero n] : jung (Space ∞ n) = 1 / 2 := by
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ ?_) (half_le_jung _)
  rintro _ (rfl | ⟨S, hS, hd, rfl⟩)
  · norm_num
  have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hd
  obtain ⟨c, hc⟩ := coordinate_center hS hn
  rw [div_le_iff₀ hd, one_div, inv_mul_eq_div]
  refine (circumradius_le_radiusAt S c).trans (radiusAt_le (by positivity) fun x hx => ?_)
  rw [PiLp.dist_eq_iSup]
  exact ciSup_le (hc x hx)

end TopComb.DenseRips
