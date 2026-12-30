module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.FaceNumbers.GVectorMatrix
public import TopComb.GNumbers.IndependentFaces
public import TopComb.GNumbers.MSequenceGrowth

/-!
# A lower bound for `g_(k+1)` in terms of `f_(k-1)`

Let `k ≥ 2`, `d ≥ 3 (k + 1)`, and let `L` be a homology sphere of dimension `d - 1` whose missing
faces have dimension at most `d - 2 - 2 k`. Put `m = min (2 k) ⌊d / 2⌋`. If `L` has sufficiently
many vertices, then `g_(k+1) ≥ c_k f_(k-1) ^ ((2 k + 2) / (k + 1 + m))` with a constant `c_k > 0`
that depends only on `k`.

* `TopComb.GNumbers.gNumber_le_augFaceCount`: `g_l ≤ f_(k-1)` for `l ≤ k`.
* `TopComb.GNumbers.augFaceCount_le_of_forall_le`: an upper bound for the numbers `f_(j-1)`,
  `j ≤ 2 k`, in which the coefficient of `g_m` depends only on `k`.
* `TopComb.GNumbers.faceGrowthConst`: the constant `c_k`.
* `TopComb.GNumbers.IsSphereInClass.mul_rpow_le_gNumber`: the inequality for
  `f_0 ≥ (k 2 ^ (d + 2)) ^ (3 k + 1) + d + 1`.
* `TopComb.GNumbers.exists_mul_rpow_le_gNumber`: **Theorem 5.4 of arXiv:2604.16905**, with the
  exponents `(2 k + 2) / (3 k + 1)` for `k ≤ d / 4` and `(2 k + 2) / (k + 1 + ⌊d / 2⌋)` for
  `k ≥ d / 4`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.GTheorem TopComb.FaceNumbers

namespace TopComb.GNumbers

universe u v

/-! ### The f-numbers in terms of the g-numbers -/

section Coefficients

variable {n j l k : ℕ}

theorem gfEntry_le_two_pow (n l j : ℕ) : gfEntry n l j ≤ 2 ^ (n + 1) := by
  have h1 : (n + 1 - l).choose (n + 1 - j) ≤ 2 ^ (n + 1) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
  have h2 : ((n + 1 - l).choose (n + 1 - j) : ℤ) ≤ 2 ^ (n + 1) := by exact_mod_cast h1
  rw [gfEntry]
  have := Int.natCast_nonneg (l.choose (n + 1 - j))
  omega

/-- The coefficient of `g_m`, `m = min (2 k) ⌊n / 2⌋`, in the numbers `f_(j-1)` for `j ≤ 2 k` is
bounded in terms of `k`: it is at most one for `n ≥ 4 k`. -/
theorem gfEntry_min_le (hj : j ≤ 2 * k) (hjn : j ≤ n) :
    gfEntry n (min (2 * k) (n / 2)) j ≤ 2 ^ (4 * k + 1) := by
  rcases Nat.lt_or_ge (4 * k) n with h | h
  · rw [min_eq_left (by omega)]
    rcases hj.eq_or_lt with rfl | hj
    · rw [gfEntry_self (by omega)]
      exact one_le_pow₀ one_le_two
    · rw [gfEntry_eq_zero (by omega) hj]
      positivity
  · exact (gfEntry_le_two_pow _ _ _).trans (pow_le_pow_right₀ one_le_two (by omega))

end Coefficients

section Complex

variable {ι : Type*} {L : PreAbstractSimplicialComplex ι} {n j k l : ℕ}

/-- For a complex with symmetric h-vector and nonnegative numbers `g_0, …, g_⌊n/2⌋` one has
`g_l ≤ f_(k-1)` for `l ≤ k` and `l ≤ n / 2`. -/
theorem gNumber_le_augFaceCount (hsymm : ∀ i ≤ n, L.hNumber n (n - i) = L.hNumber n i)
    (h0 : ∀ i, 2 * i ≤ n → 0 ≤ gNumber L n i) (hk : k ≤ n) (hl : l ≤ k) (hln : 2 * l ≤ n) :
    gNumber L n l ≤ L.augFaceCount k := by
  rw [augFaceCount_eq_faceNumbersOfG hsymm hk, faceNumbersOfG]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => gNumber L n i * gfEntry n i k)
    (fun i hi => ?_) (Finset.mem_range.mpr (show l < n / 2 + 1 by omega)))
  · exact le_mul_of_one_le_right (h0 l hln) (gfEntry_pos hln hl hk)
  · have hi' : 2 * i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_nonneg (h0 i hi') (gfEntry_nonneg hi' hk)

/-- **An upper bound for the f-numbers.** Let `m = min (2 k) ⌊n / 2⌋`. For a complex with symmetric
h-vector and nonnegative numbers `g_0, …, g_⌊n/2⌋` such that `g_l ≤ x` for all `l < m` one has
`f_(j-1) ≤ k 2 ^ (n + 2) x + 2 ^ (4 k + 1) g_m` for all `j ≤ 2 k`. The coefficient of `g_m` depends
only on `k`. -/
theorem augFaceCount_le_of_forall_le (hsymm : ∀ i ≤ n, L.hNumber n (n - i) = L.hNumber n i)
    (h0 : ∀ i, 2 * i ≤ n → 0 ≤ gNumber L n i) (hj : j ≤ 2 * k) (hjn : j ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ i < min (2 * k) (n / 2), (gNumber L n i : ℝ) ≤ x) :
    (L.augFaceCount j : ℝ) ≤ k * 2 ^ (n + 2) * x +
      2 ^ (4 * k + 1) * gNumber L n (min (2 * k) (n / 2)) := by
  set m := min (2 * k) (n / 2) with hm
  have h1 : (L.augFaceCount j : ℤ) ≤ ∑ i ∈ Finset.range (m + 1), gNumber L n i * gfEntry n i j := by
    rw [augFaceCount_eq_faceNumbersOfG hsymm hjn, faceNumbersOfG_eq_sum_min]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i hi _ => ?_
    have hi' : 2 * i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_nonneg (h0 i hi') (gfEntry_nonneg hi' hjn)
  have h2 : (L.augFaceCount j : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (gNumber L n i : ℝ) * gfEntry n i j := by exact_mod_cast h1
  have h3 : ∀ i ∈ Finset.range m, (gNumber L n i : ℝ) * gfEntry n i j ≤ x * 2 ^ (n + 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_le_mul (hx i hi') (by exact_mod_cast gfEntry_le_two_pow n i j)
      (by exact_mod_cast gfEntry_nonneg (by omega) hjn) hx0
  have h4 : (gNumber L n m : ℝ) * gfEntry n m j ≤ gNumber L n m * 2 ^ (4 * k + 1) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast gfEntry_min_le hj hjn)
      (by exact_mod_cast h0 m (by omega))
  have h5 : (m : ℝ) ≤ 2 * k := by exact_mod_cast min_le_left (2 * k) (n / 2)
  rw [Finset.sum_range_succ] at h2
  have h6 := Finset.sum_le_card_nsmul _ _ _ h3
  rw [Finset.card_range, nsmul_eq_mul] at h6
  have h7 : (m : ℝ) * (x * 2 ^ (n + 1)) ≤ 2 * k * (x * 2 ^ (n + 1)) :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  calc (L.augFaceCount j : ℝ) ≤ 2 * k * (x * 2 ^ (n + 1)) + gNumber L n m * 2 ^ (4 * k + 1) := by
        linarith
    _ = _ := by ring

end Complex

/-! ### The estimate -/

/-- The factor `16 ^ k (k + 1) (2 (k + 1)!) ^ (2 k)` in the estimates. -/
noncomputable def faceGrowthFactor (k : ℕ) : ℝ :=
  16 ^ k * (k + 1) * (2 * (k + 1).factorial) ^ (2 * k)

/-- The constant `c_k = 1 / (2 ^ (4 k + 2) 16 ^ k (k + 1) (2 (k + 1)!) ^ (2 k))` in the lower bound
for `g_(k+1)` in terms of `f_(k-1)`. -/
noncomputable def faceGrowthConst (k : ℕ) : ℝ := (2 ^ (4 * k + 2) * faceGrowthFactor k)⁻¹

theorem one_le_faceGrowthFactor (k : ℕ) : 1 ≤ faceGrowthFactor k := by
  have h1 : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
  have h2 : (1 : ℝ) ≤ (2 * (k + 1).factorial) ^ (2 * k) := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  have h4 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) h2

theorem faceGrowthConst_pos (k : ℕ) : 0 < faceGrowthConst k :=
  inv_pos.mpr (mul_pos (by positivity) (one_pos.trans_le (one_le_faceGrowthFactor k)))

theorem faceGrowthConst_le_one (k : ℕ) : faceGrowthConst k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_faceGrowthFactor k))

/-- The numerical part of the argument. Let `f = t ^ (k + 1 + m)` with `k + 2 ≤ m ≤ 2 k` and
`t ≥ max 1 B`, let `g` be nonnegative, `x ^ (k + 1) ≤ 2 ^ (k + 1) (k + 1)! g`, and suppose that
`f ^ 2 ≤ 16 ^ k (k + 1) g y` for every number `y = B z + 2 ^ (4 k + 1) x ^ m` such that `f ≤ z` and
`x ^ l ≤ z` for `k + 1 ≤ l < m`. Then `c_k t ^ (2 k + 2) ≤ g`. -/
theorem mul_pow_le_of_forall {k m x : ℕ} {t B g : ℝ} (hkm : k + 2 ≤ m) (hm : m ≤ 2 * k)
    (ht : 1 ≤ t) (htB : B ≤ t) (hg : 0 ≤ g)
    (hx : (x : ℝ) ^ (k + 1) ≤ 2 ^ (k + 1) * (k + 1).factorial * g)
    (h : ∀ z : ℝ, t ^ (k + 1 + m) ≤ z → (∀ l, k + 1 ≤ l → l < m → (x : ℝ) ^ l ≤ z) →
      (t ^ (k + 1 + m)) ^ 2 ≤ g * (16 ^ k * (k + 1) * (B * z + 2 ^ (4 * k + 1) * (x : ℝ) ^ m))) :
    faceGrowthConst k * t ^ (2 * k + 2) ≤ g := by
  by_contra! hlt
  set b : ℝ := 2 * (k + 1).factorial with hb
  have ht0 : 0 < t := one_pos.trans_le ht
  have h1 : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hb1 : 1 ≤ b := by linarith
  have hgt : g ≤ t ^ (2 * k + 2) :=
    hlt.le.trans (mul_le_of_le_one_left (by positivity) (faceGrowthConst_le_one k))
  have hxt : (x : ℝ) ≤ b * t ^ 2 := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (by positivity) (hx.trans ?_)
    calc 2 ^ (k + 1) * (k + 1).factorial * g
        ≤ 2 ^ (k + 1) * (k + 1).factorial ^ (k + 1) * t ^ (2 * k + 2) := by
          gcongr
          exact le_self_pow₀ h1 (Nat.succ_ne_zero k)
      _ = (b * t ^ 2) ^ (k + 1) := by
          rw [hb, mul_pow, mul_pow, ← pow_mul]
          ring_nf
  have hpow : ∀ l ≤ 2 * k, (x : ℝ) ^ l ≤ b ^ (2 * k) * t ^ (2 * l) := by
    intro l hl
    calc (x : ℝ) ^ l ≤ (b * t ^ 2) ^ l := by gcongr
      _ = b ^ l * t ^ (2 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := by
          gcongr
  have h2 := h (b ^ (2 * k) * t ^ (2 * m - 1)) ?_ ?_
  · have h3 : g * (16 ^ k * (k + 1) * (B * (b ^ (2 * k) * t ^ (2 * m - 1)) +
        2 ^ (4 * k + 1) * (x : ℝ) ^ m)) ≤
        g * (faceGrowthFactor k * (t ^ (2 * m - 1) * (B + 2 ^ (4 * k + 1) * t))) := by
      have h4 := hpow m hm
      refine mul_le_mul_of_nonneg_left ?_ hg
      calc _ ≤ 16 ^ k * ((k : ℝ) + 1) * (B * (b ^ (2 * k) * t ^ (2 * m - 1)) +
            2 ^ (4 * k + 1) * (b ^ (2 * k) * t ^ (2 * m))) := by gcongr
        _ = _ := by
          rw [faceGrowthFactor, show 2 * m = 2 * m - 1 + 1 by omega, pow_succ t (2 * m - 1),
            Nat.add_sub_cancel]
          ring
    have h5 : B + 2 ^ (4 * k + 1) * t ≤ 2 ^ (4 * k + 2) * t := by
      have h6 : (1 : ℝ) ≤ 2 ^ (4 * k + 1) := one_le_pow₀ one_le_two
      have h7 : t ≤ 2 ^ (4 * k + 1) * t := le_mul_of_one_le_left ht0.le h6
      calc B + 2 ^ (4 * k + 1) * t ≤ 2 ^ (4 * k + 1) * t + 2 ^ (4 * k + 1) * t := by linarith
        _ = _ := by ring
    have hQ : 0 < faceGrowthFactor k := one_pos.trans_le (one_le_faceGrowthFactor k)
    have h8 : g * (faceGrowthFactor k * (t ^ (2 * m - 1) * (B + 2 ^ (4 * k + 1) * t))) <
        (t ^ (k + 1 + m)) ^ 2 := by
      calc _ ≤ g * (faceGrowthFactor k * (t ^ (2 * m - 1) * (2 ^ (4 * k + 2) * t))) := by gcongr
        _ < faceGrowthConst k * t ^ (2 * k + 2) *
            (faceGrowthFactor k * (t ^ (2 * m - 1) * (2 ^ (4 * k + 2) * t))) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
        _ = (faceGrowthConst k * (2 ^ (4 * k + 2) * faceGrowthFactor k)) *
            (t ^ (2 * k + 2) * t ^ (2 * m - 1 + 1)) := by ring
        _ = _ := by
          rw [faceGrowthConst, inv_mul_cancel₀ (by positivity), one_mul, ← pow_add, ← pow_mul]
          congr 1
          omega
    exact absurd (h2.trans h3) (not_le.mpr h8)
  · calc t ^ (k + 1 + m) ≤ t ^ (2 * m - 1) := pow_le_pow_right₀ ht (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  · intro l _ hl
    refine (hpow l (by omega)).trans ?_
    gcongr
    omega

/-! ### Spheres without large missing faces -/

section Spheres

variable {F : Type u} [Field F] [CharP F 2] {ι : Type v} [DecidableEq ι] [Finite ι]
  {L : PreAbstractSimplicialComplex ι} {k d : ℕ}

/-- **The inequality `g_(k+1) ≥ c_k f_(k-1) ^ ((2 k + 2) / (k + 1 + m))`**, `m = min (2 k) ⌊d / 2⌋`,
with the constant `c_k = faceGrowthConst k`, for the homology spheres `L` of dimension `d - 1` over
a field of characteristic two whose missing faces have dimension at most `d - 2 - 2 k`, where
`k ≥ 2`, `d ≥ 3 (k + 1)` and `f_0 ≥ (k 2 ^ (d + 2)) ^ (3 k + 1) + d + 1`. -/
theorem IsSphereInClass.mul_rpow_le_gNumber (hk : 2 ≤ k) (hd : 3 * (k + 1) ≤ d)
    (hL : IsSphereInClass F (d - 2 - 2 * k) (d - 1) L)
    (hf : (k * 2 ^ (d + 2)) ^ (3 * k + 1) + d + 1 ≤ L.faceCount 0) :
    faceGrowthConst k * (L.faceCount (k - 1) : ℝ) ^
        ((2 * k + 2 : ℝ) / (k + 1 + (min (2 * k) (d / 2) : ℕ))) ≤ gNumber L d (k + 1) := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hL ⊢
  have hsymm : ∀ i ≤ D + 1, L.hNumber (D + 1) (D + 1 - i) = L.hNumber (D + 1) i :=
    fun i hi => hL.isGorensteinStar.hNumber_sub_eq hi
  obtain ⟨g, hg, hgL⟩ := exists_isMSequence_of_isGorensteinStar hL.isGorensteinStar
  have hgL' : ∀ i, 2 * i ≤ D + 1 → gNumber L (D + 1) i = g i := fun i hi => by
    rw [hgL, ite_eq_left hi]
  have h0 : ∀ i, 2 * i ≤ D + 1 → 0 ≤ gNumber L (D + 1) i := fun i hi => by
    rw [hgL' i hi]
    exact Int.natCast_nonneg _
  set m := min (2 * (r + 1)) ((D + 1) / 2) with hm
  have hm1 : r + 1 + 2 ≤ m := by omega
  have hm2 : m ≤ 2 * (r + 1) := min_le_left _ _
  -- the lower bound for `f_(k-1)`
  have hlow : (((r + 1) * 2 ^ (D + 1 + 2)) ^ (3 * (r + 1) + 1) : ℕ) ≤ L.faceCount r := by
    have h1 := gNumber_le_augFaceCount (k := r + 1) (l := 1) hsymm h0 (by omega) (by omega)
      (by omega)
    have h2 := augFaceCount_eq_faceNumbersOfG hsymm (k := 1) (by omega)
    rw [faceNumbersOfG_one (by omega), hgL' 0 (by omega), hg.zero, Nat.cast_one, mul_one] at h2
    rw [augFaceCount_succ] at h1
    have h3 : L.augFaceCount 1 = L.faceCount 0 := augFaceCount_succ L 0
    rw [h3] at h2
    zify at hf ⊢
    push_cast at h2
    linarith
  set B : ℝ := ((r + 1 : ℕ) : ℝ) * 2 ^ (D + 1 + 2) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos r)
    (one_le_pow₀ one_le_two)
  set f : ℝ := (L.faceCount r : ℝ) with hf'
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  have hBf : B ^ (r + 1 + 1 + m) ≤ f := by
    refine (pow_le_pow_right₀ hB1 (show r + 1 + 1 + m ≤ 3 * (r + 1) + 1 by omega)).trans ?_
    rw [hB, hf']
    exact_mod_cast hlow
  -- the root of `f_(k-1)`
  set t : ℝ := f ^ (((r + 1 + 1 + m : ℕ) : ℝ)⁻¹) with ht
  have htp : t ^ (r + 1 + 1 + m) = f := Real.rpow_inv_natCast_pow hf0 (by omega)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hf0 _
  have hBt : B ≤ t := le_of_pow_le_pow_left₀ (show r + 1 + 1 + m ≠ 0 by omega) ht0 (htp ▸ hBf)
  have hexp : f ^ ((2 * ((r + 1 : ℕ) : ℝ) + 2) / ((r + 1 : ℕ) + 1 + (m : ℕ))) =
      t ^ (2 * (r + 1) + 2) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hf0]
    congr 1
    push_cast
    rw [div_eq_inv_mul]
  rw [hexp, hgL' (r + 1 + 1) (by omega), Int.cast_natCast]
  obtain ⟨x, hx, hxl⟩ := exists_pow_le_of_isMSequence hg (a := r + 1 + 1) (by omega)
  refine mul_pow_le_of_forall (x := x) hm1 hm2 (hB1.trans hBt) hBt
    (Nat.cast_nonneg _) (by exact_mod_cast hx) fun z hz1 hz2 => ?_
  rw [htp] at hz1 ⊢
  have hz0 : 0 ≤ z := hf0.trans hz1
  -- the upper bounds for the f-numbers
  have hup : ∀ j ∈ Finset.Icc r (2 * r + 1),
      (L.faceCount j : ℝ) ≤ B * z + 2 ^ (4 * (r + 1) + 1) * (x : ℝ) ^ m := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have h1 := augFaceCount_le_of_forall_le (k := r + 1) (j := j + 1) hsymm h0 (by omega)
      (by omega) hz0 fun i hi => ?_
    · rw [augFaceCount_succ, ← hm, hgL' m (by omega), Int.cast_natCast] at h1
      refine h1.trans ?_
      gcongr
      exact_mod_cast hxl m (by omega)
    · rw [← hm] at hi
      rcases Nat.lt_or_ge (r + 1) i with h2 | h2
      · rw [hgL' i (by omega), Int.cast_natCast]
        exact le_trans (by exact_mod_cast hxl i h2) (hz2 i h2 hi)
      · refine le_trans ?_ hz1
        have h3 := gNumber_le_augFaceCount hsymm h0 (k := r + 1) (l := i) (by omega) h2 (by omega)
        rw [augFaceCount_succ] at h3
        rw [hf']
        exact_mod_cast h3
  have hsum := Finset.sum_le_card_nsmul _ _ _ hup
  rw [Nat.card_Icc, nsmul_eq_mul, show 2 * r + 1 + 1 - r = r + 1 + 1 by omega] at hsum
  -- Turán's bound
  have hind := hL.indepNum_faceGraph_le_gNumber (q := r + 1) (i := r + 1 + 1) (by omega) (by omega)
    (by omega)
  rw [hgL' (r + 1 + 1) (by omega)] at hind
  have hT := (sq_faceCount_le_indepNum_mul L r).trans
    (Nat.mul_le_mul_right _ (Nat.cast_le.mp hind))
  have hT' : f ^ 2 ≤ g (r + 1 + 1) *
      (16 ^ (r + 1) * ∑ j ∈ Finset.Icc r (2 * r + 1), (L.faceCount j : ℝ)) := by
    rw [hf']
    exact_mod_cast hT
  refine hT'.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hsum.trans (le_of_eq ?_)) (by positivity)
  push_cast
  ring

/-- **A lower bound for `g_(k+1)` in terms of `f_(k-1)`** (Theorem 5.4 of arXiv:2604.16905). For
every `k ≥ 2` there is a constant `c > 0`, depending only on `k`, such that for every
`d ≥ 3 (k + 1)` there is a number `N`, depending only on `k` and `d`, with the following property.
Let `L` be a homology sphere of dimension `d - 1` over a field of characteristic two, for example
the field with two elements, whose missing faces have dimension at most `d - 2 - 2 k`. If `L` has at
least `N` vertices, then
* `g_(k+1) ≥ c f_(k-1) ^ ((2 k + 2) / (3 k + 1))` if `k ≤ d / 4`, and
* `g_(k+1) ≥ c f_(k-1) ^ ((2 k + 2) / (k + 1 + ⌊d / 2⌋))` if `k ≥ d / 4`.

The condition on `L` is that `L` belongs to the class `S(d - 2 - 2 k, d - 1)`; `d` is the dimension
of `L` plus one. The paper asks for sufficiently many vertices. Here the bound `N` does not depend
on the field, the set of vertices and `L`. The numbers `c = faceGrowthConst k` and
`N = (k 2 ^ (d + 2)) ^ (3 k + 1) + d + 1` suffice. -/
theorem exists_mul_rpow_le_gNumber {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 * (k + 1) ≤ d → ∃ N : ℕ,
      ∀ (F : Type u) [Field F] [CharP F 2] (ι : Type v) [DecidableEq ι] [Finite ι]
        (L : PreAbstractSimplicialComplex ι),
        IsSphereInClass F (d - 2 - 2 * k) (d - 1) L → N ≤ L.faceCount 0 →
          ((k : ℝ) ≤ d / 4 →
            c * (L.faceCount (k - 1) : ℝ) ^ ((2 * k + 2 : ℝ) / (3 * k + 1)) ≤
              gNumber L d (k + 1)) ∧
          ((d : ℝ) / 4 ≤ k →
            c * (L.faceCount (k - 1) : ℝ) ^ ((2 * k + 2 : ℝ) / (k + 1 + (d / 2 : ℕ))) ≤
              gNumber L d (k + 1)) := by
  refine ⟨faceGrowthConst k, faceGrowthConst_pos k, fun d hd =>
    ⟨(k * 2 ^ (d + 2)) ^ (3 * k + 1) + d + 1, fun F _ _ ι _ _ L hL hf => ?_⟩⟩
  have h := hL.mul_rpow_le_gNumber hk hd hf
  constructor
  · intro hkd
    have h1 : 4 * k ≤ d := by
      rw [le_div_iff₀ (by norm_num)] at hkd
      rw [mul_comm]
      exact_mod_cast hkd
    rw [min_eq_left (by omega)] at h
    rwa [show (3 * k + 1 : ℝ) = k + 1 + (2 * k : ℕ) by push_cast; ring]
  · intro hkd
    have h1 : d ≤ 4 * k := by
      rw [div_le_iff₀ (by norm_num)] at hkd
      rw [mul_comm]
      exact_mod_cast hkd
    rwa [min_eq_right (by omega)] at h

end Spheres

end TopComb.GNumbers
