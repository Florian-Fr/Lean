module

public import TopComb.WreathSquare.TotalClass
public import TopComb.WreathSquare.PowerProducts
public import TopComb.WreathSquare.TowerClasses

/-!
# The converse of the Key Lemma

The Key Lemma (`TopComb.WreathSquare.KeyLemma`, `TopComb.WreathSquare.TowerClasses`) gives a
condition on binomial coefficients for which the component of the top degree `k (2^m - 1)` of the
total Stiefel–Whitney class of the virtual bundle `N ξ ⊕ r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]` over
`WreathTower k m` is not zero. Here the condition is shown to be necessary.

* `ProjectionBundle.HasRank.cup_normalizedSW_eq_zero`: the class `f^k u_{2n}(E)` is the component of
  `f^k w(S²E)`, and it is `f^k P(w_n(E))` for `k ≥ 1`. Hence it vanishes if `w_n(E) = 0`.
* `WreathTower.totalSW_pow_mul_prod_apply_ne_zero_iff` and
  `WreathTower.bundlePow_mul_lineProduct_apply_ne_zero_iff`: the component of the top degree is not
  zero if and only if the binomial coefficients
  `C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)` are odd for all
  `i = 1, …, m`.

This is Remark 6.7 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, with the condition
for all `i ≤ m`, which the induction uses.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.WreathSquare

namespace TopComb

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r n k q : ℕ}

/-- The class `f^k u(E)` is `f^k w(S²E)`, since `f^k (1 + f) = f^k`. -/
theorem HasRank.firstClass_pow_mul_normalizedSW (hr : E.HasRank r) (n k : ℕ) :
    cls 1 (firstClass X k) ^ k * hr.normalizedSW n k =
      cls 1 (firstClass X k) ^ k * (hr.wreath k).totalSW := by
  have h1 : oneAddUnit _ (isNilpotent_firstClass X k) ∈
      MulAction.stabilizer (HRing (WreathSquare X k))ˣ (cls 1 (firstClass X k) ^ k) := by
    rw [MulAction.mem_stabilizer_iff, Units.smul_def, smul_eq_mul, coe_oneAddUnit, add_mul, one_mul,
      ← pow_succ', firstClass_pow_eq_zero (Nat.lt_succ_self k), add_zero]
  have h2 := MulAction.mem_stabilizer_iff.1 (zpow_mem h1 ((n : ℤ) - r))
  rw [Units.smul_def, smul_eq_mul] at h2
  rw [normalizedSW, mul_left_comm, mul_comm (cls 1 _ ^ k), h2, mul_comm]

/-- The class `f^k w(S²E)` is `∑_r P(w_r(E)) f^k` for `k ≥ 1`. -/
theorem HasRank.firstClass_pow_mul_totalSW_wreath (hr : E.HasRank r) (hk : 1 ≤ k) :
    cls 1 (firstClass X k) ^ k * (hr.wreath k).totalSW =
      ∑ i ∈ Finset.range (r + 1),
        cls (2 * i) (powerOp k (hr.sw i)) * cls 1 (firstClass X k) ^ k := by
  have h1 (b : HRing (X × X)) : cls 1 (firstClass X k) ^ k * transferProd X k b = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ, mul_assoc]
    exact (congrArg _ (firstClass_mul_transferClass 0 b)).trans (mul_zero _)
  have h2 (l : ℕ) : cls 1 (firstClass X k) ^ k * (1 + cls 1 (firstClass X k)) ^ l =
      cls 1 (firstClass X k) ^ k := by
    induction l with
    | zero => rw [pow_zero, mul_one]
    | succ l ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_add, mul_one, ← pow_succ,
        firstClass_pow_eq_zero (Nat.lt_succ_self k), add_zero]
  rw [hr.totalSW_wreath, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_zero, zero_add]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, h2]
  · intro s _
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ h1 _

/-- **The class `f^k u_{2n}(E)`** vanishes for `k ≥ 1` if `w_n(E) = 0`. -/
theorem HasRank.cup_normalizedSW_eq_zero (hr : E.HasRank r) (hk : 1 ≤ k) (hq : k + 2 * n = q)
    (hw : hr.sw n = 0) :
    cup hq (mono (firstClass X k) k) (hr.normalizedSW n k (2 * n)) = 0 := by
  have h1 : (cls k (mono (firstClass X k) k) * hr.normalizedSW n k) q =
      cup hq (mono (firstClass X k) k) (hr.normalizedSW n k (2 * n)) := by
    rw [mul_apply_antidiagonal, Finset.sum_eq_single ⟨(k, 2 * n), Finset.mem_antidiagonal.2 hq⟩]
    · rw [cls_apply_same]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      have ha : k ≠ a := by
        rintro rfl
        have := Finset.mem_antidiagonal.1 hab
        exact hne (Subtype.ext (Prod.ext rfl (by dsimp only; omega)))
      rw [cls_apply_ne ha.symm, map_zero, LinearMap.zero_apply]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← h1, cls_mono, hr.firstClass_pow_mul_normalizedSW, hr.firstClass_pow_mul_totalSW_wreath hk,
    DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← cls_mono, cls_mul rfl]
  by_cases hi : i = n
  · rw [hi, hw, powerOp_zero, map_zero, LinearMap.zero_apply, map_zero]
    rfl
  · exact cls_apply_ne (by omega) _

/-- **The converse of the induction step of the Key Lemma.** Let `X` be a compact Euclidean
neighbourhood retract with `Hⁱ(X; 𝔽₂) = 0` for `i > n`, and let `E` be a bundle of rank `r`. If the
class of degree `k + 2n` of `S²E ⊕ c σ` is not zero, where `σ` is the line bundle of the double
cover, then `C(r - n + c, k)` is odd, and `w_n(E) ≠ 0` if `k ≥ 1`. -/
theorem HasRank.odd_and_sw_ne_zero_of_totalSW_wreath [CompactSpace X] (hr : E.HasRank r)
    (h : IsEuclideanNeighborhoodRetract X) (hX : ∀ i, n < i → Subsingleton (H X i)) (hk : 1 ≤ k)
    {c m : ℕ} (hm : m + n = r + c) (hq : k + 2 * n = q)
    (hne : ((hr.wreath k).totalSW * (1 + cls 1 (firstClass X k)) ^ c) q ≠ 0) :
    Odd (m.choose k) ∧ hr.sw n ≠ 0 := by
  rw [hr.totalSW_wreath_mul_pow_apply h hX k hm hq] at hne
  refine ⟨ZMod.natCast_ne_zero_iff_odd.1 (left_ne_zero_of_smul hne), fun hw ↦ ?_⟩
  exact right_ne_zero_of_smul hne (hr.cup_normalizedSW_eq_zero hk hq hw)

end ProjectionBundle

namespace WreathTower

open ProjectionBundle

/-- **The Key Lemma as an equivalence**, for natural numbers `N` and `r₁, …, r_m`. The component of
the top degree `k (2^m - 1)` of `w(ξ)^N w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}` is not zero if and only if for
all `i = 1, …, m` the binomial coefficient
`C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)` is odd, where the first
number is given as `a i`. This is Remark 6.7 of arXiv:2004.12350 with the condition for all
`i ≤ m`. -/
theorem totalSW_pow_mul_prod_apply_ne_zero_iff (k N : ℕ) (r a : ℕ → ℕ) (m : ℕ)
    (ha : ∀ i < m, a (i + 1) + topDegree k i = sumRank N r i + r (i + 1)) :
    ((hasRank_bundle k m).totalSW ^ N *
      ∏ j : Fin m, (hasRank_lineBundle k j.2).totalSW ^ r (m - j)) (topDegree k m) ≠ 0 ↔
    ∀ i < m, Odd ((a (i + 1)).choose k) := by
  refine ⟨?_, totalSW_pow_mul_prod_apply_ne_zero k N r a m ha⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun _ i _ ↦ by rw [Nat.choose_zero_right]; exact odd_one
  induction m with
  | zero => exact fun _ i hi ↦ absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro hne
    have h := (((hasRank_bundle k m).isWreathPair k).pow N).mul
      (IsWreathPair.prod (Finset.univ : Finset (Fin m)) fun j _ ↦
        ((hasRank_lineBundle k (m := m) j.2).isWreathPair k).pow (r (m - j)))
    rw [← sumRank_eq] at h
    obtain ⟨V, _, _, _, E, hr, h1, h2⟩ := h
    have h4 : @Eq (HRing (WreathTower k (m + 1)))
        ((hasRank_bundle k (m + 1)).totalSW ^ N * ∏ j : Fin (m + 1),
          (hasRank_lineBundle k j.2).totalSW ^ r (m + 1 - j))
        (((hasRank_bundle k m).wreath k).totalSW ^ N * (∏ j : Fin m,
          ((hasRank_lineBundle k j.2).wreath k).totalSW ^ r (m - j)) *
            ((1 : HRing (WreathSquare (WreathTower k m) k)) +
              cls 1 (firstClass (WreathTower k m) k)) ^ r (m + 1)) := by
      rw [Fin.prod_univ_succ, totalSW_bundle_succ, mul_comm (_ ^ r (m + 1 - _)), ← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)) ?_
      · exact congrArg₂ (fun (z : HRing (WreathTower k (m + 1))) (n : ℕ) ↦ z ^ n)
          (totalSW_lineBundle_succ k j.2 j.succ.2) (congrArg r (Nat.add_sub_add_right m 1 j))
      · exact congrArg (· ^ _) (totalSW_lineBundle_zero k m m.succ_pos)
    rw [h4, ← h2] at hne
    obtain ⟨h5, h6⟩ := hr.odd_and_sw_ne_zero_of_totalSW_wreath (isEuclideanNeighborhoodRetract k m)
      (subsingleton_cohomology k m) hk (ha m (by omega)) (add_two_mul_topDegree k m) hne
    rw [← HasRank.totalSW_apply, h1] at h6
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (fun i hi ↦ ha i (by omega)) h6 i hi
    · exact h5

/-- **The Key Lemma as an equivalence**, for an integer `N` and natural numbers `r₁, …, r_m`. The
component of degree `k (2^m - 1)` of `w(ξ)^N w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}`, the total class of the
virtual bundle `N ξ ⊕ r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]` over `WreathTower k m`, is not zero if and only if for
all `i = 1, …, m` the binomial coefficient
`C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)` is odd. (In the condition
`i` stands for `i - 1`.)

This is Remark 6.7 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for `d = k + 1` and
`N = -ℓ`, with the condition for all `i ≤ m`, which the induction uses. -/
theorem bundlePow_mul_lineProduct_apply_ne_zero_iff (k : ℕ) (N : ℤ) (r : ℕ → ℕ) (m : ℕ) :
    (bundlePow k m N * lineProduct k m r) (topDegree k m) ≠ 0 ↔
      ∀ i < m, Odd (Ring.choose (N * 2 ^ i + ∑ j ∈ Finset.Icc 1 i, (r j : ℤ) * 2 ^ (i - j) +
        r (i + 1) - topDegree k i) k) := by
  -- replace `N` by the natural number `N + 2^s` for a large `s`
  obtain ⟨s, h3⟩ : ∃ s, N.natAbs + topDegree k m + k < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
  have h2 : k < 2 ^ s := by omega
  have hs : (2 : ℤ) ^ s = ((2 ^ s : ℕ) : ℤ) := by push_cast; rfl
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ s := ⟨_, rfl⟩
  rw [← hP] at h3 hs
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = N + 2 ^ s :=
    ⟨(N + P).toNat, by rw [hs]; exact Int.toNat_of_nonneg (by omega)⟩
  have h6 : topDegree k m ≤ M := by
    rw [hs] at hM
    omega
  have hu : bundlePow k m N = (hasRank_bundle k m).totalSW ^ M := by
    have h4 : bundleUnit k m ^ P = 1 := by
      rw [hP]
      exact (hasRank_bundle k m).totalSWUnit_pow_two_pow (subsingleton_cohomology k m) (by omega)
    rw [← bundlePow_natCast, bundlePow, bundlePow, hM, hs, zpow_add, zpow_natCast _ P, h4, mul_one]
  have hle : ∀ i < m, topDegree k i ≤ sumRank M r i + r (i + 1) := fun i hi ↦ by
    have h5 : topDegree k i ≤ topDegree k m :=
      Nat.mul_le_mul_left k (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hi.le) 1)
    have h7 : M ≤ M * 2 ^ i := Nat.le_mul_of_pos_right M (Nat.two_pow_pos i)
    rw [sumRank]
    omega
  rw [hu]
  refine (totalSW_pow_mul_prod_apply_ne_zero_iff k M r
    (fun i ↦ sumRank M r (i - 1) + r i - topDegree k (i - 1)) m
    fun i hi ↦ Nat.sub_add_cancel (hle i hi)).trans (forall₂_congr fun i hi ↦ ?_)
  have h9 : ((sumRank M r i + r (i + 1) - topDegree k i : ℕ) : ℤ) =
      N * 2 ^ i + ∑ j ∈ Finset.Icc 1 i, (r j : ℤ) * 2 ^ (i - j) + r (i + 1) - topDegree k i +
        2 ^ s * 2 ^ i := by
    rw [Nat.cast_sub (hle i hi), sumRank]
    push_cast
    rw [hM]
    ring
  rw [← odd_intChoose_add_two_pow_mul_iff _ (2 ^ i) h2, ← h9, Ring.choose_natCast]
  exact (Int.odd_natCast _).symm

end WreathTower

end TopComb
