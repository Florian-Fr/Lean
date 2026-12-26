module

public import Mathlib.LinearAlgebra.Lagrange
public import TopComb.Arrangement.Zaslavsky.Regions
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Arrangements in general position

A family of affine hyperplanes in a vector space of dimension `n` is in general position if any
`k ≤ n` of them meet in an affine subspace of dimension `n - k`, and any `n + 1` have no common
point. Then the characteristic polynomial of `m` hyperplanes is `∑ (-1) ^ k C(m, k) t ^ (n - k)`,
and Zaslavsky's theorem gives

* `AffineArrangement.IsGeneralPosition.ncard_regions`: **the number of regions is
  `∑_{k ≤ n} C(m, k)`**; for `n = 2` and `n = 3` these are the lazy caterer's numbers and the cake
  numbers;
* `AffineArrangement.IsGeneralPosition.ncard_boundedRegions`: the number of relatively bounded
  regions is `C(m - 1, n)`.

The hyperplanes `{x | x₀ + x₁ a + ⋯ + x_{n-1} a ^ (n - 1) + a ^ n = 0}` for different numbers `a`
are in general position (`AffineArrangement.isGeneralPosition_momentForm`), so such families exist
in every dimension and with every number of hyperplanes.

## References

* L. Schläfli, *Theorie der vielfachen Kontinuität*, Denkschr. Schweiz. naturf. Ges. 38 (1901).
* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

section Field

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **General position**: any `k ≤ dim V` of the hyperplanes meet in a subspace of codimension `k`,
and more than `dim V` of them have no common point. -/
def IsGeneralPosition (f : ι → V →ᵃ[K] K) : Prop :=
  ∀ t : Finset ι, (t.card ≤ finrank K V → (flat f ⊤ t : Set V).Nonempty ∧
    finrank K (flat f ⊤ t).direction + t.card = finrank K V) ∧
      (finrank K V < t.card → ¬(flat f ⊤ t : Set V).Nonempty)

variable [Fintype ι] {f : ι → V →ᵃ[K] K}

/-- The characteristic polynomial of an arrangement in general position. -/
theorem IsGeneralPosition.charPoly_eq (hf : IsGeneralPosition f) :
    charPoly f = ∑ k ∈ Finset.range (finrank K V + 1),
      ((-1) ^ k * (Fintype.card ι).choose k : ℤ[X]) * X ^ (finrank K V - k) := by
  classical
  have h : charPoly f = ∑ t ∈ (Finset.univ : Finset ι).powerset, if t.card ≤ finrank K V then
      (-1) ^ t.card * X ^ (finrank K V - t.card) else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.card ≤ finrank K V
    · obtain ⟨h1, h2⟩ := (hf t).1 h
      rw [ite_eq_left h, ite_eq_left h1, ← h2, Nat.add_sub_cancel]
    · rw [ite_eq_right h, ite_eq_right ((hf t).2 (not_le.1 h))]
  rw [h, Finset.sum_powerset_apply_card (fun k => if k ≤ finrank K V then
    ((-1) ^ k * X ^ (finrank K V - k) : ℤ[X]) else 0), Finset.card_univ]
  have h2 : ∀ N, Fintype.card ι ≤ N → finrank K V ≤ N → ∀ g : ℕ → ℤ[X],
      (∑ k ∈ Finset.range (Fintype.card ι + 1), (Fintype.card ι).choose k •
        (if k ≤ finrank K V then g k else 0)) =
      ∑ k ∈ Finset.range (finrank K V + 1), (Fintype.card ι).choose k • g k := by
    intro N h1 h2 g
    simp only [smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (s₁ := Finset.filter _ _) (fun k hk => ?_) fun k hk hk' => ?_)
    · rw [Finset.mem_filter] at hk
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hk.2)
    · have : Fintype.card ι < k := by
        by_contra h
        exact hk' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩)
      rw [Nat.choose_eq_zero_of_lt this, zero_smul]
  rw [h2 _ (le_max_left _ _) (le_max_right _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

variable (K) in
/-- The affine form `x ↦ x₀ + x₁ a + ⋯ + x_{n-1} a ^ (n - 1) + a ^ n` on `K ^ n`: the value at `a`
of the monic polynomial of degree `n` with the lower coefficients `x`. -/
noncomputable def momentForm (n : ℕ) (a : K) : (Fin n → K) →ᵃ[K] K :=
  ((Polynomial.leval a).comp ((degreeLT K n).subtype.comp
    (degreeLTEquiv K n).symm.toLinearMap)).toAffineMap + AffineMap.const K _ (a ^ n)

theorem momentForm_apply {n : ℕ} {a : K} {x : Fin n → K} :
    momentForm K n a x = ((X ^ n + ((degreeLTEquiv K n).symm x : K[X])).eval a) := by
  simp [momentForm, add_comm]

/-- **The hyperplanes of the forms `x ↦ x₀ + x₁ a + ⋯ + x_{n-1} a ^ (n - 1) + a ^ n`, for different
numbers `a`, are in general position.** -/
theorem isGeneralPosition_momentForm {ι : Type*} (n : ℕ) {a : ι → K} (ha : Function.Injective a) :
    IsGeneralPosition fun i => momentForm K n (a i) := by
  classical
  intro t
  rw [finrank_fin_fun]
  constructor
  · intro ht
    let e : (Fin n → K) →ₗ[K] t → K := LinearMap.pi fun i => (momentForm K n (a i)).linear
    have he : ∀ v i, e v i = ((degreeLTEquiv K n).symm v : K[X]).eval (a i) := fun v i => by
      simp [e, momentForm]
    have hsurj : Function.Surjective e := fun y => by
      let p := Lagrange.interpolate t a fun i => if h : i ∈ t then y ⟨i, h⟩ else 0
      have hp : p ∈ degreeLT K n := mem_degreeLT.2
        ((Lagrange.degree_interpolate_lt _ ha.injOn).trans_le (by exact_mod_cast ht))
      refine ⟨degreeLTEquiv K n ⟨p, hp⟩, funext fun i => ?_⟩
      rw [he, LinearEquiv.symm_apply_apply]
      simp only [p]
      rw [Lagrange.eval_interpolate_at_node _ ha.injOn i.2, dite_eq_left i.2]
    obtain ⟨x, hx⟩ := hsurj fun i => -(a i) ^ n
    have hx' : x ∈ flat (fun i => momentForm K n (a i)) ⊤ t := by
      refine mem_flat.2 ⟨AffineSubspace.mem_top K _ x, fun i hi => ?_⟩
      have h := congrFun hx ⟨i, hi⟩
      rw [he] at h
      rw [momentForm_apply, eval_add, h, eval_pow, eval_X, add_neg_cancel]
    refine ⟨⟨x, hx'⟩, ?_⟩
    have h : (flat (fun i => momentForm K n (a i)) ⊤ t).direction = LinearMap.ker e := by
      ext v
      rw [mem_direction_flat hx', LinearMap.mem_ker, funext_iff]
      simp [e]
    have h1 := e.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_coe, finrank_fin_fun] at h1
    rw [h]
    omega
  · rintro ht ⟨x, hx⟩
    have h1 : (X ^ n + ((degreeLTEquiv K n).symm x : K[X])).degree = (n : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
      rw [degree_X_pow]
      exact mem_degreeLT.1 ((degreeLTEquiv K n).symm x).2
    have h2 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := t) (v := a)
      (f := X ^ n + ((degreeLTEquiv K n).symm x : K[X])) ha.injOn
      (by rw [h1]; exact_mod_cast ht) fun i hi => by
        rw [← momentForm_apply]
        exact (mem_flat.1 hx).2 i hi
    rw [h2, degree_zero] at h1
    simp at h1

end Field

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] [Fintype ι] {f : ι → V →ᵃ[K] K}

/-- **The number of regions of `m` hyperplanes in general position** in dimension `n` is
`∑_{k ≤ n} C(m, k)`. -/
theorem IsGeneralPosition.ncard_regions (hf : IsGeneralPosition f) :
    (regions f).ncard = ∑ k ∈ Finset.range (finrank K V + 1), (Fintype.card ι).choose k := by
  have h := AffineArrangement.ncard_regions f
  rw [hf.charPoly_eq, eval_finsetSum, Finset.mul_sum] at h
  zify
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [hj, Nat.add_sub_cancel_left]
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_natCast, eval_X]
  rw [pow_add]
  have h1 : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h2 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination ((Fintype.card ι).choose k : ℤ) * ((-1 : ℤ) ^ j * (-1) ^ j) * h1 +
    ((Fintype.card ι).choose k : ℤ) * h2

/-- **The number of relatively bounded regions of `m ≥ 1` hyperplanes in general position** in
dimension `n` is `C(m - 1, n)`. For `m ≥ n` the arrangement is essential, and these are the bounded
regions. -/
theorem IsGeneralPosition.ncard_boundedRegions (hf : IsGeneralPosition f) [Nonempty ι] :
    (boundedRegions f).ncard = (Fintype.card ι - 1).choose (finrank K V) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  rw [ncard_boundedRegions_eq_natAbs, hf.charPoly_eq, eval_finsetSum, hm, Nat.succ_sub_one]
  have h := Int.alternating_sum_range_choose_eq_choose (n := m) (m := finrank K V)
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_natCast, eval_X, one_pow, mul_one]
  rw [h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast]

end TopComb.AffineArrangement
