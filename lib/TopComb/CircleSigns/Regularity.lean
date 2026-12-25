module

public import TopComb.CircleSigns.Contribution
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Poles of the contribution of a fixed component

The contribution `R_F(s)` of a component of the fixed set, with `s` the variable of the field
`k(s)`, is a rational function whose poles are roots of unity and which vanishes at infinity. A sum
of such functions vanishes as soon as its Laurent expansions at the roots of unity have no principal
part.

* `TopComb.CircleSigns.laurentEval s`: the homomorphism `k(s) → k((u))` for a nonconstant Laurent
  series `s`;
* `ratContribution`: the contribution as an element of `k(s)`;
* `contribution_mem_range`: its expansion at `z` is a power series, if `z^{2m} ≠ 1` for the weights;
* `exists_contribution_laurentX`: its expansions at `0` and `∞` are power series without constant
  term;
* `ratFunc_eq_zero`: a rational function without poles that vanishes at infinity is zero.
-/

noncomputable section

open PowerSeries TensorProduct LaurentSeries

namespace TopComb.CircleSigns

universe u

/-! ### Laurent expansions of rational functions -/

section Laurent

variable (k : Type u) [Field k]

/-- The inclusion of the power series into the Laurent series, as a homomorphism of algebras. -/
def laurentHom : k⟦X⟧ →ₐ[k] k⸨X⸩ :=
  { HahnSeries.ofPowerSeries ℤ k with commutes' := fun _ ↦ rfl }

variable {k}

theorem laurentHom_apply (f : k⟦X⟧) : laurentHom k f = (f : k⸨X⸩) := rfl

theorem laurentHom_injective : Function.Injective (laurentHom k) :=
  HahnSeries.ofPowerSeries_injective

theorem algebraMap_laurent (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c :=
  HahnSeries.ofPowerSeries_C c

theorem coeff_algebraMap_mul (c : k) (x : k⸨X⸩) (n : ℤ) :
    (algebraMap k k⸨X⸩ c * x).coeff n = c * x.coeff n := by
  rw [algebraMap_laurent, HahnSeries.C_mul_eq_smul]
  rfl

variable [IsAlgClosed k]

theorem transcendental_of_notMem_range {s : k⸨X⸩} (hs : ∀ c : k, s ≠ algebraMap k _ c) :
    Function.Injective (Polynomial.aeval s : Polynomial k →ₐ[k] k⸨X⸩) := by
  refine transcendental_iff_injective.1 fun h ↦ ?_
  have h1 : IsIntegral k s := h.isIntegral
  let _ : Algebra.IsIntegral k (integralClosure k k⸨X⸩) := inferInstance
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k k⸨X⸩)).2 ⟨s, h1⟩
  exact hs c (congrArg Subtype.val hc).symm

/-- The Laurent expansion `f(s)` of a rational function `f`, for a nonconstant Laurent series
`s`. -/
def laurentEval (s : k⸨X⸩) (hs : ∀ c : k, s ≠ algebraMap k _ c) : RatFunc k →ₐ[k] k⸨X⸩ :=
  RatFunc.liftAlgHom (Polynomial.aeval s) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_of_notMem_range hs))

theorem laurentEval_algebraMap (s : k⸨X⸩) (hs : ∀ c : k, s ≠ algebraMap k _ c)
    (p : Polynomial k) :
    laurentEval s hs (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval s p := by
  have h := RatFunc.liftAlgHom_apply_div' (φ := Polynomial.aeval s)
    (hφ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_of_notMem_range hs)) p 1
  rw [map_one, map_one, div_one] at h
  exact h.trans (by rw [map_one]; exact div_one _)

theorem laurentEval_X (s : k⸨X⸩) (hs : ∀ c : k, s ≠ algebraMap k _ c) :
    laurentEval s hs RatFunc.X = s := by
  rw [← RatFunc.algebraMap_X, laurentEval_algebraMap, Polynomial.aeval_X]

/-- **A rational function without poles that vanishes at infinity is zero.** For every `z` let `s_z`
be a power series with constant term `z`; if all the expansions of `f` at the `s_z` are power
series, and the expansion at `u⁻¹` is a power series without constant term, then `f = 0`. -/
theorem ratFunc_eq_zero (f : RatFunc k)
    (h : ∀ z : k, ∃ (s : k⟦X⟧) (hs : ∀ c : k, laurentHom k s ≠ algebraMap k _ c),
      constantCoeff s = z ∧ laurentEval _ hs f ∈ (laurentHom k).range)
    (hinf : ∃ (s : k⸨X⸩) (hs : ∀ c : k, s ≠ algebraMap k _ c), s * laurentHom k X = 1 ∧
      ∃ g : k⟦X⟧, laurentEval s hs f = laurentHom k (X * g)) : f = 0 := by
  have hq0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hdeg : f.denom.degree = 0 := by
    by_contra hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f.denom hd
    obtain ⟨s, hs, hsz, g, hg⟩ := h z
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
    have h1 := congrArg (Polynomial.aeval (laurentHom k s)) hab
    have h2 : laurentEval _ hs f * Polynomial.aeval (laurentHom k s) f.denom =
        Polynomial.aeval (laurentHom k s) f.num := by
      rw [← laurentEval_algebraMap _ hs, ← laurentEval_algebraMap _ hs, ← map_mul]
      exact congrArg _ ((div_eq_iff (RatFunc.algebraMap_ne_zero hq0)).1
        (RatFunc.num_div_denom f)).symm
    have h3 : (Polynomial.aeval s a * g + Polynomial.aeval s b) * Polynomial.aeval s f.denom =
        1 := by
      refine laurentHom_injective ?_
      rw [map_add, map_mul, map_mul, map_one] at h1
      simp only [map_mul, map_add, map_one, ← Polynomial.aeval_algHom_apply]
      rw [← h1, ← h2, ← hg]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    have h4 := congrArg (constantCoeff (R := k)) h3
    have h5 : constantCoeff (Polynomial.aeval s f.denom) = f.denom.eval z := by
      have h6 := Polynomial.hom_eval₂ f.denom (algebraMap k k⟦X⟧) (constantCoeff (R := k)) s
      rw [Polynomial.aeval_def, h6, hsz, Polynomial.eval₂_eq_eval_map]
      congr 1
      convert Polynomial.map_id
      ext x
      simp
    rw [map_mul, h5, hz.eq_zero, mul_zero, map_one] at h4
    exact zero_ne_one h4
  obtain ⟨p, hp⟩ : ∃ p : Polynomial k, f = algebraMap _ _ p := by
    have h1 := RatFunc.monic_denom f
    have h2 : f.denom = 1 := by
      rw [Polynomial.eq_C_of_degree_eq_zero hdeg] at h1 ⊢
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at h1
      rw [h1, Polynomial.C_1]
    refine ⟨f.num, ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom f, h2, map_one, div_one]
  obtain ⟨s, hs, hsX, g, hg⟩ := hinf
  rw [hp, laurentEval_algebraMap] at hg
  have hs1 : s = HahnSeries.single (-1 : ℤ) (1 : k) := by
    have h1 : laurentHom k X = HahnSeries.single (1 : ℤ) (1 : k) := HahnSeries.ofPowerSeries_X
    have h2 : HahnSeries.single (-1 : ℤ) (1 : k) * laurentHom k X = 1 := by
      rw [h1, HahnSeries.single_mul_single]; simp
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hsX) (hsX.trans h2.symm)
  suffices p = 0 by rw [hp, this, map_zero]
  ext n
  have h1 : (Polynomial.aeval s p).coeff (-(n : ℤ)) =
      (laurentHom k (X * g)).coeff (-(n : ℤ)) := congrArg (fun x : k⸨X⸩ ↦ x.coeff _) hg
  have h2 : (laurentHom k (X * g)).coeff (-(n : ℤ)) = 0 := by
    rw [laurentHom_apply, PowerSeries.coeff_coe]
    split_ifs with h3
    · rfl
    · have h4 : (-(n : ℤ)).natAbs = 0 := by omega
      rw [h4]; simp
  have h3 : (Polynomial.aeval s p).coeff (-(n : ℤ)) = p.coeff n := by
    rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single n]
    · rw [hs1, HahnSeries.single_pow, Algebra.smul_def, coeff_algebraMap_mul]
      simp
    · intro i _ hi
      rw [hs1, HahnSeries.single_pow, Algebra.smul_def, coeff_algebraMap_mul,
        HahnSeries.coeff_single_of_ne,
        mul_zero]
      simpa using fun h ↦ hi h.symm
    · intro hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn),
        Algebra.smul_def, coeff_algebraMap_mul, zero_mul]
  rw [Polynomial.coeff_zero, ← h3, h1, h2]

end Laurent

/-! ### The contribution as a rational function -/

section Rational

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type*} [Fintype ι]

/-- The contribution of a component whose factors are, up to scalars, series over a smaller ring of
scalars. -/
theorem contribution_eq_of_factor (φ : A →ₗ[k] k) (t : A) {m : ι → ℤ} {P : ι → Polynomial A}
    (hP : ∀ i, (P i).Monic) (hn : ∀ i, LowerNilpotent (P i)) {R S : Type u} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (θ : R →ₐ[k] S) {s : Sˣ} (c : ι → R)
    (G : ι → R⟦X⟧) (hc : ∀ i, IsUnit (θ (c i))) (hG : ∀ i, IsUnit (constantCoeff (G i)))
    (h : ∀ i, expDiffInv k (s ^ m i) =
      C (θ (c i)) * PowerSeries.map (θ : R →+* S) (G i)) :
    contribution φ t m P s = θ ((∏ i, c i ^ (P i).natDegree) *
      functional φ R ((1 ⊗ₜ t) * ∏ i, extendedValue (G i) (P i))) := by
  have h1 : ∏ i, extendedValue (k := k) (expDiffInv k (s ^ m i)) (P i) =
      (∏ i, θ (c i) ^ (P i).natDegree) • ∏ i, extendedValue (k := k)
        (PowerSeries.map (θ : R →+* S) (G i)) (P i) := by
    rw [← Finset.prod_smul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [h i, extendedValue_C_mul (hc i) _ (hP i)]
  have h2 : Algebra.TensorProduct.map θ (AlgHom.id k A) (∏ i, extendedValue (G i) (P i)) =
      ∏ i, extendedValue (k := k) (PowerSeries.map (θ : R →+* S) (G i)) (P i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ map_extendedValue θ (hG i) (hP i) (hn i)
  rw [map_mul, map_functional, map_mul, h2, contribution, h1, mul_smul_comm, LinearMap.map_smul,
    smul_eq_mul, map_prod]
  simp

/-- **The contribution is regular at `z`** if `z` is not a root of unity of an order that occurs:
for a power series `s` with constant term `z ≠ 0` and `z^{2 m_i} ≠ 1` for all weights `m_i`, the
contribution at `s` is a power series. -/
theorem contribution_mem_range (φ : A →ₗ[k] k) (t : A) {m : ι → ℤ} {P : ι → Polynomial A}
    (hP : ∀ i, (P i).Monic) (hn : ∀ i, LowerNilpotent (P i)) (s : k⟦X⟧ˣ)
    (hs : ∀ i, constantCoeff (s : k⟦X⟧) ^ (2 * m i) ≠ 1) :
    contribution φ t m P (Units.map (laurentHom k : k⟦X⟧ →* k⸨X⸩) s) ∈ (laurentHom k).range := by
  refine ⟨contribution φ t m P s, ?_⟩
  refine map_contribution φ t hP hn (laurentHom k) fun i ↦ ?_
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_sub, sub_ne_zero]
  intro h
  refine hs i ?_
  let c : k⟦X⟧ →* k := (constantCoeff (R := k)).toMonoidHom
  have h1 (n : ℤ) : constantCoeff ((s ^ n : k⟦X⟧ˣ) : k⟦X⟧) = constantCoeff (s : k⟦X⟧) ^ n := by
    have h2 := congrArg (Units.val) (map_zpow (Units.map c) s n)
    rw [Units.val_zpow_eq_zpow_val] at h2
    exact h2
  have h0 : constantCoeff (s : k⟦X⟧) ≠ 0 := (isUnit_iff_constantCoeff.1 s.isUnit).ne_zero
  rw [← zpow_neg, h1, h1] at h
  rw [two_mul, zpow_add₀ h0]
  nth_rewrite 1 [h]
  rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]

/-- The variable of the field of Laurent series, as a unit. -/
def laurentX (k : Type u) [Field k] : k⸨X⸩ˣ :=
  Units.mk0 (laurentHom k X) fun h ↦ X_ne_zero (laurentHom_injective (h.trans (map_zero _).symm))

/-- The factor of the weight `n ≠ 0` at `s = u`, `u` the variable: it is `u^{|n|}` times a series
with invertible constant term over the power series. -/
theorem exists_expDiffInv_laurentX {n : ℤ} (hn : n ≠ 0) :
    ∃ G : k⟦X⟧⟦X⟧, IsUnit (constantCoeff G) ∧ expDiffInv k (laurentX k ^ n) =
      C (laurentHom k (X ^ n.natAbs)) * PowerSeries.map (laurentHom k : k⟦X⟧ →+* k⸨X⸩) G := by
  obtain ⟨j, hj, hjn⟩ : ∃ j : ℕ, j ≠ 0 ∧ n.natAbs = j := ⟨_, by omega, rfl⟩
  -- the series `x² e^{c x} - e^{-c x}`, where `x = u ^ j`
  let H (c : k) : k⟦X⟧⟦X⟧ :=
    C (X ^ (2 * j) : k⟦X⟧) * expSeries k k⟦X⟧ c - expSeries k k⟦X⟧ (-c)
  have hH (c : k) : IsUnit (constantCoeff (H c)) := by
    rw [isUnit_iff_constantCoeff, map_sub, map_mul, constantCoeff_expSeries,
      constantCoeff_expSeries, constantCoeff_C]
    simp [hj]
  have hH' (c : k) : IsUnit (H c) := isUnit_iff_constantCoeff.2 (hH c)
  have hinv (c : k) : IsUnit (constantCoeff (Ring.inverse (H c))) :=
    isUnit_iff_constantCoeff.1 (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _ (hH' c)))
  set θ : k⟦X⟧ →ₐ[k] k⸨X⸩ := laurentHom k
  have hx (i : ℕ) : θ (X ^ i) = ((laurentX k ^ i : k⸨X⸩ˣ) : k⸨X⸩) := by
    rw [map_pow, Units.val_pow_eq_pow_val]; rfl
  have hmap (c : k) : PowerSeries.map (θ : k⟦X⟧ →+* k⸨X⸩) (H c) =
      C (((laurentX k ^ (2 * j) : k⸨X⸩ˣ)) : k⸨X⸩) * expSeries k k⸨X⸩ c -
        expSeries k k⸨X⸩ (-c) := by
    rw [map_sub, map_mul, map_C, map_expSeries, map_expSeries]
    congr 3
    exact hx _
  have key (a : k⸨X⸩ˣ) (G : k⟦X⟧⟦X⟧) (hG : PowerSeries.map (θ : k⟦X⟧ →+* k⸨X⸩) G *
      (C (θ (X ^ j)) * expDiff k a) = 1) :
      expDiffInv k a = C (θ (X ^ j)) * PowerSeries.map (θ : k⟦X⟧ →+* k⸨X⸩) G := by
    have h1 : (C (θ (X ^ j)) * PowerSeries.map (θ : k⟦X⟧ →+* k⸨X⸩) G) * expDiff k a = 1 := by
      rw [← hG]; ring
    have h2 : IsUnit (expDiff k a) := IsUnit.of_mul_eq_one_right _ h1
    exact h2.mul_right_cancel ((Ring.inverse_mul_cancel _ h2).trans h1.symm)
  rw [hjn]
  rcases Int.natAbs_eq n with h | h
  · refine ⟨Ring.inverse (H 2⁻¹), hinv _, key _ _ ?_⟩
    have h1 : C (θ (X ^ j)) * expDiff k (laurentX k ^ n) =
        PowerSeries.map (θ : k⟦X⟧ →+* k⸨X⸩) (H 2⁻¹) := by
      rw [hmap, expDiff, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hx,
        ← Units.val_mul, ← Units.val_mul, h, hjn, zpow_natCast, ← pow_add, ← two_mul,
        mul_inv_cancel, Units.val_one, map_one, one_mul]
    rw [h1, ← map_mul, Ring.inverse_mul_cancel _ (hH' _), map_one]
  · refine ⟨-Ring.inverse (H (-2⁻¹)), by rw [map_neg]; exact (hinv _).neg, key _ _ ?_⟩
    have h1 : C (θ (X ^ j)) * expDiff k (laurentX k ^ n) =
        -PowerSeries.map (θ : k⟦X⟧ →+* k⸨X⸩) (H (-2⁻¹)) := by
      rw [hmap, expDiff, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hx,
        ← Units.val_mul, ← Units.val_mul, h, hjn, zpow_neg, inv_inv, zpow_natCast, ← pow_add,
        ← two_mul, mul_inv_cancel, Units.val_one, map_one, one_mul, neg_neg, neg_sub]
    rw [h1, map_neg, neg_mul_neg, ← map_mul, Ring.inverse_mul_cancel _ (hH' _), map_one]

/-- **The contribution vanishes at `0` and at `∞`**: at `s = u` and at `s = u⁻¹` it is a power
series without constant term, if there is a normal weight. -/
theorem exists_contribution_laurentX (φ : A →ₗ[k] k) (t : A) {m : ι → ℤ}
    {P : ι → Polynomial A} (hP : ∀ i, (P i).Monic) (hn : ∀ i, LowerNilpotent (P i))
    (hm : ∀ i, m i ≠ 0) {i₀ : ι} (hi₀ : (P i₀).natDegree ≠ 0) {δ : ℤ} (hδ : δ ≠ 0) :
    ∃ g : k⟦X⟧, contribution φ t m P (laurentX k ^ δ) = laurentHom k (X * g) := by
  choose G hG hGm using fun i ↦ exists_expDiffInv_laurentX (k := k) (mul_ne_zero hδ (hm i))
  have h := contribution_eq_of_factor φ t hP hn (laurentHom k) (s := laurentX k ^ δ)
    (fun i ↦ X ^ (δ * m i).natAbs) G
    (fun i ↦ by rw [map_pow]; exact (laurentX k).isUnit.pow _) hG
    fun i ↦ by rw [← zpow_mul]; exact hGm i
  have hd : (X : k⟦X⟧) ∣ ∏ i, (X ^ (δ * m i).natAbs) ^ (P i).natDegree := by
    refine (dvd_pow (dvd_pow_self X ?_) hi₀).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
    exact Int.natAbs_ne_zero.2 (mul_ne_zero hδ (hm i₀))
  obtain ⟨g, hg⟩ := hd
  rw [hg, mul_assoc] at h
  exact ⟨_, h⟩

/-- The variable of the field of rational functions, as a unit. -/
def ratX (k : Type u) [Field k] : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- **The contribution `R_F(s)` of a component of the fixed set as a rational function** of the
variable `s`. -/
def ratContribution (φ : A →ₗ[k] k) (t : A) (m : ι → ℤ) (P : ι → Polynomial A) : RatFunc k :=
  contribution φ t m P (ratX k)

omit [CharZero k] in
theorem isUnit_ratX_sub {n : ℤ} (hn : n ≠ 0) :
    IsUnit (((ratX k ^ n : (RatFunc k)ˣ) : RatFunc k) - (((ratX k ^ n)⁻¹ : (RatFunc k)ˣ))) := by
  rw [isUnit_iff_ne_zero, sub_ne_zero, ← zpow_neg]
  intro h
  have h1 : ratX k ^ (2 * n) = 1 := by
    rw [two_mul, zpow_add]
    nth_rewrite 1 [Units.ext h]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  have h2 : ratX k ^ (2 * n.natAbs) = 1 := by
    rcases Int.natAbs_eq n with h3 | h3
    · rw [← zpow_natCast, Nat.cast_mul, ← h3]; exact h1
    · rw [← inv_inj, ← zpow_natCast, ← zpow_neg, Nat.cast_mul, ← mul_neg, ← h3, inv_one]; exact h1
  have h3 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ (2 * n.natAbs)) =
      algebraMap (Polynomial k) (RatFunc k) 1 := by
    rw [map_pow, map_one, RatFunc.algebraMap_X]
    exact congrArg Units.val h2
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective k h3)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h4
  omega

/-- The expansion of the contribution at a Laurent series `s`. -/
theorem laurentEval_ratContribution [IsAlgClosed k] (φ : A →ₗ[k] k) (t : A) {m : ι → ℤ}
    {P : ι → Polynomial A} (hP : ∀ i, (P i).Monic) (hn : ∀ i, LowerNilpotent (P i))
    (hm : ∀ i, m i ≠ 0) (s : k⸨X⸩ˣ) (hs : ∀ c : k, (s : k⸨X⸩) ≠ algebraMap k _ c) :
    laurentEval (s : k⸨X⸩) hs (ratContribution φ t m P) = contribution φ t m P s := by
  rw [ratContribution, map_contribution φ t hP hn _ fun i ↦ isUnit_ratX_sub (hm i)]
  congr 1
  ext1
  exact laurentEval_X _ hs

end Rational

end TopComb.CircleSigns
