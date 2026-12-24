module

public import TopComb.TransformationGroups.FixedPointRepresentationsProducts
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

/-!
# Representations of the group of order five at the fixed points

Let the cyclic group `G` of order 5 act smoothly on the simply connected manifold `M` with fixed
points `x` and `y` such that `Θ_x - Θ_y` is divisible by `(1 - t)⁴` in `ℤ[t]/(1 - t⁵)`. If the
dimension of `M` is at most 9 and the dimensions of the fixed point set at `x` and `y` agree, then
the representations `Θ_x` and `Θ_y` are equivalent.

Let `g` generate `G` and let `δ(g)` be the value of the character of `Θ_x - Θ_y` at `g`. The real
representation given by the rotations by the angles `± 2π/5` occurs in `Θ_x` and `Θ_y` in subspaces
whose dimensions differ by an integer `k` with `|k| ≤ 9`, and one computes `δ(g) = √5 k / 2` and
`δ(g²) = -δ(g)`. The product of the values `δ(gⁱ)`, `1 ≤ i ≤ 4`, is divisible by `5⁴` in the ring of
algebraic integers. Hence `k⁴` is divisible by `400`, so `k = 0`.

* `TopComb.exists_trace_eq_of_pow_five`: the dimension of the subspace of the rotations by `± 2π/5`;
* `TopComb.nonempty_tangentRep_iso_of_card_eq_five`: the equivalence of the representations;
* `TopComb.nonempty_tangentRep_iso_of_isStablyDivisible_five`: the case of a manifold such that the
  pull-backs of the tangent bundle to `S⁴` are stably divisible by 5.
-/

noncomputable section

open Function Module Polynomial TopComb.KTheory TopComb.EquivariantVectorBundle
open scoped Manifold ContDiff

namespace TopComb

/-! ### A projection -/

section Projection

/-- The polynomial `(2/5)(1 + c(X + X⁴) + c'(X² + X³))`, where `c = (√5 - 1)/4` and
`c' = -(√5 + 1)/4` are the cosines of `2π/5` and `4π/5`. -/
def fiveProjector : ℝ[X] :=
  C (1 / 10) * (C 4 + C (√5 - 1) * (X + X ^ 4) - C (√5 + 1) * (X ^ 2 + X ^ 3))

theorem X_pow_five_sub_one_dvd_fiveProjector :
    X ^ 5 - 1 ∣ fiveProjector * fiveProjector - fiveProjector := by
  have h5 : (C √5 : ℝ[X]) ^ 2 = 5 := by
    rw [← C_pow, Real.sq_sqrt (by norm_num)]
    rfl
  have h4 : (C 4 : ℝ[X]) = 4 := rfl
  have h3 : (C (1 / 10) : ℝ[X]) * 10 = 1 := by
    rw [show (10 : ℝ[X]) = C 10 from rfl, ← C_mul, ← C_1]
    norm_num
  rw [fiveProjector, C_sub, C_add, C_1, h4]
  refine ⟨C (1 / 10) ^ 2 * (-2 * X ^ 3 * C √5 + 6 * X ^ 3 - 8 * X ^ 2 + 2 * X * C √5 - 2 * X + 24),
    ?_⟩
  linear_combination C (1 / 10) ^ 2 * (X ^ 8 - 2 * X ^ 7 - X ^ 6 + 4 * X ^ 5 - X ^ 4 - 2 * X ^ 3 +
    X ^ 2) * h5 + C (1 / 10) * (4 + (C √5 - 1) * (X + X ^ 4) - (C √5 + 1) * (X ^ 2 + X ^ 3)) * h3

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **The subspace of the rotations by `± 2π/5`**: for a linear map `A` with `A⁵ = 1` the number
`(2/5)(dim V + c (tr A + tr A⁴) + c' (tr A² + tr A³))`, where `c = (√5 - 1)/4` and
`c' = -(√5 + 1)/4` are the cosines of `2π/5` and `4π/5`, is the dimension of a subspace of `V`. -/
theorem exists_trace_eq_of_pow_five {A : Module.End ℝ V} (hA : A ^ 5 = 1) :
    ∃ n : ℕ, n ≤ finrank ℝ V ∧ (n : ℝ) = 1 / 10 * (4 * finrank ℝ V +
      (√5 - 1) * (LinearMap.trace ℝ V A + LinearMap.trace ℝ V (A ^ 4)) -
      (√5 + 1) * (LinearMap.trace ℝ V (A ^ 2) + LinearMap.trace ℝ V (A ^ 3))) := by
  have h1 : IsIdempotentElem (aeval A fiveProjector) := by
    obtain ⟨q, hq⟩ := X_pow_five_sub_one_dvd_fiveProjector
    have h2 := congrArg (aeval A) hq
    rw [map_mul, map_sub, map_sub, map_mul, map_pow, aeval_X, hA, map_one, sub_self, zero_mul,
      sub_eq_zero] at h2
    exact h2
  refine ⟨finrank ℝ (LinearMap.range (aeval A fiveProjector)), Submodule.finrank_le _, ?_⟩
  have h3 : aeval A fiveProjector = (1 / 10 : ℝ) • ((4 : ℝ) • (1 : Module.End ℝ V) +
      (√5 - 1) • (A + A ^ 4) - (√5 + 1) • (A ^ 2 + A ^ 3)) := by
    simp only [fiveProjector, map_mul, map_add, map_sub, aeval_C, map_pow, aeval_X,
      Algebra.smul_def, mul_one]
  rw [← ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h1).trace, h3]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, LinearMap.trace_one]

end Projection

/-! ### Divisibility -/

section Divisibility

theorem isIntegral_charEval {p : ℕ} {z : ℂ} (hz : z ^ p = 1) (hp : p ≠ 0) (a : CyclicRepRing p) :
    IsIntegral ℤ (CyclicRepRing.charEval z hz a) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hi : IsIntegral ℤ z := ⟨X ^ p - C 1, monic_X_pow_sub_C 1 hp, by simp [hz]⟩
  rw [CyclicRepRing.charEval, CyclicRepRing.liftPow_mk, eval₂_eq_sum]
  exact IsIntegral.sum _ fun i _ => (isIntegral_algebraMap (R := ℤ) (A := ℂ)).mul (hi.pow i)

/-- An integer `k` with `|k| ≤ 9` is zero if `√5 k / 2` is divisible by the fourth powers of the
numbers `1 - z^i`, `1 ≤ i ≤ 4`, for a fifth root of unity `z ≠ 1`. -/
theorem eq_zero_of_one_sub_pow_dvd {z : ℂ} (hz : z ^ 5 = 1) (hz1 : z ≠ 1) {k : ℤ} (hk : |k| ≤ 9)
    {δ : ℝ} (hδ : δ = √5 / 2 * k) {b₁ b₂ b₃ b₄ : ℂ} (i₁ : IsIntegral ℤ b₁) (i₂ : IsIntegral ℤ b₂)
    (i₃ : IsIntegral ℤ b₃) (i₄ : IsIntegral ℤ b₄) (h₁ : (δ : ℂ) = (1 - z) ^ 4 * b₁)
    (h₂ : (-δ : ℂ) = (1 - z ^ 2) ^ 4 * b₂) (h₃ : (-δ : ℂ) = (1 - z ^ 3) ^ 4 * b₃)
    (h₄ : (δ : ℂ) = (1 - z ^ 4) ^ 4 * b₄) : k = 0 := by
  have hs : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    refine (mul_eq_zero.1 (?_ : (z - 1) * _ = 0)).resolve_left (sub_ne_zero.2 hz1)
    linear_combination hz
  have hn : (1 - z) * (1 - z ^ 2) * (1 - z ^ 3) * (1 - z ^ 4) = 5 := by
    linear_combination (z ^ 6 - 2 * z ^ 5 + z ^ 3 + 3 * z - 4) * hs
  have h5 : √5 ^ 4 = 25 := by
    rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have h6 : (δ : ℂ) ^ 4 = 625 * (b₁ * b₂ * b₃ * b₄) := by
    calc (δ : ℂ) ^ 4 = δ * -δ * -δ * δ := by ring
      _ = (1 - z) ^ 4 * b₁ * ((1 - z ^ 2) ^ 4 * b₂) * ((1 - z ^ 3) ^ 4 * b₃) *
          ((1 - z ^ 4) ^ 4 * b₄) := by rw [← h₁, ← h₂, ← h₃, ← h₄]
      _ = ((1 - z) * (1 - z ^ 2) * (1 - z ^ 3) * (1 - z ^ 4)) ^ 4 * (b₁ * b₂ * b₃ * b₄) := by ring
      _ = _ := by rw [hn]; norm_num
  have h7 : (δ : ℂ) ^ 4 = 25 / 16 * (k : ℂ) ^ 4 := by
    rw [← Complex.ofReal_pow, hδ, mul_pow, div_pow, h5]
    push_cast
    ring
  have h8 : b₁ * b₂ * b₃ * b₄ = algebraMap ℚ ℂ ((k : ℚ) ^ 4 / 400) := by
    rw [map_div₀, map_pow, map_intCast, map_ofNat]
    linear_combination (h7 - h6) / 625
  have h9 : IsIntegral ℤ ((k : ℚ) ^ 4 / 400) :=
    isIntegral_algebraMap_iff.1 (h8 ▸ ((i₁.mul i₂).mul i₃).mul i₄)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h9
  have h10 : k ^ 4 = 400 * m := by
    have h11 : (k : ℚ) ^ 4 = 400 * m := by
      rw [show (m : ℚ) = k ^ 4 / 400 from hm]
      ring
    exact_mod_cast h11
  obtain ⟨h12, h13⟩ := abs_le.1 hk
  interval_cases k <;> omega

end Divisibility

/-! ### The representations at two fixed points -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- **Groups of order 5**: let the group `G` of order 5 act smoothly on the manifold `M` of
dimension at most 9 such that `Θ_x - Θ_y` is divisible by `(1 - t)⁴`. If the dimensions of the fixed
point set at the fixed points `x` and `y` agree, then the representations of `G` on the tangent
spaces at `x` and at `y` are equivalent. -/
theorem nonempty_tangentRep_iso_of_card_eq_five [Finite G] (h5 : Nat.card G = 5) (hχ : Injective χ)
    (hd : finrank ℝ EM ≤ 9)
    (hF : finrank ℝ (TauCeti.fixedTangentSubspace IM G x) =
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y))
    (h : (1 - CyclicRepRing.gen (Nat.card G)) ^ 4 ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy)) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) := by
  classical
  have := Fintype.ofFinite G
  have hp : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have ho : orderOf g = 5 := orderOf_eq_prime (h5 ▸ pow_card_eq_one') hg
  have hg5 : g ^ 5 = 1 := ho ▸ pow_orderOf_eq_one g
  have hpow : ∀ a : G, ∃ i < 5, g ^ i = a := fun a => by
    have h6 := IsCyclic.image_range_orderOf fun b => mem_zpowers_of_prime_card h5 hg (g' := b)
    have h7 : a ∈ Finset.image (fun i => g ^ i) (Finset.range (orderOf g)) :=
      h6 ▸ Finset.mem_univ a
    simpa [ho] using h7
  set δ : G → ℝ := fun a => LinearMap.trace ℝ _ ((tangentRep J IM hx).pointFiberRep a) -
    LinearMap.trace ℝ _ ((tangentRep J IM hy).pointFiberRep a) with hδ
  have ht : ∀ a, traceHom a (tangentDifference J IM hx hy) = δ a := fun a => by
    rw [tangentDifference, map_sub, traceHom_complexRep, traceHom_complexRep, hδ]
    push_cast
    rfl
  have h1 : δ 1 = 0 := Complex.ofReal_injective
    ((ht 1).symm.trans (traceHom_one_tangentDifference J IM hx hy))
  have hinv : ∀ a, δ a⁻¹ = δ a := fun a => Complex.ofReal_injective (by
    rw [← ht, ← ht, traceHom_inv_tangentDifference J IM hx hy hχ])
  have h4 : δ (g ^ 4) = δ g := by
    rw [← hinv g]
    congr 1
    exact eq_inv_of_mul_eq_one_left ((pow_succ g 4).symm.trans hg5)
  have h3 : δ (g ^ 3) = δ (g ^ 2) := by
    rw [← hinv (g ^ 2)]
    congr 1
    exact eq_inv_of_mul_eq_one_left ((pow_add g 3 2).symm.trans hg5)
  have h2 : δ (g ^ 2) = -δ g := by
    have h6 := sum_traceHom_tangentDifference J IM hx hy
    rw [hF, sub_self, Int.cast_zero, mul_zero, ← IsCyclic.image_range_orderOf fun b =>
      mem_zpowers_of_prime_card h5 hg (g' := b), Finset.sum_image fun i hi j hj h =>
        pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) h, ho] at h6
    simp only [ht, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, h1, h3, h4]
      at h6
    have h7 : ((δ g + δ (g ^ 2) + δ (g ^ 2) + δ g : ℝ) : ℂ) = 0 := by
      push_cast
      simpa using h6
    rw [Complex.ofReal_eq_zero] at h7
    linarith
  -- the values of the character are divisible
  obtain ⟨b, hb⟩ := h
  have hz : ∀ a : G, (χ a : ℂ) ^ Nat.card G = 1 := fun a => by
    rw [← Circle.coe_pow, ← map_pow, pow_card_eq_one', map_one, Circle.coe_one]
  have hv : ∀ a : G, (δ a : ℂ) =
      (1 - (χ a : ℂ)) ^ 4 * CyclicRepRing.charEval (χ a : ℂ) (hz a) b := fun a => by
    rw [← ht, ← (cyclicRepEquiv χ hχ).apply_symm_apply (tangentDifference J IM hx hy),
      traceHom_cyclicRepEquiv χ hχ a (hz a), hb, map_mul, map_pow, map_sub, map_one,
      CyclicRepRing.charEval, CyclicRepRing.liftPow_gen]
  have hi := fun a : G => isIntegral_charEval (hz a) Nat.card_pos.ne' b
  have hχp : ∀ i : ℕ, (χ (g ^ i) : ℂ) = (χ g : ℂ) ^ i := fun i => by rw [map_pow, Circle.coe_pow]
  -- the difference of the multiplicities
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, |k| ≤ 9 ∧ δ g = √5 / 2 * k := by
    have hA : ∀ {z : M} (hz : ∀ g : G, g • z = z),
        (tangentRep J IM hz).pointFiberRep g ^ 5 = 1 := fun hz => by
      rw [← map_pow, hg5, map_one]
    have hn : ∀ {z : M} (hz : ∀ g : G, g • z = z),
        finrank ℝ (tangentRep J IM hz).PointFiber = finrank ℝ EM := fun hz =>
      (tangentRepEquiv J IM hz).finrank_eq
    obtain ⟨n, hn1, hn2⟩ := exists_trace_eq_of_pow_five (hA hx)
    obtain ⟨n', hn1', hn2'⟩ := exists_trace_eq_of_pow_five (hA hy)
    rw [hn] at hn1 hn1' hn2 hn2'
    refine ⟨n - n', abs_le.2 ⟨by omega, by omega⟩, ?_⟩
    simp only [← map_pow] at hn2 hn2'
    have h6 : ((n : ℤ) - n' : ℤ) = 1 / 10 * ((√5 - 1) * (δ g + δ (g ^ 4)) -
        (√5 + 1) * (δ (g ^ 2) + δ (g ^ 3))) := by
      push_cast
      rw [hn2, hn2', hδ]
      ring
    rw [h6, h4, h3, h2]
    have h7 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(1 / 5) * δ g) * h7
  have hk0 := eq_zero_of_one_sub_pow_dvd (z := (χ g : ℂ)) (h5 ▸ hz g) (fun h => hg (hχ (by
    rw [map_one]
    exact Circle.ext (h.trans Circle.coe_one.symm)))) hk hk' (hi g) (hi (g ^ 2)) (hi (g ^ 3))
    (hi (g ^ 4)) (hv g) (by rw [← hχp, ← hv, h2, Complex.ofReal_neg])
    (by rw [← hχp, ← hv, h3, h2, Complex.ofReal_neg]) (by rw [← hχp, ← hv, h4])
  have h0 : δ g = 0 := by rw [hk', hk0, Int.cast_zero, mul_zero]
  refine nonempty_tangentRep_iso_of_traceHom J IM hx hy fun a => ?_
  obtain ⟨i, hi, rfl⟩ := hpow a
  rw [ht, Complex.ofReal_eq_zero]
  interval_cases i
  · rw [pow_zero, h1]
  · rw [pow_one, h0]
  · rw [h2, h0, neg_zero]
  · rw [h3, h2, h0, neg_zero]
  · rw [h4, h0]

variable [Finite G] [SimplyConnectedSpace M] [ContinuousConstSMul G M]

/-- **Actions of the group of order 5 with equivalent representations at the fixed points**: let the
group `G` of order 5 act smoothly on the simply connected manifold `M` of dimension at most 9 with
fixed points `x` and `y`, let `π₂(M) = π₃(M) = 0`, and let the pull-back of the tangent bundle along
every map of the suspension of the unit sphere of `ℂ²` be stably divisible by 5. If the dimensions
of the fixed point set at `x` and `y` agree, then the representations of `G` on the tangent spaces
at `x` and at `y` are equivalent. -/
theorem nonempty_tangentRep_iso_of_isStablyDivisible_five (h5 : Nat.card G = 5) (hχ : Injective χ)
    (hM : ∀ i, i ≤ 1 → Subsingleton (HomotopyGroup (Fin (i + 2)) M x))
    (hT : ∀ ψ : C(Suspension (CSphere 2), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible 5)
    (hd : finrank ℝ EM ≤ 9)
    (hF : finrank ℝ (TauCeti.fixedTangentSubspace IM G x) =
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y)) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) :=
  nonempty_tangentRep_iso_of_card_eq_five J IM hx hy h5 hχ hd hF
    (one_sub_pow_dvd_of_pullback_isStablyDivisible IM J hx hy (h5 ▸ by decide) hχ (n := 2)
      two_ne_zero (fun i hi =>
        have := hM i (by omega)
        subsingleton_groupCohomology_homotopyRep hx) (h5 ▸ hT))

end Tangent

end TopComb
