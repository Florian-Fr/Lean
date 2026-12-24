module

public import TopComb.KTheory.FixedPointRepresentations.CliffordTwists
public import TopComb.KTheory.LensSpaceKernelRestriction
public import TopComb.TransformationGroups.EquivariantJoinMapsRefinement
public import TopComb.TransformationGroups.FixedPointRepresentationsProducts
public import TopComb.TransformationGroups.RepresentationObstruction.CyclicFiveExample

@[expose] public section

/-!
# Actions on `S^{2n} × S^N` with prescribed representations at the fixed points

Let `G` be a cyclic group with an injective character `χ`, so that the representation ring of `G` is
`ℤ[t]/(1 - t^p)`, `p = |G| > 1`. Let `ρ` be an element of the representation ring which is divisible
by `(1 - t)^{n + 1}`, and let `ρ̄` be its conjugate.

* `TopComb.exists_action_tangentDifference`: for all large `N` there is a smooth action of `G` on
  `S^{2n} × S^N` with a fixed point set `S^a + S^b`, such that `Θ_x - Θ_y = ρ + ρ̄` for `x ∈ S^a`
  and `y ∈ S^b`.
* `TopComb.exists_action_prime_pow_mul`: if `p` is an odd prime and `ρ = p^h σ`, where the trivial
  representation has the multiplicity 1 in `σ`, then `a = b + 2 p^h`, and `p^{h + 1}` does
  not divide `Θ_x - Θ_y`.
* `TopComb.one_sub_pow_dvd_prime_pow_mul_pow` and `TopComb.one_sub_pow_dvd_halfTwoSub`: for
  `n = h (p - 1) + r` the element `σ = (1 - t)^{r + 1}` has the required divisibility; for `r ≤ 1`
  the element `σ = 1 - t + k (t - t⁻¹)`, `2 k = p + 1`, has it, and `σ + σ̄ = 2 - t - t⁻¹`.
* `TopComb.tangentDifference_ne_two_sub`: for `p = 5` and `n = 3` the difference is not
  `2 - t - t⁻¹`.

These statements are used for Exercise VI.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 367).
-/

noncomputable section

open Function Module Metric MulAction
open scoped Manifold ContDiff

namespace TopComb

open KTheory EquivariantVectorBundle KTheory.CyclicRepRing

/-! ### Sums of the values of a character -/

section Sum

variable {G : Type} [Group G] [Fintype G] {χ : G →* Circle}

omit [Fintype G] in
theorem character_pow_card (χ : G →* Circle) (g : G) : (χ g : ℂ) ^ Nat.card G = 1 := by
  rw [← Circle.coe_pow, ← map_pow, pow_card_eq_one', map_one, Circle.coe_one]

/-- **The multiplicity of the trivial representation**, times the order of the group: the sum of
the values of the character of an element of the representation ring. -/
def characterSum (χ : G →* Circle) : CyclicRepRing (Nat.card G) →+ ℂ where
  toFun a := ∑ g, charEval (χ g : ℂ) (character_pow_card χ g) a
  map_zero' := Finset.sum_eq_zero fun g _ => map_zero _
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => map_add _ _ _

theorem characterSum_natCast_mul (m : ℕ) (a : CyclicRepRing (Nat.card G)) :
    characterSum χ ((m : CyclicRepRing (Nat.card G)) * a) = m * characterSum χ a := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem characterSum_conj (a : CyclicRepRing (Nat.card G)) :
    characterSum χ (conj a) = star (characterSum χ a) := by
  change ∑ g, _ = star (∑ g, _)
  rw [star_sum]
  exact Finset.sum_congr rfl fun g _ => charEval_conj Nat.card_pos.ne' _ _ a

theorem characterSum_one : characterSum χ 1 = Nat.card G := by
  change ∑ g, charEval _ _ (1 : CyclicRepRing (Nat.card G)) = _
  simp [Nat.card_eq_fintype_card]

theorem characterSum_gen_pow (hp : (Nat.card G).Prime) (hχ : Injective χ) {j : ℕ} (hj : j ≠ 0)
    (hjp : j < Nat.card G) : characterSum χ (gen (Nat.card G) ^ j) = 0 := by
  let f : G →* ℂ :=
    { toFun := fun g => (χ g : ℂ) ^ j
      map_one' := by rw [map_one, Circle.coe_one, one_pow]
      map_mul' := fun g h => by rw [map_mul, Circle.coe_mul, mul_pow] }
  have hf : f ≠ 1 := fun h => by
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 hp.one_lt
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h1 : g ^ j = 1 := hχ (Circle.coe_injective (by
      rw [map_pow, Circle.coe_pow, map_one, Circle.coe_one]
      exact DFunLike.congr_fun h g))
    have h2 := orderOf_dvd_of_pow_eq_one h1
    have h3 : orderOf g = Nat.card G := ((Nat.dvd_prime hp).1 (orderOf_dvd_natCard g)).resolve_left
      fun h => hg (orderOf_eq_one_iff.1 h)
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (h3 ▸ h2)) (by omega)
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (sum_hom_units_eq_zero f hf)
  rw [map_pow, liftPow_gen]
  rfl

omit [Fintype G] [Group G] in
theorem one_sub_pow_eq_sum {R : Type*} [CommRing R] (t : R) (j : ℕ) :
    (1 - t) ^ j = ∑ m ∈ Finset.range (j + 1), ((-1 : ℤ) ^ m * (j.choose m : ℤ)) • t ^ m := by
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, neg_pow, zsmul_eq_mul]
  push_cast
  ring

theorem characterSum_one_sub_gen_pow (hp : (Nat.card G).Prime) (hχ : Injective χ) {j : ℕ}
    (hjp : j < Nat.card G) : characterSum χ ((1 - gen (Nat.card G)) ^ j) = Nat.card G := by
  rw [one_sub_pow_eq_sum, map_sum, Finset.sum_eq_single 0]
  · rw [map_zsmul, pow_zero (gen _), characterSum_one]
    simp
  · intro m hm hm0
    rw [map_zsmul, characterSum_gen_pow hp hχ hm0 (by
      have := Finset.mem_range.1 hm
      omega), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos j)) h

/-- **An element which is not divisible by `m`**: if the sum of the values of the character of `a`
is `2 k p`, `p = |G|`, then an integer `m` which divides `a` divides `2 k`. -/
theorem dvd_of_characterSum [TopologicalSpace G] {χ : G →ₜ* Circle} (hχ : Injective χ)
    {a : CyclicRepRing (Nat.card G)} {k m : ℕ}
    (h : characterSum (χ : G →* Circle) a = k * Nat.card G)
    (hm : (m : CyclicRepRing (Nat.card G)) ∣ a) : m ∣ k := by
  obtain ⟨c, rfl⟩ := hm
  obtain ⟨l, hl⟩ := exists_sum_traceHom_eq (cyclicRepEquiv χ hχ c)
  have h1 : characterSum (χ : G →* Circle) c = Nat.card G * l :=
    (Finset.sum_congr rfl fun g _ =>
      (traceHom_cyclicRepEquiv χ hχ g (character_pow_card (χ : G →* Circle) g) c).symm).trans hl
  rw [characterSum_natCast_mul, h1] at h
  have h2 : ((Nat.card G : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h3 : (m : ℂ) * l = k := mul_right_cancel₀ h2 (by rw [← h]; ring)
  exact Int.natCast_dvd_natCast.1 ⟨l, by exact_mod_cast h3.symm⟩

end Sum

/-! ### The general existence theorem -/

section Existence

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [Finite G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}

/-- **Actions on `S^{2n} × S^N` with prescribed representations at the fixed points**: let `G ≠ 1`
be a cyclic group with the injective character `χ`, and let the element `ρ` of the representation
ring `ℤ[t]/(1 - t^{|G|})` be divisible by `(1 - t)^{n + 1}`. For all large `N` there is a smooth
action of `G` on `S^{2n} × S^N` such that the fixed point set is the disjoint union of two spheres
`S^a`, `S^b` and `Θ_x - Θ_y = ρ + ρ̄` for all `x ∈ S^a` and `y ∈ S^b`. The number `a - b` is the
multiplicity of the trivial representation in `ρ + ρ̄`. The spheres `S^{2n}` and `S^N` are the unit
spheres of any two Euclidean vector spaces of the dimensions `2 n + 1` and `N + 1`. -/
theorem exists_action_tangentDifference [Fintype G] (hG : 1 < Nat.card G) (hχ : Injective χ) (n : ℕ)
    {ρ : CyclicRepRing (Nat.card G)} (hρ : (1 - gen (Nat.card G)) ^ (n + 1) ∣ ρ) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fact (finrank ℝ V = 2 * n + 1)]
      [Fact (finrank ℝ F = N + 1)], ∃ (a b : ℕ)
      (_ : MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (_ : ContMDiffSMul J ((𝓡 (2 * n)).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1 ≃ₜ
          fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1)),
      (∀ x y, (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
        (Φ (.inl x)).2 (Φ (.inr y)).2) = ρ + conj ρ) ∧
      characterSum (χ : G →* Circle) (ρ + conj ρ) = (Nat.card G : ℂ) * ((a : ℂ) - b) := by
  obtain ⟨q, rfl⟩ := hρ
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 hG
  have hne : ∃ g, (χ : G →* Circle) g ≠ 1 := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact ⟨g, fun h => hg (hχ (h.trans (map_one χ).symm))⟩
  obtain ⟨N₀, h⟩ := exists_sphereTwist (χ : G →* Circle) hne n Q
  refine ⟨N₀, fun N hN V F _ _ _ _ _ _ => ?_⟩
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ N
  obtain ⟨c, e, he, hfix, htr, ha, hb⟩ := h N hN V F
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨Φ, hΦ, hΦ'⟩ := c.exists_homeomorph_fixedPoints he hfix ha hb
  -- the character of `ρ + ρ̄`
  have hval (g : G) : charEval (χ g : ℂ) (character_pow_card (χ : G →* Circle) g)
      ((1 - gen (Nat.card G)) ^ (n + 1) * Ideal.Quotient.mk _ Q +
        conj ((1 - gen (Nat.card G)) ^ (n + 1) * Ideal.Quotient.mk _ Q)) =
      ((LinearMap.trace ℝ F (c.twist g e).toLinearMap -
        LinearMap.trace ℝ F (c.twist g (-e)).toLinearMap : ℝ) : ℂ) := by
    rw [map_add, charEval_conj Nat.card_pos.ne', map_mul, map_pow, map_sub, map_one, liftPow_gen,
      liftPow_mk, htr g]
    exact Complex.add_conj _
  refine ⟨a, b, c.action, c.contMDiffSMul J, Φ, fun x y => ?_, ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_charEval fun z hz => ?_)
    obtain ⟨g, rfl⟩ := exists_character_eq_of_pow_eq_one (χ := (χ : G →* Circle)) hχ hz
    rw [map_sub, sub_eq_zero]
    refine Eq.trans ?_ (hval g).symm
    refine (traceHom_cyclicRepEquiv χ hχ g hz _).symm.trans ?_
    rw [AddEquiv.apply_symm_apply]
    refine (c.traceHom_tangentDifference J _ _ g).trans ?_
    rw [hΦ, hΦ']
  · have h1 := c.card_mul_finrank_sub he ((norm_neg e).trans he) ((hfix e he).2 (.inl rfl))
      ((hfix (-e) ((norm_neg e).trans he)).2 (.inr rfl))
    refine (Finset.sum_congr rfl fun g _ => hval g).trans ?_
    rw [← Complex.ofReal_sum, h1, ha, hb]
    push_cast
    ring

/-- **Actions on `S^{2n} × S^N` with a difference divisible by a power of `p` only**: let the order
`p` of `G` be an odd prime number, and let `σ` be an element of the representation ring in which the
trivial representation has the multiplicity 1, such that `p^h σ` is divisible by `(1 - t)^{n + 1}`.
Then the action for `ρ = p^h σ` in `TopComb.exists_action_tangentDifference` has a fixed point set
`S^a + S^b` with `a = b + 2 p^h`, and `p^{h + 1}` does not divide `Θ_x - Θ_y = p^h (σ + σ̄)` for
`x ∈ S^a`, `y ∈ S^b`. -/
theorem exists_action_prime_pow_mul (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2)
    (hχ : Injective χ) (n h : ℕ) {σ : CyclicRepRing (Nat.card G)}
    (hσ : ∀ [Fintype G], characterSum (χ : G →* Circle) σ = Nat.card G)
    (hd : (1 - gen (Nat.card G)) ^ (n + 1) ∣ (Nat.card G : CyclicRepRing (Nat.card G)) ^ h * σ) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fact (finrank ℝ V = 2 * n + 1)]
      [Fact (finrank ℝ F = N + 1)], ∃ (a b : ℕ)
      (_ : MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (_ : ContMDiffSMul J ((𝓡 (2 * n)).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1 ≃ₜ
          fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1)),
      a = b + 2 * Nat.card G ^ h ∧
      ∀ x y, (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
          (Φ (.inl x)).2 (Φ (.inr y)).2) =
            (Nat.card G : CyclicRepRing (Nat.card G)) ^ h * (σ + conj σ) ∧
        ¬ (Nat.card G : CyclicRepRing (Nat.card G)) ^ (h + 1) ∣
          (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
            (Φ (.inl x)).2 (Φ (.inr y)).2) := by
  have := Fintype.ofFinite G
  obtain ⟨N₀, H⟩ := exists_action_tangentDifference J hp.one_lt hχ n hd
  refine ⟨N₀, fun N hN V F _ _ _ _ _ _ => ?_⟩
  obtain ⟨a, b, A, hA, Φ, hΦ, hab⟩ := H N hN V F
  have e : (Nat.card G : CyclicRepRing (Nat.card G)) ^ h * σ +
      conj ((Nat.card G : CyclicRepRing (Nat.card G)) ^ h * σ) =
        (Nat.card G : CyclicRepRing (Nat.card G)) ^ h * (σ + conj σ) := by
    rw [map_mul, map_pow, map_natCast, mul_add]
  have hs : characterSum (χ : G →* Circle) ((Nat.card G : CyclicRepRing (Nat.card G)) ^ h *
      (σ + conj σ)) = ((2 * Nat.card G ^ h : ℕ) : ℂ) * Nat.card G := by
    rw [← Nat.cast_pow, characterSum_natCast_mul, map_add, characterSum_conj, hσ, star_natCast]
    push_cast
    ring
  rw [e] at hΦ hab
  refine ⟨a, b, A, hA, Φ, ?_, fun x y => ⟨hΦ x y, ?_⟩⟩
  · rw [hs, mul_comm] at hab
    have h1 := mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) hab
    have h2 : (a : ℂ) = ((b + 2 * Nat.card G ^ h : ℕ) : ℂ) := by
      rw [Nat.cast_add, h1, add_sub_cancel]
    exact Nat.cast_injective h2
  · rw [hΦ, ← Nat.cast_pow]
    intro h1
    have h2 := dvd_of_characterSum hχ hs h1
    rw [pow_succ', Nat.mul_dvd_mul_iff_right (pow_pos hp.pos h)] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)

end Existence

/-! ### The elements of the representation ring -/

section Algebra

variable {p : ℕ} [Fact p.Prime]

/-- `p^h (1 - t)^{r + 1}` is divisible by `(1 - t)^{n + 1}` if `n = h (p - 1) + r`. -/
theorem one_sub_pow_dvd_prime_pow_mul_pow (h r : ℕ) :
    (1 - gen p) ^ (h * (p - 1) + r + 1) ∣ (p : CyclicRepRing p) ^ h * (1 - gen p) ^ (r + 1) := by
  rw [add_right_comm, pow_add, pow_succ' (1 - gen p) r, ← mul_assoc]
  exact mul_dvd_mul_right (one_sub_pow_dvd_prime_pow_mul (gen_pow p) h) _

/-- The element `1 - t + k (t - t⁻¹)`, `2 k = p + 1`, of the representation ring `ℤ[t]/(1 - tᵖ)`. -/
def halfTwoSub (p : ℕ) : CyclicRepRing p :=
  1 - gen p + ((p + 1) / 2 : ℕ) * (gen p - gen p ^ (p - 1))

omit [Fact p.Prime] in
theorem gen_mul_gen_pow_pred (hp : p ≠ 0) : gen p * gen p ^ (p - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hp), gen_pow]

omit [Fact p.Prime] in
/-- The sum of `1 - t + k (t - t⁻¹)` and its conjugate is `2 - t - t⁻¹`. -/
theorem halfTwoSub_add_conj (hp : p ≠ 0) :
    halfTwoSub p + conj (halfTwoSub p) = 2 - gen p - gen p ^ (p - 1) := by
  have h : conj (gen p ^ (p - 1)) = gen p := by
    have h1 := congrArg conj (gen_mul_gen_pow_pred hp)
    rw [map_mul, conj_gen, map_one] at h1
    calc _ = gen p * gen p ^ (p - 1) * conj (gen p ^ (p - 1)) := by
          rw [gen_mul_gen_pow_pred hp, one_mul]
      _ = gen p := by rw [mul_assoc, h1, mul_one]
  rw [halfTwoSub, map_add, map_mul, map_sub, map_sub, map_one, map_natCast, h, conj_gen]
  ring

/-- `p^h (1 - t + k (t - t⁻¹))`, `2 k = p + 1`, is divisible by `(1 - t)^{h (p - 1) + 2}`. -/
theorem one_sub_pow_dvd_halfTwoSub (hp : Odd p) (h : ℕ) :
    (1 - gen p) ^ (h * (p - 1) + 2) ∣ (p : CyclicRepRing p) ^ h * halfTwoSub p := by
  have hP : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp
  have hk : (p + 1) / 2 = m + 1 := by omega
  have hpm : (p : CyclicRepRing p) = 2 * m + 1 := by
    exact_mod_cast congrArg (Nat.cast (R := CyclicRepRing p)) hm
  have hg := gen_mul_gen_pow_pred hP.ne_zero
  have e : (p : CyclicRepRing p) ^ h * halfTwoSub p =
      (p : CyclicRepRing p) ^ h * (1 - gen p) * (1 - gen p) * (-((m + 1) * gen p ^ (p - 1))) -
        (p : CyclicRepRing p) ^ (h + 1) * (1 - gen p) := by
    have e1 : halfTwoSub p = (1 - gen p) * (1 - gen p) * (-((m + 1) * gen p ^ (p - 1))) -
        (p : CyclicRepRing p) * (1 - gen p) := by
      rw [halfTwoSub, hk, hpm]
      push_cast
      linear_combination (m + 1) * (gen p - 2) * hg
    rw [e1, pow_succ]
    ring
  rw [e]
  refine dvd_sub (Dvd.dvd.mul_right ?_ _) ((pow_dvd_pow _ ?_).trans
    (one_sub_pow_dvd_prime_pow_mul (gen_pow p) (h + 1)))
  · rw [show h * (p - 1) + 2 = h * (p - 1) + 1 + 1 from rfl, pow_succ]
    exact mul_dvd_mul_right (one_sub_pow_dvd_prime_pow_mul (gen_pow p) h) _
  · have : 2 ≤ p - 1 := by have := hP.two_le; omega
    rw [add_mul, one_mul]
    omega

theorem characterSum_halfTwoSub {G : Type} [Group G] [Fintype G] {χ : G →* Circle}
    (hp : (Nat.card G).Prime) (hχ : Injective χ) :
    characterSum χ (halfTwoSub (Nat.card G)) = Nat.card G := by
  have h2 := hp.two_le
  have h1 := characterSum_gen_pow hp hχ one_ne_zero (by omega)
  rw [pow_one] at h1
  rw [halfTwoSub, map_add, characterSum_natCast_mul, map_sub, map_sub, h1, characterSum_one,
    characterSum_gen_pow hp hχ (by omega) (by omega)]
  simp

end Algebra

/-- In `ℤ[t]/(1 - t⁵)` the element `2 - t - t⁻¹` is not divisible by `(1 - t)³`. -/
theorem not_five_cube_dvd_two_sub : ¬ (1 - gen 5) ^ 3 ∣ 2 - gen 5 - gen 5 ^ 4 := by
  have h5 : (gen 5 ^ 2) ^ 5 = 1 := by rw [pow_right_comm, gen_pow, one_pow]
  intro h
  have h1 := map_dvd (liftPow (gen 5 ^ 2) h5) h
  rw [map_pow, map_sub, map_sub, map_sub, map_pow, map_one, liftPow_gen, map_ofNat,
    show (gen 5 ^ 2) ^ 4 = gen 5 ^ 3 by
      rw [← pow_mul, show 2 * 4 = 5 + 3 from rfl, pow_add, gen_pow, one_mul]] at h1
  refine not_five_cube_dvd ((pow_dvd_pow_of_dvd ?_ 3).trans h1)
  exact ⟨1 + gen 5, by ring⟩

/-! ### The product of two spheres -/

/-- **The homotopy groups of `Sᵐ × Sⁿ`** vanish in the dimensions `i < min(m, n)`. -/
theorem subsingleton_homotopyGroup_sphere_prod {V F : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}
    [Fact (finrank ℝ V = m + 1)] [Fact (finrank ℝ F = n + 1)] {i : ℕ} (hm : i < m) (hn : i < n)
    (x : sphere (0 : V) 1 × sphere (0 : F) 1) :
    Subsingleton (HomotopyGroup (Fin i) (sphere (0 : V) 1 × sphere (0 : F) 1) x) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  have h1 : Subsingleton (HomotopyGroup (Fin i) (sphere (0 : V) 1) x.1) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := m) Fact.out (by rwa [Nat.card_fin]) _
  have h2 : Subsingleton (HomotopyGroup (Fin i) (sphere (0 : F) 1) x.2) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := n) Fact.out (by rwa [Nat.card_fin]) _
  exact (HomotopyGroup.prodEquiv x.1 x.2).subsingleton

/-- **An example with the group of order 5**: for a smooth action of `ℤ₅` on `S⁶ × S^N`, `N ≥ 6`,
with fixed points `x` and `y`, the difference `Θ_x - Θ_y` is not `2 - t - t⁻¹`. In fact the
difference is divisible by `(1 - t)³`, since `π_i(S⁶ × S^N) = 0` for `i ≤ 5`. -/
theorem tangentDifference_ne_two_sub {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
    [J.Boundaryless]
    {G : Type} [Group G] [TopologicalSpace G] [Finite G] [ChartedSpace HG G] [LieGroup J ∞ G]
    {χ : G →ₜ* Circle} (hG : Nat.card G = 5) (hχ : Injective χ) {V F : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {N : ℕ} (hN : 6 ≤ N) [Fact (finrank ℝ V = 6 + 1)] [Fact (finrank ℝ F = N + 1)]
    [MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1)]
    [ContMDiffSMul J ((𝓡 6).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1)]
    {x y : sphere (0 : V) 1 × sphere (0 : F) 1} (hx : ∀ g : G, g • x = x)
    (hy : ∀ g : G, g • y = y) :
    (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 6).prod (𝓡 N)) hx hy) ≠
      2 - gen (Nat.card G) - gen (Nat.card G) ^ 4 := by
  have hV : finrank ℝ V = 6 + 1 := Fact.out
  have hF : finrank ℝ F = N + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 6
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ N
  have : ContinuousSMul G (sphere (0 : V) 1 × sphere (0 : F) 1) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 6).prod (𝓡 N)) ∞
  have : SimplyConnectedSpace (sphere (0 : V) 1) := TauCeti.simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank, hV]; exact_mod_cast (by omega : 2 < 6 + 1)) 0 zero_le_one
  have : SimplyConnectedSpace (sphere (0 : F) 1) := TauCeti.simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank, hF]; exact_mod_cast (by omega : 2 < N + 1)) 0 zero_le_one
  have h := one_sub_pow_dvd_of_injective J ((𝓡 6).prod (𝓡 N)) hx hy hχ 3 fun i hi => by
    have := subsingleton_homotopyGroup_sphere_prod (V := V) (F := F) (m := 6) (n := N)
      (i := i + 2) (by omega) (by omega) x
    exact subsingleton_groupCohomology_homotopyRep hx
  have key : ∀ q, q = 5 → ¬ (1 - gen q) ^ 3 ∣ 2 - gen q - gen q ^ 4 := by
    rintro _ rfl
    exact not_five_cube_dvd_two_sub
  exact fun he => key _ hG (he ▸ h)

end TopComb
