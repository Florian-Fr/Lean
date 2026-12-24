module

public import TopComb.BorelCech.CircleProjectiveCharts

/-!
# The normal representations of circle actions on cohomology complex projective spaces

Let the circle act locally smoothly on the closed manifold `X ∼_ℤ CPʰ`, let `a` be a generator of
`Ȟ²(X; ℤ)` and let `α ∈ Ȟ²_{S¹}(X; ℤ)` restrict to `a`. Let `C` run through the components of the
fixed set, `C ∼_ℤ CP^{h_C}`, and let `c_C t` be the value of `α` at the points of `C`. Let `x` be a
point of the component `C₀` with the normal representation `∑ η^{m_i}`.

* `BorelCech.natAbs_prod_eq`: **Theorem VII.5.5** of Bredon, *Introduction to Compact Transformation
  Groups*, p. 397: `∏ m_i = ± ∏_{C ≠ C₀} (c_{C₀} - c_C)^{h_C + 1}`. For every prime power `q` the
  number of the `m_i` divisible by `q` is the sum of the numbers `h_C + 1` over the `C ≠ C₀` with
  `q ∣ c_{C₀} - c_C` (`BorelCech.card_filter_dvd_eq`): both numbers are half the codimension of `C₀`
  in the component of the fixed set of `C_q ⊂ S¹`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

/-- **Products determined by divisibility by prime powers**: if for every prime power `pʳ`, `r ≥ 1`,
the number of the `u_i` divisible by `pʳ` is the sum of the `w_j` over the `j` with `pʳ ∣ v_j`, then
`∏ u_i = ∏ v_j ^ w_j`. -/
theorem prod_eq_prod_pow_of_card {ι κ : Type*} (t : Finset ι) (s : Finset κ) {u : ι → ℕ}
    {v w : κ → ℕ} (hu : ∀ i ∈ t, u i ≠ 0) (hv : ∀ j ∈ s, v j ≠ 0)
    (h : ∀ p r : ℕ, p.Prime → r ≠ 0 →
      (t.filter fun i => p ^ r ∣ u i).card = ∑ j ∈ s with p ^ r ∣ v j, w j) :
    ∏ i ∈ t, u i = ∏ j ∈ s, v j ^ w j := by
  refine Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.2 hu)
    (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hv j hj)) fun p => ?_
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  let b := ∑ i ∈ t, u i + ∑ j ∈ s, v j + 1
  have hub : ∀ i ∈ t, u i < p ^ b := fun i hi =>
    (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos
      ((Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hi).trans (by omega)))
  have hvb : ∀ j ∈ s, v j < p ^ b := fun j hj =>
    (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos
      ((Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hj).trans (by omega)))
  have h₁ : ∀ n : ℕ, n ≠ 0 → n < p ^ b → n.factorization p =
      ∑ r ∈ Finset.Ico 1 b, if p ^ r ∣ n then 1 else 0 := fun n hn hnb => by
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.pos_of_ne_zero hn) hnb,
      Finset.card_filter]
  rw [Nat.factorization_prod hu, Nat.factorization_prod fun j hj => pow_ne_zero _ (hv j hj),
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun i hi => h₁ (u i) (hu i hi) (hub i hi), Finset.sum_comm (s := t)]
  have h₂ : ∀ j ∈ s, (v j ^ w j).factorization p =
      ∑ r ∈ Finset.Ico 1 b, if p ^ r ∣ v j then w j else 0 := fun j hj => by
    rw [Nat.factorization_pow, Finsupp.smul_apply, h₁ _ (hv j hj) (hvb j hj), smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl h₂, Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h₃ : r ≠ 0 := by
    have := (Finset.mem_Ico.1 hr).1
    omega
  exact (Finset.card_filter _ _).symm.trans ((h p r hp h₃).trans (Finset.sum_filter _ _))

section Normal

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [ConnectedSpace X] (hS : IsLocallySmooth Circle X) {d : ℕ}
  (hM : Cech.IsLocallyEuclidean d X) {h : ℕ} {a : Cech.CohomologyGroup ℤ X (2 * 1)}
  (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
    ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * 1) a ^ (j : ℕ))
  {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * 1)}
  (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * 1) α) =
    of (Cech.CohomologyGroup ℤ X) (2 * 1) a)
  [Fintype (ConnectedComponents (fixedPoints Circle X))]
  (c : ConnectedComponents (fixedPoints Circle X) → ℤ)
  (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x))

include hS hM ha hα hc

omit [Fintype (ConnectedComponents (fixedPoints Circle X))] in
/-- **Large primes separate the components of the fixed set**: for large primes `p` the coefficients
of `α` at two components are congruent modulo `p` only if the components are equal. -/
theorem exists_forall_prime_dvd_iff : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
    ∀ C C' : ConnectedComponents (fixedPoints Circle X), (p : ℤ) ∣ c C - c C' ↔ C = C' := by
  have hfin := finite_range_stabilizer_of_locallySmooth isFiniteDimRealLieGroup_circle hS
  obtain ⟨N, hN⟩ := exists_fixedPoints_circleRoots_eq hfin
  refine ⟨N, fun p hp hNp C C' => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h₁ => ?_, fun h₁ => by rw [h₁, sub_self]; exact dvd_zero _⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C'
  have h₂ := (mem_rootsComponent_iff_dvd hfin p
    (fun r => isOpen_connectedComponent_rootsFixed hS _) (fun r => cohomologyFG_rootsFixed hS hM _)
    ha hα 1 x.2 y.2).2 (by rw [pow_one, hc, hc]; exact h₁)
  have h₃ : (y : X) ∈ connectedComponentIn (fixedPoints Circle X) (x : X) := by
    have h₄ : fixedPoints (Cech.circleRoots (p ^ 1)) X = fixedPoints Circle X :=
      hN _ (by rwa [pow_one])
    exact congrArg (fun S : Set X => connectedComponentIn S (x : X)) h₄ ▸ h₂
  rw [connectedComponentIn_eq_image x.2] at h₃
  obtain ⟨z, hz, hzy⟩ := h₃
  obtain rfl : z = y := Subtype.ext hzy
  exact (ConnectedComponents.coe_eq_coe'.2 hz).symm

omit [Fintype (ConnectedComponents (fixedPoints Circle X))] in
/-- The coefficients of `α` at different components of the fixed set are different. -/
theorem injective_coeff : Function.Injective c := fun C C' h₁ => by
  obtain ⟨N, hN⟩ := exists_forall_prime_dvd_iff hS hM ha hα c hc
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (N + 1)
  exact (hN p hp' (by omega) C C').1 (by rw [h₁, sub_self]; exact dvd_zero _)

variable (hcl : ∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C))
  {h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ}
  (hC : ∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) (n' C))
  (hn' : ∀ C, 1 ≤ n' C ∧ Even (n' C))

include hcl hC hn'

/-- **The numbers of the weights divisible by a prime power**: with the notation of
`BorelCech.natAbs_prod_eq`, for a prime power `q = pʳ` the number of the `m_i` divisible by `q` is
the sum of the `h_C + 1` over the components `C ≠ C₀` with `q ∣ c_{C₀} - c_C`. -/
theorem card_filter_dvd_eq [DecidableEq (ConnectedComponents (fixedPoints Circle X))]
    (x : fixedPoints Circle X) {l : ℕ} {m : Fin l → ℤ}
    (hm : HasNormalRepresentation (x : X) m) (p r : ℕ) (hp : p.Prime) :
    (Finset.univ.filter fun i => ((p ^ r : ℕ) : ℤ) ∣ m i).card =
      ∑ C ∈ Finset.univ.erase (ConnectedComponents.mk x) with
        ((p ^ r : ℕ) : ℤ) ∣ c (ConnectedComponents.mk x) - c C, (h' C + 1) := by
  obtain ⟨s, hs⟩ := hm.exists_isLocallyEuclidean hS
  have key : ∀ p r : ℕ, p.Prime → s + 2 * (Finset.univ.filter fun i =>
      ((p ^ r : ℕ) : ℤ) ∣ m i).card + 2 = 2 * (∑ C ∈ Finset.univ.erase (ConnectedComponents.mk x)
        with ((p ^ r : ℕ) : ℤ) ∣ c (ConnectedComponents.mk x) - c C, (h' C + 1) +
          (h' (ConnectedComponents.mk x) + 1)) := fun p r hp => by
    have : Fact p.Prime := ⟨hp⟩
    rw [dim_add_two_eq hS hM ha hα hcl hC hn' c hc p r x.2 (hs (p ^ r) (pow_ne_zero _ hp.ne_zero)),
      hc x, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (ConnectedComponents.mk x)),
      ite_eq_left (by rw [sub_self]; exact dvd_zero _)]
  -- the dimension of the component of the fixed set of the circle
  obtain ⟨N, hN⟩ := exists_forall_prime_dvd_iff hS hM ha hα c hc
  obtain ⟨P, hP, hP'⟩ := Nat.exists_infinite_primes (N + ∑ i, (m i).natAbs + 1)
  have h₁ : (Finset.univ.filter fun i => ((P ^ 1 : ℕ) : ℤ) ∣ m i) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ h => by
      rw [pow_one] at h
      have h₂ := Nat.le_of_dvd (Int.natAbs_pos.2 (hm.1 i)) (Int.natCast_dvd.1 h)
      have h₃ := Finset.single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
  have h₂ : ((Finset.univ.erase (ConnectedComponents.mk x)).filter fun C =>
      ((P ^ 1 : ℕ) : ℤ) ∣ c (ConnectedComponents.mk x) - c C) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun C hC h => by
      rw [pow_one, hN P hP' (by omega)] at h
      exact (Finset.mem_erase.1 hC).1 h.symm
  have h₃ := key P 1 hP'
  rw [h₁, h₂, Finset.card_empty, Finset.sum_empty] at h₃
  have h₄ := key p r hp
  omega

/-- **The product of the weights of the normal representation** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.5.5, p. 397). Let the circle act locally smoothly on the
connected closed manifold `X ∼_ℤ CPʰ`, let `a` be a generator of `Ȟ²(X; ℤ)` and let
`α ∈ Ȟ²_{S¹}(X; ℤ)` restrict to `a`. Let `C ∼_ℤ P^{h_C}(n_C)`, `n_C` even, be the components of the
fixed set, and let `c_C t` be the value of `α` at the points of `C`. If `∑ η^{m_i}` is the normal
representation at a point of the component `C₀`, then
`∏ m_i = ± ∏_{C ≠ C₀} (c_{C₀} - c_C)^{h_C + 1}`. -/
theorem natAbs_prod_eq [DecidableEq (ConnectedComponents (fixedPoints Circle X))]
    (x : fixedPoints Circle X) {l : ℕ} {m : Fin l → ℤ}
    (hm : HasNormalRepresentation (x : X) m) :
    (∏ i, m i).natAbs = (∏ C ∈ Finset.univ.erase (ConnectedComponents.mk x),
      (c (ConnectedComponents.mk x) - c C) ^ (h' C + 1)).natAbs := by
  rw [Int.natAbs_prod, Int.natAbs_prod]
  simp only [Int.natAbs_pow]
  refine prod_eq_prod_pow_of_card _ _ (fun i _ => Int.natAbs_ne_zero.2 (hm.1 i)) (fun C hC => ?_)
    fun p r hp _ => ?_
  · rw [Int.natAbs_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_erase.1 hC).1 (injective_coeff hS hM ha hα c hc h.symm)
  · simp only [← Int.natCast_dvd]
    exact card_filter_dvd_eq hS hM ha hα c hc hcl hC hn' x hm p r hp

end Normal

end TopComb.BorelCech
