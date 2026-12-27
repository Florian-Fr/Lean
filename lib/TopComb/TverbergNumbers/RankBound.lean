module

public import TopComb.TverbergNumbers.RankForm
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The rank bound for functions cohomologous to the cup power of the carry cocycle

* `finrank_le_of_form`: let `B` be a nondegenerate bilinear form on `V`, and let `B` restricted to
  `ker (T ^ (a + 1)) × ker (T ^ a)` be a sum of `N` products of linear forms. Then
  `dim V ≤ rank (T ^ a) + rank (T ^ (a + 1)) + N`;
* `div_pi_pow_le_card_support`: if `∑ c, h c * z c = η * ∑ c, carryProduct c * z c` for all label
  cycles `z`, with `η ≠ 0`, then `h` has at least `(p / π) ^ n` nonzero values;
* `div_four_pow_le_card_support`: the same with `4` in place of `π`.

This is the rank bound of Section 3 of A. Lopez, P. Soberón, *Asymptotically sharp bounds for the
number of Tverberg partitions*, arXiv:2612.22686, for an odd prime.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Module LinearMap

/-- Let `B` be a bilinear form on `V` with `B P = 0` only for `P = 0`, and `T` an operator. If the
restriction of `B` to `ker (T ^ (a + 1)) × ker (T ^ a)` is `∑ i, h i * ℓ i P * ρ i R`, then
`dim V - rank (T ^ a) - rank (T ^ (a + 1))` is at most the number of nonzero `h i`. -/
theorem finrank_le_of_form {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [DecidableEq K] (B : V →ₗ[K] Dual K V)
    (hB : ∀ P, B P = 0 → P = 0)
    (T : End K V) (a : ℕ) (h : ι → K) (ℓ ρ : ι → Dual K V)
    (hform : ∀ P R, (T ^ (a + 1)) P = 0 → (T ^ a) R = 0 → B P R = ∑ i, h i * ℓ i P * ρ i R) :
    finrank K V ≤ finrank K (range (T ^ a)) + finrank K (range (T ^ (a + 1))) +
      (Finset.univ.filter fun i => h i ≠ 0).card := by
  classical
  set s := Finset.univ.filter fun i => h i ≠ 0 with hs
  -- the rows on which all linear forms with a nonzero coefficient vanish
  let Φ : ker (T ^ (a + 1)) →ₗ[K] (s → K) :=
    LinearMap.pi fun i => (ℓ i.1).comp (ker (T ^ (a + 1))).subtype
  have h1 := finrank_range_add_finrank_ker Φ
  have h2 : finrank K (range Φ) ≤ s.card := by
    simpa using Submodule.finrank_le (range Φ)
  have hX : ∀ x : ker Φ, B x.1.1 ∈ (ker (T ^ a)).dualAnnihilator := fun x => by
    rw [Submodule.mem_dualAnnihilator]
    intro R hR
    rw [hform _ _ x.1.2 hR]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : h i = 0
    · rw [hi, zero_mul, zero_mul]
    · have h3 : ℓ i x.1.1 = 0 :=
        congrFun (mem_ker.1 x.2) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      rw [h3, mul_zero, zero_mul]
  let Ψ : ker Φ →ₗ[K] (ker (T ^ a)).dualAnnihilator :=
    LinearMap.codRestrict _ (B.comp ((ker (T ^ (a + 1))).subtype.comp (ker Φ).subtype)) hX
  have h3 : finrank K (ker Φ) ≤ finrank K (ker (T ^ a)).dualAnnihilator := by
    refine finrank_le_finrank_of_injective (f := Ψ) ((injective_iff_map_eq_zero Ψ).2 fun x hx => ?_)
    have h4 : B x.1.1 = 0 := congrArg Subtype.val hx
    exact Subtype.ext (Subtype.ext (hB _ h4))
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker (T ^ a))
  have h5 := finrank_range_add_finrank_ker (T ^ a)
  have h6 := finrank_range_add_finrank_ker (T ^ (a + 1))
  omega

variable {p : ℕ}

/-- The bilinear form `∑ c, carryProduct c * (labelWeight c * P c * R c)` on the functions of degree
less than `a` in every variable. -/
def labelForm (p a n : ℕ) [NeZero p] : LowDegree p a n →ₗ[ZMod p] Dual (ZMod p) (LowDegree p a n) :=
  ∑ c : Fin n → ZMod p,
    (carryProduct c * labelWeight n c) • (evalLowDegree c).smulRight (evalLowDegree c)

variable [Fact p.Prime]

theorem labelForm_apply {a n : ℕ} (P R : LowDegree p a n) :
    labelForm p a n P R = ∑ c, carryProduct c * (labelWeight n c * P.1 c * R.1 c) := by
  simp only [labelForm, LinearMap.sum_apply, LinearMap.smul_apply, smulRight_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => by
    change _ * (P.1 c * R.1 c) = _
    ring

/-- Let `p` be an odd prime and `n` even. If a function `h` of `n` labels satisfies
`∑ c, h c * z c = η * ∑ c, carryProduct c * z c` for all label cycles `z`, with a constant `η ≠ 0`,
then at least `(p / π) ^ n` values of `h` are nonzero. This is the rank bound in Section 3 of
arXiv:2612.22686 for an odd prime, with `π` in place of `4`. -/
theorem div_pi_pow_le_card_support (hp2 : p ≠ 2) {n : ℕ} (hn : Even n)
    {h : (Fin n → ZMod p) → ZMod p} {η : ZMod p} (hη : η ≠ 0)
    (hh : ∀ z : (Fin n → ZMod p) → ZMod p, IsLabelCycle z →
      ∑ c, h c * z c = η * ∑ c, carryProduct c * z c) :
    ((p : ℝ) / Real.pi) ^ n ≤ (Finset.univ.filter fun c => h c ≠ 0).card := by
  have hprime := (Fact.out : p.Prime)
  obtain ⟨a, hp⟩ := hprime.odd_of_ne_two hp2
  have ha : 1 ≤ a := by have := hprime.two_le; omega
  have h1 := finrank_le_of_form (η • labelForm p a n) (fun P hP => ?_)
    (lowDegreeShift p a n - 1) a h
    (fun c => labelWeight n c • evalLowDegree c) (fun c => evalLowDegree c) (fun P R hP hR => ?_)
  · have h2 := rank_lowDegree_ge ha hp n
    have h3 : (finrank (ZMod p) (LowDegree p a n) : ℝ) ≤ rankSeq (lowDegreeShift p a n) a +
        rankSeq (lowDegreeShift p a n) (a + 1) + (Finset.univ.filter fun c => h c ≠ 0).card := by
      exact_mod_cast h1
    linarith
  · have hP' : labelForm p a n P = 0 := (smul_eq_zero.1 hP).resolve_left hη
    refine Subtype.ext (eq_zero_of_form hp hn P.2 fun R hR => ?_)
    have h2 := labelForm_apply P (⟨R, hR⟩ : LowDegree p a n)
    rw [hP'] at h2
    simp only [carryProduct_eq] at h2
    exact h2.symm
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, labelForm_apply, smul_eq_mul,
      ← hh _ (isLabelCycle_mul hp hP hR)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ = h c * (labelWeight n c * P.1 c) * R.1 c
    ring

/-- Let `p` be an odd prime and `n` even. If a function `h` of `n` labels satisfies
`∑ c, h c * z c = η * ∑ c, carryProduct c * z c` for all label cycles `z`, with a constant `η ≠ 0`,
then at least `(p / 4) ^ n` values of `h` are nonzero. This is the rank bound in Section 3 of
arXiv:2612.22686 for an odd prime. -/
theorem div_four_pow_le_card_support (hp2 : p ≠ 2) {n : ℕ} (hn : Even n)
    {h : (Fin n → ZMod p) → ZMod p} {η : ZMod p} (hη : η ≠ 0)
    (hh : ∀ z : (Fin n → ZMod p) → ZMod p, IsLabelCycle z →
      ∑ c, h c * z c = η * ∑ c, carryProduct c * z c) :
    ((p : ℝ) / 4) ^ n ≤ (Finset.univ.filter fun c => h c ≠ 0).card := by
  refine le_trans ?_ (div_pi_pow_le_card_support hp2 hn hη hh)
  have := Real.pi_le_four
  have := Real.pi_pos
  gcongr

end TopComb.TverbergNumbers
