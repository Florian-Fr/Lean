module

public import TopComb.CechBorel.OddPrimeParity
public import TopComb.CechBorel.DualityProducts
public import TopComb.Cech.FloydEuler

/-!
# Ranks in even and odd degrees

For a sequence `f : ℕ → ℕ` of ranks that vanish in degrees `≥ K` the sums `evenRank f K` and
`oddRank f K` are the total ranks in even and in odd degrees.

* `CechBorel.evenRank_sub_oddRank_dvd`: Floyd's congruence for the Euler characteristics in terms of
  these sums, for a group of prime order acting on a finitistic space;
* `CechBorel.evenRank_le_of_trivial`, `CechBorel.oddRank_le_of_trivial`: the ranks of the fixed
  point set in even and in odd degrees are at most those of the space if the prime is odd and the
  action on cohomology is trivial;
* `Cech.IsCohomologySphereProduct.evenRank_eq`: the values for cohomology products of two spheres.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb

section Sequences

/-- The sum of the values `f 0, f 2, …, f (2 K − 2)`. -/
def evenRank (f : ℕ → ℕ) (K : ℕ) : ℕ := ∑ i ∈ Finset.range K, f (2 * i)

/-- The sum of the values `f 1, f 3, …, f (2 K − 1)`. -/
def oddRank (f : ℕ → ℕ) (K : ℕ) : ℕ := ∑ i ∈ Finset.range K, f (2 * i + 1)

theorem sum_range_eq_evenRank_add_oddRank (f : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ Finset.range (2 * K), f i = evenRank f K + oddRank f K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [evenRank, oddRank, Finset.sum_range_succ, Finset.sum_range_succ, ← evenRank, ← oddRank,
      Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem sum_range_sign_eq (f : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ Finset.range (2 * K), (-1 : ℤ) ^ i * (f i : ℤ) =
      (evenRank f K : ℤ) - oddRank f K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [evenRank, oddRank, Finset.sum_range_succ, Finset.sum_range_succ, ← evenRank, ← oddRank,
      Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
    push_cast
    rw [one_pow]
    ring

theorem evenRank_add (f f' : ℕ → ℕ) (K : ℕ) :
    evenRank (fun i => f i + f' i) K = evenRank f K + evenRank f' K := Finset.sum_add_distrib

theorem oddRank_add (f f' : ℕ → ℕ) (K : ℕ) :
    oddRank (fun i => f i + f' i) K = oddRank f K + oddRank f' K := Finset.sum_add_distrib

theorem evenRank_ite {d K : ℕ} (hd : d < 2 * K) :
    evenRank (fun i => if i = d then 1 else 0) K = if Even d then 1 else 0 := by
  rw [evenRank]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    rw [Finset.sum_eq_single e (fun i _ hi => ite_eq_right (by omega))
      fun h => absurd (Finset.mem_range.2 (by omega)) h, ite_eq_left (by omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h' : 2 * i = d =>
      h (h' ▸ even_two_mul i)

theorem oddRank_ite {d K : ℕ} (hd : d < 2 * K) :
    oddRank (fun i => if i = d then 1 else 0) K = if Even d then 0 else 1 := by
  rw [oddRank]
  split_ifs with h
  · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h' : 2 * i + 1 = d => ?_
    exact Nat.not_even_iff_odd.2 (odd_two_mul_add_one i) (h' ▸ h)
  · obtain ⟨e, rfl⟩ := Nat.not_even_iff_odd.1 h
    rw [Finset.sum_eq_single e (fun i _ hi => ite_eq_right (by omega))
      fun h => absurd (Finset.mem_range.2 (by omega)) h, ite_eq_left rfl]

/-- A value in an even degree is at most the sum over the even degrees. -/
theorem le_evenRank (f : ℕ → ℕ) {K i : ℕ} (hi : i < 2 * K) (h : Even i) : f i ≤ evenRank f K := by
  obtain ⟨e, rfl⟩ := h
  rw [← two_mul]
  exact Finset.single_le_sum (f := fun i => f (2 * i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))

/-- A value in an odd degree is at most the sum over the odd degrees. -/
theorem le_oddRank (f : ℕ → ℕ) {K i : ℕ} (hi : i < 2 * K) (h : Odd i) : f i ≤ oddRank f K := by
  obtain ⟨e, rfl⟩ := h
  exact Finset.single_le_sum (f := fun i => f (2 * i + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))

/-- Small multiples of an odd prime. -/
theorem eq_zero_or_of_prime_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d : ℤ} (hd : (p : ℤ) ∣ d)
    (h₁ : -4 ≤ d) (h₂ : d ≤ 4) : d = 0 ∨ p = 3 ∧ (d = 3 ∨ d = -3) := by
  by_cases h0 : d = 0
  · exact .inl h0
  · have h2 := hp.two_le
    have hle : (p : ℤ) ≤ |d| := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
    have hle' : |d| ≤ 4 := abs_le.2 ⟨h₁, h₂⟩
    have h4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by decide)
    obtain rfl : p = 3 := by omega
    exact .inr ⟨rfl, by omega⟩

end Sequences

namespace CechBorel

open TopComb.Cech

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

variable (p) in
/-- The dimensions of the groups `Ȟⁱ(Y; ℤ_p)`. -/
def cohomologyRank (Y : Type u) [TopologicalSpace Y] (i : ℕ) : ℕ :=
  finrank (ZMod p) (CohomologyGroup (ZMod p) Y i)

theorem gradedEulerChar_eq {Y : Type u} [TopologicalSpace Y] {K : ℕ}
    (h : ∀ i, 2 * K ≤ i → Subsingleton (CohomologyGroup (ZMod p) Y i)) :
    gradedEulerChar (ZMod p) (fun j => (CohomologyGroup (ZMod p) Y j : Type u)) =
      (evenRank (cohomologyRank p Y) K : ℤ) - oddRank (cohomologyRank p Y) K := by
  rw [← sum_range_sign_eq]
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hK
  have := h i (by omega)
  refine hi ?_
  dsimp only
  rw [finrank_zero_of_subsingleton (R := ZMod p) (M := CohomologyGroup (ZMod p) Y i), Nat.cast_zero,
    mul_zero]

theorem totalRank_eq_evenRank_add_oddRank {Y : Type u} [TopologicalSpace Y] {K N : ℕ}
    (hK : N < 2 * K) (h : ∀ i, N < i → Subsingleton (CohomologyGroup (ZMod p) Y i)) :
    totalRank (ZMod p) Y N = evenRank (cohomologyRank p Y) K + oddRank (cohomologyRank p Y) K := by
  rw [← sum_range_eq_evenRank_add_oddRank]
  refine Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_
  have := h i (by simpa using hi)
  exact finrank_zero_of_subsingleton

variable (hX : Finitistic X) {K : ℕ}
  (hK : ∀ i, 2 * K ≤ i → Subsingleton (CohomologyGroup (ZMod p) X i))
  (hK' : ∀ i, 2 * K ≤ i →
    Subsingleton (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i))
  [hf : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) X i)]

include hG hX hK hK' hf in
/-- **Floyd's congruence** `χ(F) ≡ χ(X) (mod p)`, with the ranks in even and odd degrees. -/
theorem evenRank_sub_oddRank_dvd : (p : ℤ) ∣
    ((evenRank (cohomologyRank p X) K : ℤ) - oddRank (cohomologyRank p X) K) -
      ((evenRank (cohomologyRank p (MulAction.fixedPoints G X)) K : ℤ) -
        oddRank (cohomologyRank p (MulAction.fixedPoints G X)) K) := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h := floyd_euler_modEq (G := G) (X := X) (A := ∅) (smul_empty_subset (G := G))
    (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty hG hg hX (by
      rw [tsum_eq_sum (s := Finset.range (2 * K)) fun i hi => by
        have := hK i (by simpa using hi)
        exact rankENat_eq_zero (A := CohomologyGroup (ZMod p) X i)]
      refine WithTop.sum_lt_top.2 fun i _ => ?_
      exact (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) X i)).trans_lt
        (ENat.natCast_lt_top _))
  have e : gradedEulerChar (ZMod p)
      (fun j => (fixedPointsCohomology G X p (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ j : Type u)) =
        gradedEulerChar (ZMod p)
          (fun j => (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) j : Type u)) := rfl
  rw [e, gradedEulerChar_eq hK'] at h
  exact Int.modEq_iff_dvd.1 (h.trans (congrArg (· % (p : ℤ)) (gradedEulerChar_eq hK)))

variable (hp : p ≠ 2)
  (hT : ∀ (g : G) n, smulCohomologyMap (Fp.{u} p) n (smul_empty_subset (X := X)) g = 𝟙 _)

include hG hX hK hK' hf hp hT in
theorem sum_cohomologyRank_le_of_trivial (k : ℕ) :
    ∑ i ∈ Finset.range K, cohomologyRank p (MulAction.fixedPoints G X) (2 * i + k) ≤
      ∑ i ∈ Finset.range K, cohomologyRank p X (2 * i + k) := by
  have hf' := (finiteDimensional_and_sum_finrank_fixedPoints_le (N := 2 * K) hG hX fun i hi =>
    hK i hi.le).1
  have h := tsum_rank_fixed_le_of_trivial_mod hp hG (smul_empty_subset (X := X)) hT isClosed_empty
    hX k
  have key : ∀ (Y : Type u) [TopologicalSpace Y]
      (_ : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i)),
      (∀ i, 2 * K ≤ i → Subsingleton (CohomologyGroup (ZMod p) Y i)) →
      ∑' i, rankENat (ZMod p) (CohomologyGroup (ZMod p) Y (k + 2 * i)) =
        ((∑ i ∈ Finset.range K, cohomologyRank p Y (2 * i + k) : ℕ) : ℕ∞) := fun Y _ _ h => by
    rw [tsum_eq_sum (s := Finset.range K) fun i hi => by
      have hi' : K ≤ i := by simpa using hi
      have := h (k + 2 * i) (by omega)
      exact rankENat_eq_zero, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm (2 * i) k]
    exact rankENat_eq_finrank
  have h₁ := key X hf hK
  have h₂ := key (MulAction.fixedPoints G X) hf' hK'
  exact_mod_cast (h₂.symm.trans_le h).trans_eq h₁

include hG hX hK hK' hf hp hT in
/-- The rank of the fixed point set in even degrees. -/
theorem evenRank_le_of_trivial : evenRank (cohomologyRank p (MulAction.fixedPoints G X)) K ≤
    evenRank (cohomologyRank p X) K :=
  sum_cohomologyRank_le_of_trivial hG hX hK hK' hp hT 0

include hG hX hK hK' hf hp hT in
/-- The rank of the fixed point set in odd degrees. -/
theorem oddRank_le_of_trivial : oddRank (cohomologyRank p (MulAction.fixedPoints G X)) K ≤
    oddRank (cohomologyRank p X) K :=
  sum_cohomologyRank_le_of_trivial hG hX hK hK' hp hT 1

end CechBorel

namespace Cech

open CechBorel

/-- **Ranks of cohomology products of two spheres** in even and in odd degrees. -/
theorem IsCohomologySphereProduct.evenRank_eq {p : ℕ} [Fact p.Prime] {X : Type u}
    [TopologicalSpace X] {n m K : ℕ} (h : IsCohomologySphereProduct (ZMod p) X n m)
    (hK : n + m < 2 * K) :
    evenRank (cohomologyRank p X) K = (((1 + if Even n then 1 else 0) + if Even m then 1 else 0) +
        if Even (n + m) then 1 else 0) ∧
      oddRank (cohomologyRank p X) K = ((if Even n then 0 else 1) + if Even m then 0 else 1) +
        if Even (n + m) then 0 else 1 := by
  have e : cohomologyRank p X = fun i => (((if i = 0 then 1 else 0) + if i = n then 1 else 0) +
      if i = m then 1 else 0) + if i = n + m then 1 else 0 := funext fun i => (h.finrank_eq i).2
  rw [e]
  constructor
  · rw [evenRank_add, evenRank_add, evenRank_add, evenRank_ite (by omega), evenRank_ite (by omega),
      evenRank_ite (by omega), evenRank_ite hK, ite_eq_left Even.zero]
  · rw [oddRank_add, oddRank_add, oddRank_add, oddRank_ite (by omega), oddRank_ite (by omega),
      oddRank_ite (by omega), oddRank_ite hK, ite_eq_left Even.zero, zero_add]

end Cech

end TopComb
