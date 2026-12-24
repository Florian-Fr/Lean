module

public import TopComb.Cech.InvolutionParity.InvariantRank
public import TopComb.Cech.SmithGysinRational

@[expose] public section

/-!
# Orientation behaviour of involutions and codimensions of fixed point sets

Let `G` be a group of order two acting on a finitistic paracompact Hausdorff space `X`, let
`A ⊆ X` be closed and invariant and let `(X, A)` be of finite type.

* `Cech.even_sub_iff_trivialModTorsion`: if `(X, A)` is a mod `2` cohomology `n`-disk and
  `(X^G, A^G)` a mod `2` cohomology `r`-disk, then `n − r` is even if and only if `G` acts trivially
  on `Ȟⁿ(X, A; ℤ)` modulo torsion.
* `Cech.sphere_parity_iff_trivialModTorsion`: the same for a mod `2` cohomology `n`-sphere `X`,
  where the empty set is a sphere of dimension `−1`.

In both cases the group `Ȟⁿ(X, A; ℤ)` modulo torsion is `ℤ` (for spheres, if `n > 0`), on which
the nontrivial element of `G` acts by `1` or `−1`. These are the parity statements of T. tom Dieck,
*Transformation Groups*, III (4.45), Exercise 7. The proof compares Euler characteristics
(`Cech.eulerChar_add_fixed_eq_sum_invariants`): `(−1)ⁿ + (−1)ʳ = 2 (−1)ⁿ k`, where `k` is the rank
of the invariants of `Ȟⁿ(X, A; ℤ)`.
-/

noncomputable section

open Set CategoryTheory MulAction
open scoped Pointwise

universe u v

namespace TopComb

/-- **A representation is trivial modulo torsion** if every group element acts as the identity on
the quotient of the module by its torsion submodule. -/
def TrivialModTorsion {R : Type*} [CommRing R] {G : Type*} [Group G] {W : Type*} [AddCommGroup W]
    [Module R W] (ρ : Representation R G W) : Prop :=
  ∀ g x, ρ g x - x ∈ Submodule.torsion R W

/-- The rank of the invariants is the rank of the module exactly for representations that are
trivial modulo torsion. -/
theorem invariantsFinrank_eq_iff_trivialModTorsion {R : Type*} [CommRing R] [IsDomain R]
    {G : Type*} [Group G] [Finite G] {W : Type*} [AddCommGroup W] [Module R W]
    [Module.Finite R W] (ρ : Representation R G W) :
    invariantsFinrank ρ = Module.finrank R W ↔ TrivialModTorsion ρ :=
  finrank_invariants_eq_iff_sub_mem_torsion ρ

/-- The rank of the invariants is at most the rank of the module. -/
theorem invariantsFinrank_le {R : Type*} [CommRing R] [IsDomain R] {G : Type*} [Group G]
    {W : Type*} [AddCommGroup W] [Module R W] [Module.Finite R W] (ρ : Representation R G W) :
    invariantsFinrank ρ ≤ Module.finrank R W := by
  have := ρ.invariants.finrank_quotient_add_finrank
  rw [invariantsFinrank]
  omega

/-- **Signs and parity**: for `r ≤ n`, `n − r` is even exactly when `(−1)ʳ = (−1)ⁿ`. -/
theorem even_sub_iff_neg_one_pow_eq {n r : ℕ} (hr : r ≤ n) :
    Even (n - r) ↔ (-1 : ℤ) ^ r = (-1) ^ n := by
  rw [Nat.even_sub hr]
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd r with hs | hs <;>
    simp [hn.neg_one_pow, hs.neg_one_pow, hn, hs, Nat.not_even_iff_odd.2]

namespace Cech

section Zero

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- **`Ȟ⁰(X, A; ℤ)` is torsion-free.** -/
theorem eq_zero_of_nsmul_eq_zero_zero (m : ℕ) (hm : m ≠ 0)
    (x : cohomology PUnit.{1} X A intCoeff.{u} 0) (hx : m • x = 0) : x = 0 := by
  induction m using induction_on_primes generalizing x with
  | zero => exact absurd rfl hm
  | one => rwa [one_smul] at hx
  | prime_mul q a hq ih =>
    have : Fact q.Prime := ⟨hq⟩
    refine ih (fun h => hm (by rw [h, mul_zero])) x ?_
    exact eq_zero_of_prime_smul_eq_zero_zero q (a • x) (by rwa [mul_smul] at hx)

/-- **`Ȟ⁰(X; ℤ)` has positive rank** for a nonempty space `X`, if it is finitely generated. -/
theorem finrank_cohomology_zero_pos [Nonempty X] {B : Set X} (hB : B = ∅)
    [Module.Finite ℤ (cohomology PUnit.{1} X B intCoeff.{u} 0)] :
    0 < Module.finrank ℤ (cohomology PUnit.{1} X B intCoeff.{u} 0) := by
  subst hB
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := exists_reduction_ne_zero (X := X) 2
  refine Nat.pos_of_ne_zero fun h0 => hu ?_
  obtain ⟨a, ha, hau⟩ := Module.finrank_eq_zero_iff.1 h0 u
  have h1 : a.natAbs • u = 0 := by
    rcases Int.natAbs_eq a with h | h <;> rw [h] at hau
    · exact (Nat.cast_smul_eq_nsmul ℤ _ u).symm.trans hau
    · rw [neg_smul, neg_eq_zero] at hau
      exact (Nat.cast_smul_eq_nsmul ℤ _ u).symm.trans hau
  rw [eq_zero_of_nsmul_eq_zero_zero _ (Int.natAbs_ne_zero.2 ha) u h1, map_zero]

end Zero

section Dimensions

variable {X : Type u} [TopologicalSpace X] {A : Set X} {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The dimensions of the mod `p` cohomology of a mod `p` cohomology `n`-disk. -/
theorem finrank_of_isModCohomologyDisk (h : IsModCohomologyDisk p X A n) (j : ℕ) :
    Module.finrank (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) = if j = n then 1 else 0 := by
  have hj := h j
  have : FiniteDimensional (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
    finiteDimensional_of_rankENat_lt_top (by rw [hj]; exact ENat.natCast_lt_top _)
  rw [rankENat_eq_finrank] at hj
  exact_mod_cast hj

/-- The dimensions of the mod `p` cohomology of a mod `p` cohomology `n`-sphere. -/
theorem finrank_of_isModCohomologySphere (h : IsModCohomologySphere p X n) (j : ℕ) :
    Module.finrank (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) =
        (if j = 0 then 1 else 0) + (if j = n then 1 else 0) := by
  have hj := h j
  have : FiniteDimensional (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
    finiteDimensional_of_rankENat_lt_top (by rw [hj]; exact ENat.natCast_lt_top _)
  rw [rankENat_eq_finrank] at hj
  exact_mod_cast hj

/-- **The ranks of the integral cohomology of a mod `p` cohomology `n`-disk** of finite type: `1` in
degree `n` and `0` in the other degrees. -/
theorem finrank_int_of_isModCohomologyDisk (hD : IsModCohomologyDisk p X A n)
    (h : CohomologyFG X A intCoeff.{u}) (j : ℕ) :
    Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} j) = if j = n then 1 else 0 := by
  have hle := finrank_int_le_finrank_mod p h
  simp only [finrank_of_isModCohomologyDisk hD] at hle
  have h0 : ∀ i, i ≠ n → Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) = 0 :=
    fun i hi => by simpa [hi] using hle i
  split_ifs with hj
  · subst hj
    have hχ := (eulerChar_eq_mod p h).trans (gradedEulerChar_of_isModCohomologyDisk hD)
    rw [eulerChar, finsum_eq_single _ j fun i hi => by simp [h0 i hi]] at hχ
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℤ) ≠ 0))
      (hχ.trans (mul_one _).symm)
  · exact h0 j hj

end Dimensions

section Parity

variable {G : Type v} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X]
  [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)

include hG hX in
/-- **Parity of the codimension of the fixed point set of an involution on a mod `2` disk.** Let a
group `G` of order two act on a finitistic paracompact Hausdorff space `X` and let `A ⊆ X` be closed
and invariant, with `(X, A)` of finite type. If `(X, A)` is a mod `2` cohomology `n`-disk and
`(X^G, A^G)` a mod `2` cohomology `r`-disk, `r ≤ n`, then `n − r` is even if and only if `G` acts
trivially on `Ȟⁿ(X, A; ℤ)` modulo torsion. -/
theorem even_sub_iff_trivialModTorsion {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) (h : CohomologyFG X A intCoeff.{u}) {n r : ℕ} (hr : r ≤ n)
    (hD : IsModCohomologyDisk 2 X A n)
    (hF : IsModCohomologyDisk 2 (fixedPoints G X) (Subtype.val ⁻¹' A) r) :
    Even (n - r) ↔ TrivialModTorsion (cohomologyRep intCoeff.{u} n hA) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hf := h.1
  have hrk := finrank_int_of_isModCohomologyDisk hD h
  have key := eulerChar_add_fixed_eq_sum_invariants hG hX hAc hA h
  rw [gradedEulerChar_of_isModCohomologyDisk hF, eulerChar_eq_mod 2 h,
    gradedEulerChar_of_isModCohomologyDisk hD, finsum_eq_single _ n fun i hi => by
      have := invariantsFinrank_le (cohomologyRep intCoeff.{u} i hA)
      rw [hrk i, ite_eq_right hi] at this
      simp [Nat.le_zero.1 this]] at key
  rw [even_sub_iff_neg_one_pow_eq hr, ← invariantsFinrank_eq_iff_trivialModTorsion, hrk n,
    ite_eq_left rfl]
  set k := invariantsFinrank (cohomologyRep intCoeff.{u} n hA)
  constructor
  · intro e
    rw [e] at key
    have h1 : (-1 : ℤ) ^ n * (k : ℤ) = (-1) ^ n * 1 := by push_cast at key; linarith
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℤ) ≠ 0)) h1
  · intro e
    rw [e] at key
    push_cast at key
    linarith

include hG hX in
/-- **The codimension is odd exactly if the involution reverses orientation**: under the hypotheses
of `Cech.even_sub_iff_trivialModTorsion`, `n − r` is odd if and only if `G` acts nontrivially on
`Ȟⁿ(X, A; ℤ)` modulo torsion. -/
theorem odd_sub_iff_not_trivialModTorsion {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) (h : CohomologyFG X A intCoeff.{u}) {n r : ℕ} (hr : r ≤ n)
    (hD : IsModCohomologyDisk 2 X A n)
    (hF : IsModCohomologyDisk 2 (fixedPoints G X) (Subtype.val ⁻¹' A) r) :
    Odd (n - r) ↔ ¬ TrivialModTorsion (cohomologyRep intCoeff.{u} n hA) := by
  rw [← even_sub_iff_trivialModTorsion hG hX hAc hA h hr hD hF, Nat.not_even_iff_odd]

include hG hX in
/-- **Parity for involutions on mod `2` spheres.** Let a group `G` of order two act on a finitistic
paracompact Hausdorff space `X` of finite type that is a mod `2` cohomology `n`-sphere. The set
`X^G` is empty or a mod `2` cohomology `r`-sphere with `r ≤ n`, and `n − r` is even if and only if
`G` acts trivially on `Ȟⁿ(X; ℤ)` modulo torsion, where `r = −1` if `X^G` is empty. -/
theorem sphere_parity_iff_trivialModTorsion (h : CohomologyFG X (∅ : Set X) intCoeff.{u}) {n : ℕ}
    (hS : IsModCohomologySphere 2 X n) :
    (IsEmpty (fixedPoints G X) ∧
        (Odd n ↔ TrivialModTorsion
          (cohomologyRep (G := G) intCoeff.{u} n (smul_empty_subset (Y := X))))) ∨
      ∃ r ≤ n, IsModCohomologySphere 2 (fixedPoints G X) r ∧
        (Even (n - r) ↔
          TrivialModTorsion
            (cohomologyRep (G := G) intCoeff.{u} n (smul_empty_subset (Y := X)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hf := h.1
  have hne : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 := (rankENat_cohomology_of_isEmpty 2 (∅ : Set X) 0).symm.trans (hS 0)
    have h1 : 0 = (if 0 = 0 then 1 else 0) + if 0 = n then 1 else 0 := by exact_mod_cast h0
    rw [ite_eq_left rfl] at h1
    omega
  have hquot := cohomologyFG_quotient_of_card_eq_prime hG hX isClosed_empty
    (smul_empty_subset (Y := X)) h
  have key := eulerChar_add_fixed_eq_sum_invariants hG hX isClosed_empty
    (smul_empty_subset (Y := X)) h
  have hle : ∀ i, Module.finrank ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} i) ≤ _ :=
    finrank_int_le_finrank_mod 2 h
  simp only [finrank_of_isModCohomologySphere hS] at hle
  have hχ := (eulerChar_eq_mod 2 h).trans (gradedEulerChar_of_isModCohomologySphere hS)
  rw [hχ] at key
  -- the invariants: rank at most one in the degrees `0` and `n`
  have hinv := fun i => invariantsFinrank_le
    (cohomologyRep (G := G) intCoeff.{u} i (smul_empty_subset (Y := X)))
  -- the main formula, in terms of the Euler characteristic `e` of the fixed point set
  have main : ∀ e : ℤ, gradedEulerChar (ZMod 2) (fun j => (cohomology PUnit.{1} (fixedPoints G X)
        (Subtype.val ⁻¹' (∅ : Set X)) (Smith.fieldCoeff.{0, u} (ZMod 2)) j : Type u)) = e →
      (e = 1 + (-1) ^ n ↔
        TrivialModTorsion
          (cohomologyRep (G := G) intCoeff.{u} n (smul_empty_subset (Y := X)))) := by
    intro e he
    rw [he] at key
    rw [← invariantsFinrank_eq_iff_trivialModTorsion]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ i, i ≠ 0 → Module.finrank ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} i) = 0 :=
        fun i hi => by simpa [hi] using hle i
      rw [eulerChar, finsum_eq_single _ 0 fun i hi => by simp [h0 i hi]] at hχ
      rw [finsum_eq_single _ 0 fun i hi => by
        have := hinv i
        rw [h0 i hi] at this
        simp [Nat.le_zero.1 this]] at key
      norm_num at hχ key ⊢
      omega
    · have h0 : ∀ i, i ≠ 0 → i ≠ n →
          Module.finrank ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} i) = 0 :=
        fun i hi hi' => by simpa [hi, hi'] using hle i
      have hl0 := hle 0
      have hln := hle n
      simp only [↓reduceIte, ite_eq_right hn.ne, ite_eq_right hn.ne'] at hl0 hln
      -- the invariants of `Ȟ⁰` have rank one
      have h1 : 0 < invariantsFinrank
          (cohomologyRep (G := G) intCoeff.{u} 0 (smul_empty_subset (Y := X))) := by
        have := hquot.1 0
        rw [← finrank_quotient_cohomology_eq_invariants (smul_empty_subset (Y := X)) 0]
        have : Nonempty (orbitRel.Quotient G X) := hne.map (Quotient.mk _)
        exact finrank_cohomology_zero_pos (image_empty _)
      have hi0 := hinv 0
      have hs : ∀ f : ℕ → ℤ, (∀ i, i ≠ 0 → i ≠ n → f i = 0) → ∑ᶠ i, f i = f 0 + f n := by
        intro f hf0
        rw [finsum_eq_sum_of_support_subset (s := {0, n}) f fun i hi => by
          by_contra hc
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff, not_or] at hc
          exact hi (hf0 i hc.1 hc.2), Finset.sum_pair hn.ne]
      rw [eulerChar, hs _ fun i hi hi' => by simp [h0 i hi hi']] at hχ
      rw [hs _ fun i hi hi' => by
        have := hinv i
        rw [h0 i hi hi'] at this
        simp [Nat.le_zero.1 this]] at key
      rcases Nat.even_or_odd n with hev | hodd
      · rw [hev.neg_one_pow] at hχ key ⊢
        push_cast at key
        omega
      · rw [hodd.neg_one_pow] at hχ key ⊢
        push_cast at key
        omega
  rcases fixed_isModCohomologySphere (IsPGroup.of_card (n := 1) (by rw [hG, pow_one])) hX hS with
    ⟨hE, -⟩ | ⟨r, hr, hF, -⟩
  · refine Or.inl ⟨hE, ?_⟩
    rw [← main 0 gradedEulerChar_of_isEmpty]
    rcases Nat.even_or_odd n with hev | hodd
    · simp [hev.neg_one_pow, hev]
    · simp [hodd.neg_one_pow, hodd]
  · refine Or.inr ⟨r, hr, hF, ?_⟩
    rw [← main _ (gradedEulerChar_of_isModCohomologySphere hF), even_sub_iff_neg_one_pow_eq hr]
    exact (add_right_inj 1).symm

end Parity

end Cech

end TopComb
