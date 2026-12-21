module

public import Mathlib.Algebra.Field.ZMod
public import TopComb.Cohomology.CyclicClassifyingSpace
public import TopComb.Cohomology.CyclicCohomologyRing
public import TopComb.Cohomology.QuaternionSphere
public import TopComb.Volovikov.Periodicity

/-!
# Chapter III, Section 2: the cohomology of classifying spaces of cyclic groups

tom Dieck, *Transformation Groups*, III.2 (pp. 186–188): the integral cohomology of `Bℤ/m`
(p. 186), the additive structure `Hⁱ(Bℤ/p; 𝔽_p) ≅ 𝔽_p` (p. 186), Lemma (2.4), the ring
`H*(Bℤ/p; 𝔽_p)` (Theorem (2.5)) and the quaternion group `Q(4k)` in `S³` (2.6).

`BG` is Milnor's classifying space `TauCeti.classifyingSpace G` (a model of `EG/G`, the book's
`ES¹/G` up to homotopy equivalence), cohomology is singular cohomology
(`TopCat.singularCohomology`) and cup products are `TopCat.singularCup`. The group `ℤ/m` is a
finite cyclic group of order `m`, and `ℤ/p` is `Multiplicative (ZMod p)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti TopComb

namespace TomDieck

section Integral

variable {G : Type} [CommGroup G] [Fintype G] [IsCyclic G]

/-- **The integral cohomology of `Bℤ/m`** (p. 186): for a finite cyclic group `G` of order `m`,
`H⁰(BG; ℤ) ≅ ℤ`, `Hⁱ(BG; ℤ) = 0` for odd `i` and `Hⁱ(BG; ℤ) ≅ ℤ/m` for even `i > 0`. -/
theorem unnumbered_III_2_p186_integral :
    Nonempty ((TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ≃ₗ[ℤ] ℤ) ∧
      (∀ i, Odd i → Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i)) ∧
      ∀ i, 0 < i → Even i → Nonempty ((TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i ≃ₗ[ℤ] ZMod (Nat.card G)) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine ⟨⟨classifyingSpaceSingularCohomologyZeroLinearEquiv ℤ G ℤ⟩,
    fun i hi => subsingleton_classifyingSpace_singularCohomology_int_of_odd i hi,
    fun i hi he => ?_⟩
  have : NeZero i := ⟨hi.ne'⟩
  exact ⟨classifyingSpaceSingularCohomologyIntLinearEquivEven g hg i he⟩

end Integral

section ModP

variable (p : ℕ)

/-- **`Hⁱ(Bℤ/p; 𝔽_p) ≅ 𝔽_p` for every `i`** (p. 186). -/
theorem unnumbered_III_2_p186_modp [Fact p.Prime] (i : ℕ) :
    Nonempty ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) i ≃ₗ[ZMod p]
        ZMod p) :=
  nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod p i

/-- The cohomology `Hⁱ(Bℤ/p; 𝔽_p)` with the coefficient object `𝟙_ (ModuleCat 𝔽_p)`. -/
abbrev cohBZp (i : ℕ) : Type :=
  (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
    (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i

theorem finrank_cohBZp [Fact p.Prime] (i : ℕ) : Module.finrank (ZMod p) (cohBZp p i) = 1 :=
  finrank_classifyingSpace_singularCohomology_zmod p i

/-- The cup product `Hᵃ(Bℤ/p; 𝔽_p) × Hᵇ(Bℤ/p; 𝔽_p) → Hᵃ⁺ᵇ(Bℤ/p; 𝔽_p)`. -/
abbrev cupBZp (a b : ℕ) : cohBZp p a →ₗ[ZMod p] cohBZp p b →ₗ[ZMod p] cohBZp p (a + b) :=
  (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCup (ZMod p)
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom a b (a + b) rfl

/-- **Lemma (2.4)** (p. 186): multiplication by a generator `t ∈ H²(Bℤ/p; 𝔽_p)` is an
isomorphism `Hⁱ(Bℤ/p; 𝔽_p) → Hⁱ⁺²(Bℤ/p; 𝔽_p)` for every `i`. Here `t` is any nonzero class
(`H²(Bℤ/p; 𝔽_p) ≅ 𝔽_p`, so these are the generators), and the product is `t ⌣ x`. -/
theorem lemma_III_2_4 [Fact p.Prime] (t : cohBZp p 2) (ht : t ≠ 0) (i : ℕ) :
    Function.Bijective (cupBZp p 2 i t) := by
  obtain ⟨e, he⟩ := Volovikov.exists_injective_singularCup_two p
  have hinj : ∀ j, Function.Injective (cupBZp p 2 j e) := fun j => he j (2 + j) rfl
  have hfin : ∀ j, FiniteDimensional (ZMod p) (cohBZp p j) := fun j =>
    Module.finite_of_finrank_pos (by rw [finrank_cohBZp]; exact one_pos)
  have he0 : e ≠ 0 := by
    rintro rfl
    have h0 := finrank_cohBZp p 0
    obtain ⟨x, hx⟩ : ∃ x : cohBZp p 0, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : Subsingleton (cohBZp p 0) := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
      rw [Module.finrank_zero_of_subsingleton] at h0
      exact zero_ne_one h0
    exact hx (hinj 0 (by rw [map_zero, LinearMap.zero_apply, map_zero]))
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' e he0).mp (finrank_cohBZp p 2) t
  have hc : c ≠ 0 := by
    rintro rfl
    exact ht (zero_smul _ e)
  have hinj' : Function.Injective (cupBZp p 2 i (c • e)) := by
    intro x y hxy
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at hxy
    exact hinj i (smul_right_injective _ hc hxy)
  refine ⟨hinj', ?_⟩
  have := hfin i
  have := hfin (2 + i)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_cohBZp, finrank_cohBZp])).mp hinj'

end ModP

section Ring

open CyclicCohomologyRing

variable (p : ℕ) [Fact p.Prime]

/-- **Theorem (2.5)**, `p ≠ 2` (p. 187): `H*(Bℤ/p; ℤ/p) ≅ ℤ/p[t] ⊗ Λ[s]` with `t ∈ H²`,
`s ∈ H¹`: for any nonzero `t ∈ H²` and `s ∈ H¹`, `H²ⁱ` is generated by `tⁱ ≠ 0`, `H²ⁱ⁺¹` by
`tⁱ s ≠ 0`, and `s² = 0`. Here `tⁱ` is the iterated cup product with `t⁰ = 1`
(`TopComb.CyclicCohomologyRing.tPow`) and `tⁱ s = tⁱ ⌣ s`. -/
theorem theorem_III_2_5 (hp : p ≠ 2) {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0) :
    (∀ i, tPow p t i ≠ 0 ∧ ∀ x : Coh p (2 * i), ∃ c : ZMod p, c • tPow p t i = x) ∧
      (∀ i, cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s ≠ 0 ∧
        ∀ x : Coh p (2 * i + 1), ∃ c : ZMod p,
          c • cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s = x) ∧
      cup p 1 1 2 rfl s s = 0 :=
  ⟨fun i => ⟨tPow_ne_zero p ht i, exists_smul_tPow p ht i⟩,
    fun i => ⟨tPow_cup_ne_zero p ht hs i, exists_smul_tPow_cup p ht hs i⟩,
    cup_self_eq_zero_of_odd p hp s⟩

/-- **Theorem (2.5)**, `p = 2` (p. 187): `H*(Bℤ/2; ℤ/2) ≅ ℤ/2[s]` with `s ∈ H¹`: for the nonzero
`s ∈ H¹`, `Hⁿ` is generated by `sⁿ ≠ 0` (`TopComb.CyclicCohomologyRing.sPow`, `s⁰ = 1`). -/
theorem theorem_III_2_5_two {s : Coh 2 1} (hs : s ≠ 0) (n : ℕ) :
    sPow 2 s n ≠ 0 ∧ ∀ x : Coh 2 n, ∃ c : ZMod 2, c • sPow 2 s n = x :=
  ⟨sPow_ne_zero hs n, exists_smul_sPow hs n⟩

/-- The nonzero classes `t ∈ H²(Bℤ/p; 𝔽_p)` and `s ∈ H¹(Bℤ/p; 𝔽_p)` of (2.5) exist. -/
theorem exists_ne_zero_coh (i : ℕ) : ∃ x : Coh p i, x ≠ 0 := by
  by_contra h
  push Not at h
  have : Subsingleton (Coh p i) := ⟨fun a b => (h a).trans (h b).symm⟩
  have h1 := finrank_coh p i
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

end Ring

section Quaternion

open QuaternionGroup QuaternionSphere
open scoped Quaternion

variable (k : ℕ) [NeZero k]

/-- **Display (2.6)** (p. 188): the quaternion group `Q = Q(4k) = ⟨x, y | xᵏ = y², x y x = y⟩` of
order `4k` (Mathlib's `QuaternionGroup k` with `x = a 1`, `y = xa 0`): `x` has order `2k`, every
element is `xᵐ yⁿ` with `0 ≤ m < 2k`, `0 ≤ n < 2`, and `x ↦ e^{πi/k}`, `y ↦ j` embeds `Q` into the
group `S³` of quaternions of norm one (`unitary ℍ`), on which `Q` acts freely by left
translation. The image of `x` is `e^{πi/k}`, of order `2k` (the printed formula reads
`e^{2πi/k}`). -/
theorem display_III_2_6 :
    (a 1 : QuaternionGroup k) ^ k = xa 0 ^ 2 ∧ a 1 * xa 0 * a 1 = (xa 0 : QuaternionGroup k) ∧
      orderOf (a 1 : QuaternionGroup k) = 2 * k ∧ Fintype.card (QuaternionGroup k) = 4 * k ∧
      (∀ g : QuaternionGroup k, ∃ m < 2 * k, ∃ e < 2, g = a 1 ^ m * xa 0 ^ e) ∧
      ((toUnitary k (a 1) : ℍ) = (Complex.exp (Real.pi * Complex.I / k) : ℍ)) ∧
      (toUnitary k (xa 0) : ℍ) = ⟨0, 0, 1, 0⟩ ∧ Function.Injective (toUnitary k) ∧
      ∀ (g : QuaternionGroup k) (x : unitary ℍ), toUnitary k g * x = x → g = 1 := by
  refine ⟨by rw [a_one_pow, xa_sq], by simp [sub_eq_neg_add], orderOf_a_one, card,
    fun g => ?_, ?_, toQuaternion_xa_zero k, toUnitary_injective k,
    fun _ _ h => toUnitary_mul_eq_self k h⟩
  · have h2k : NeZero (2 * k) := ⟨mul_ne_zero two_ne_zero (NeZero.ne k)⟩
    cases g with
    | a i => exact ⟨i.val, ZMod.val_lt i, 0, two_pos, by simp [a_one_pow]⟩
    | xa i =>
      refine ⟨(-i).val, ZMod.val_lt _, 1, one_lt_two, ?_⟩
      simp [a_one_pow]
  · rw [coe_toUnitary, toQuaternion_a_one, zeta]
    congr 2
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    push_cast
    field_simp

end Quaternion

end TomDieck
