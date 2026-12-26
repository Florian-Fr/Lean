module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.OrzechProperty

/-!
# Families of vectors that are detected by linear forms

Let `v b`, `b ∈ B`, be finitely many elements of a module `A` over a commutative ring `R`, and let
`φ b` be linear forms on `A`. Suppose that the matrix `φ b (v c)` is unitriangular for a weight
function `w : B → ℕ`: the diagonal entries are `1`, and `φ b (v c) = 0` for `b ≠ c` unless
`w b < w c`.

* `TopComb.linearIndependent_of_unitriangular`: the family `v` is linearly independent.
* `TopComb.surjective_pi_of_unitriangular`: the map `A → R ^ B` given by the forms is surjective.
* `TopComb.bijective_pi_of_unitriangular`, `TopComb.top_le_span_of_unitriangular`: if `A` is a
  quotient of `R ^ B`, then the map `A → R ^ B` is bijective, and the family `v` is a basis.
-/

@[expose] public section

namespace TopComb

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Finite B] {v : B → A}
  {φ : B → A →ₗ[R] R} (w : B → ℕ)

include w in
/-- A family with a unitriangular matrix of values of linear forms is linearly independent. -/
theorem linearIndependent_of_unitriangular (h₁ : ∀ b, φ b (v b) = 1)
    (h₀ : ∀ b c, b ≠ c → ¬ w b < w c → φ b (v c) = 0) : LinearIndependent R v := by
  classical
  have := Fintype.ofFinite B
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! h
  obtain ⟨b, hb, hmax⟩ := (Finset.univ.filter fun b => g b ≠ 0).exists_max_image w (by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by simpa using hb⟩)
  refine (Finset.mem_filter.1 hb).2 ?_
  have h2 := congrArg (φ b) hg
  rw [map_sum, map_zero, Finset.sum_eq_single b] at h2
  · rwa [map_smul, h₁, smul_eq_mul, mul_one] at h2
  · intro c _ hcb
    rw [map_smul, smul_eq_mul]
    by_cases hc : g c = 0
    · rw [hc, zero_mul]
    · rw [h₀ b c hcb.symm (hmax c (by simpa using hc)).not_gt, mul_zero]
  · exact fun h => (h (Finset.mem_univ b)).elim

include w in
/-- The images of a family with a unitriangular matrix of values span `R ^ B`. -/
theorem surjective_pi_linearCombination_of_unitriangular [Fintype B]
    (h₁ : ∀ b, φ b (v b) = 1) (h₀ : ∀ b c, b ≠ c → ¬ w b < w c → φ b (v c) = 0) :
    Function.Surjective (LinearMap.pi φ ∘ₗ Fintype.linearCombination R v) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun R B).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  rw [Pi.basisFun_apply]
  induction hn : w c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  subst hn
  have h2 : (Pi.single c 1 : B → R) = LinearMap.pi φ (v c) -
      ∑ b ∈ Finset.univ.filter (fun b => w b < w c), φ b (v c) • Pi.single b (1 : R) := by
    ext a
    rw [Pi.sub_apply, Finset.sum_apply, LinearMap.pi_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hac : a = c
    · subst hac
      rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), h₁, sub_zero]
    · rw [ite_eq_right hac]
      split_ifs with h
      · rw [sub_self]
      · rw [h₀ a c hac h, sub_zero]
  rw [h2]
  refine sub_mem ⟨Pi.single c 1, ?_⟩ (sum_mem fun b hb => Submodule.smul_mem _ _
    (ih _ (Finset.mem_filter.1 hb).2 b rfl))
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul]

include w in
/-- If the matrix of values is unitriangular, the linear forms give a surjective map. -/
theorem surjective_pi_of_unitriangular (h₁ : ∀ b, φ b (v b) = 1)
    (h₀ : ∀ b c, b ≠ c → ¬ w b < w c → φ b (v c) = 0) :
    Function.Surjective (LinearMap.pi φ) := by
  have := Fintype.ofFinite B
  exact Function.Surjective.of_comp (g := Fintype.linearCombination R v)
    (surjective_pi_linearCombination_of_unitriangular w h₁ h₀)

include w in
/-- **Detection by linear forms.** If the matrix of values is unitriangular and `A` is a quotient of
`R ^ B`, then an element of `A` is determined by the values of the linear forms. -/
theorem bijective_pi_of_unitriangular (h₁ : ∀ b, φ b (v b) = 1)
    (h₀ : ∀ b c, b ≠ c → ¬ w b < w c → φ b (v c) = 0) (g : (B → R) →ₗ[R] A)
    (hg : Function.Surjective g) : Function.Bijective (LinearMap.pi φ) := by
  have hs := surjective_pi_of_unitriangular w h₁ h₀
  have hinj : Function.Injective (LinearMap.pi φ ∘ₗ g) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hs.comp hg)
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, hs⟩
  obtain ⟨c, rfl⟩ := hg a
  rw [hinj (a₂ := 0) (ha.trans (map_zero _).symm), map_zero]

include w in
/-- **Bases from linear forms.** If the matrix of values is unitriangular and `A` is a quotient of
`R ^ B`, then the family `v` spans `A`; by `linearIndependent_of_unitriangular` it is a basis. -/
theorem top_le_span_of_unitriangular (h₁ : ∀ b, φ b (v b) = 1)
    (h₀ : ∀ b c, b ≠ c → ¬ w b < w c → φ b (v c) = 0) (g : (B → R) →ₗ[R] A)
    (hg : Function.Surjective g) : ⊤ ≤ Submodule.span R (Set.range v) := by
  have := Fintype.ofFinite B
  intro a _
  obtain ⟨c, hc⟩ := surjective_pi_linearCombination_of_unitriangular w h₁ h₀ (LinearMap.pi φ a)
  rw [← (bijective_pi_of_unitriangular w h₁ h₀ g hg).1 hc]
  rw [Fintype.linearCombination_apply]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

end TopComb
