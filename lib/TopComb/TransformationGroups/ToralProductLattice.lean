module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Split injections of lattices

A homomorphism `L : ℤʳ → ℤᵏ` has a left inverse as soon as `L n ∈ p ℤᵏ` forces `n ∈ p ℤʳ` for
every prime `p` (`TopComb.Torus.exists_comp_eq_id_of_prime_dvd`). The condition makes `L`
injective and the cokernel `ℤᵏ / L(ℤʳ)` torsion-free; a finitely generated torsion-free abelian
group is free, hence projective, and the sequence `0 → ℤʳ → ℤᵏ → ℤᵏ / L(ℤʳ) → 0` splits.
-/

@[expose] public section

open Function

namespace TopComb.Torus

variable {r k : ℕ}

/-- **Injectivity from prime divisibility**: if `L n ∈ p ℤᵏ` forces `n ∈ p ℤʳ` for every prime
`p`, then `L` is injective: an element of the kernel is divisible by every power of `2`. -/
theorem injective_of_prime_dvd (L : (Fin r → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hL : ∀ p : ℕ, p.Prime → ∀ n w, L n = (p : ℤ) • w → ∃ n', n = (p : ℤ) • n') :
    Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun n hn ↦ ?_
  have key : ∀ j : ℕ, ∃ n', n = (2 ^ j : ℤ) • n' ∧ L n' = 0 := by
    intro j
    induction j with
    | zero => exact ⟨n, by simp, hn⟩
    | succ j ih =>
      obtain ⟨n', rfl, h₀⟩ := ih
      obtain ⟨n'', rfl⟩ := hL 2 Nat.prime_two n' 0 (by simp [h₀])
      refine ⟨n'', by rw [smul_smul, pow_succ]; rfl, ?_⟩
      rw [map_zsmul] at h₀
      exact (smul_eq_zero.1 h₀).resolve_left (by norm_num)
  funext i
  obtain ⟨n', hn', -⟩ := key (n i).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨n' i, congrFun hn' i⟩ ?_
  have h₁ : ((n i).natAbs : ℤ) < 2 ^ (n i).natAbs := by
    exact_mod_cast Nat.lt_two_pow_self
  rwa [Int.natCast_natAbs] at h₁

/-- **Saturation from prime divisibility**: under the condition of `injective_of_prime_dvd`, if
`m w ∈ L(ℤʳ)` with `m > 0`, then `w ∈ L(ℤʳ)`. Induction on `m` through a prime factor. -/
theorem mem_range_of_smul_mem_range (L : (Fin r → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hL : ∀ p : ℕ, p.Prime → ∀ n w, L n = (p : ℤ) • w → ∃ n', n = (p : ℤ) • n') :
    ∀ m : ℕ, 0 < m → ∀ w, (m : ℤ) • w ∈ LinearMap.range L → w ∈ LinearMap.range L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm w hw
  rcases eq_or_ne m 1 with rfl | hm₁
  · simpa using hw
  obtain ⟨p, hp, m', rfl⟩ := Nat.exists_prime_and_dvd hm₁
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
  obtain ⟨n, hn⟩ := hw
  have hn' : L n = (p : ℤ) • ((m' : ℤ) • w) := by rw [hn, smul_smul]; push_cast; rfl
  obtain ⟨n', rfl⟩ := hL p hp n _ hn'
  rw [map_zsmul] at hn'
  have hp₀ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ih m' ?_ hm' w ⟨n', smul_right_injective _ hp₀ hn'⟩
  have := hp.two_le
  nlinarith

/-- **Split injections of lattices.** If `L : ℤʳ → ℤᵏ` is such that `L n ∈ p ℤᵏ` forces
`n ∈ p ℤʳ` for every prime `p`, then `L` has a left inverse `R : ℤᵏ → ℤʳ`. -/
theorem exists_comp_eq_id_of_prime_dvd (L : (Fin r → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hL : ∀ p : ℕ, p.Prime → ∀ n w, L n = (p : ℤ) • w → ∃ n', n = (p : ℤ) • n') :
    ∃ R : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ), R ∘ₗ L = LinearMap.id := by
  set Q := (Fin k → ℤ) ⧸ LinearMap.range L
  have : NoZeroSMulDivisors ℤ Q := by
    refine noZeroSMulDivisors_iff_right_eq_zero_of_smul.2 fun c hc q hq ↦ ?_
    induction q using Submodule.Quotient.induction_on with | H w =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    refine mem_range_of_smul_mem_range L hL c.natAbs (Int.natAbs_pos.2 hc) w ?_
    rcases Int.natAbs_eq c with h | h
    · rwa [← h]
    · rw [h, neg_smul] at hq
      rw [← neg_mem_iff]
      exact hq
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ Q := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range L).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  have h := ((LinearMap.exact_map_mkQ_range L).split_tfae').out 1 2
  exact (h.1 ⟨injective_of_prime_dvd L hL, s, hs⟩).2

end TopComb.Torus
