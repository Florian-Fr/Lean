module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# Paths of representations of a finite group are constant up to isomorphism

Let `Γ` be a finite group and let `ρ_s`, `s ∈ [0, 1]`, be representations of `Γ` in a Banach algebra
which depend continuously on `s`. There is a path of units `g_s` with `g_0 = 1` and
`g_s ρ_0(a) = ρ_s(a) g_s` for `a ∈ Γ`.

The average `Φ(s, t) = |Γ|⁻¹ ∑_a ρ_s(a) ρ_t(a⁻¹)` satisfies `ρ_s(a) Φ(s, t) = Φ(s, t) ρ_t(a)`, and
it is invertible if `s` and `t` are close. The path is a product of such averages.
-/

noncomputable section

open unitInterval Set

namespace TopComb.CircleSigns

variable {Γ : Type*} [Group Γ] [Fintype Γ] {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The average `|Γ|⁻¹ ∑_a ρ(a) τ(a⁻¹)` of two representations. -/
def intertwiner (ρ τ : Γ →* R) : R := (Fintype.card Γ : ℝ)⁻¹ • ∑ a, ρ a * τ a⁻¹

theorem intertwiner_self (ρ : Γ →* R) : intertwiner ρ ρ = 1 := by
  have h (a : Γ) : ρ a * ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [intertwiner, Finset.sum_congr rfl fun a _ ↦ h a, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem mul_intertwiner (ρ τ : Γ →* R) (a : Γ) :
    ρ a * intertwiner ρ τ = intertwiner ρ τ * τ a := by
  rw [intertwiner, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b ↦ ?_
  rw [Equiv.coe_mulLeft, map_mul, mul_inv_rev, map_mul, mul_assoc, mul_assoc, mul_assoc,
    ← map_mul τ a⁻¹ a, inv_mul_cancel, map_one, mul_one]

/-- **Paths of representations of a finite group.** A path of representations is conjugate to a
constant path. -/
theorem exists_intertwining_path [CompleteSpace R] (ρ : I → Γ →* R)
    (hρ : ∀ a, Continuous fun s ↦ ρ s a) :
    ∃ g : I → R, Continuous g ∧ g 0 = 1 ∧ (∀ s, IsUnit (g s)) ∧
      ∀ s a, g s * ρ 0 a = ρ s a * g s := by
  let Φ : I × I → R := fun p ↦ intertwiner (ρ p.1) (ρ p.2)
  have hΦ : Continuous Φ := by
    refine continuous_const.smul (continuous_finsetSum _ fun a _ ↦ ?_)
    exact ((hρ a).comp continuous_fst).mul ((hρ a⁻¹).comp continuous_snd)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Units.isOpen (R := R)) 1 isUnit_one
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hΦ) ε hε
  have hunit (s t : I) (h : dist s t < δ) : IsUnit (Φ (s, t)) := by
    refine hball ?_
    have h1 : Φ (t, t) = 1 := intertwiner_self _
    rw [← h1]
    refine hclose ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let c : ℕ → I := fun n ↦ projIcc (0 : ℝ) 1 zero_le_one (n * (1 / (N + 1 : ℝ)))
  let τ : ℕ → I → I := fun n s ↦ min s (c n)
  have hτ (n : ℕ) : Continuous (τ n) := (continuous_id (X := I)).min continuous_const
  have hc0 : c 0 = 0 := by
    simp only [c, Nat.cast_zero, zero_mul]
    exact Subtype.ext (by simp)
  have hτ0 (s) : τ 0 s = 0 := by
    simp only [τ, hc0]
    exact min_eq_right s.2.1
  have hτz (n) : τ n 0 = 0 := min_eq_left (c n).2.1
  have hτ1 (s) : τ (N + 1) s = s := by
    refine min_eq_left (s.2.2.trans (le_of_eq ?_))
    have h : ((N + 1 : ℕ) : ℝ) * (1 / (N + 1 : ℝ)) = 1 := by
      push_cast; field_simp
    simp only [c, h]
    rw [projIcc_right]
  have hstep (n s) : dist (τ (n + 1) s) (τ n s) < δ := by
    refine lt_of_le_of_lt ?_ hN
    have h1 : dist (τ (n + 1) s) (τ n s) ≤ dist (c (n + 1)) (c n) := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have h3 := abs_min_sub_min_le_max (s : ℝ) (c (n + 1)) s (c n)
      rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h3
    have h2 : dist (c (n + 1)) (c n) ≤ 1 / (N + 1 : ℝ) := by
      have h3 := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul
        (((n + 1 : ℕ) : ℝ) * (1 / (N + 1 : ℝ))) (n * (1 / (N + 1 : ℝ)))
      refine h3.trans (le_of_eq ?_)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_mul, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left, one_mul, abs_of_pos (by positivity)]
    exact h1.trans h2
  let G : ℕ → I → R := fun n ↦ n.rec (fun _ ↦ 1) fun n g s ↦ Φ (τ (n + 1) s, τ n s) * g s
  have hG0 (s) : G 0 s = 1 := rfl
  have hGs (n s) : G (n + 1) s = Φ (τ (n + 1) s, τ n s) * G n s := rfl
  have key (n : ℕ) : Continuous (G n) ∧ G n 0 = 1 ∧ (∀ s, IsUnit (G n s)) ∧
      ∀ s a, G n s * ρ 0 a = ρ (τ n s) a * G n s := by
    induction n with
    | zero =>
      refine ⟨continuous_const, rfl, fun _ ↦ isUnit_one, fun s a ↦ ?_⟩
      rw [hG0, hτ0, one_mul, mul_one]
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨(hΦ.comp ((hτ _).prodMk (hτ _))).mul h1, ?_, fun s ↦ ?_, fun s a ↦ ?_⟩
      · rw [hGs, h2, hτz, hτz, mul_one]
        exact intertwiner_self _
      · exact (hunit _ _ (hstep n s)).mul (h3 s)
      · rw [hGs, mul_assoc, h4, ← mul_assoc, ← mul_assoc]
        congr 1
        exact (mul_intertwiner _ _ a).symm
  obtain ⟨h1, h2, h3, h4⟩ := key (N + 1)
  exact ⟨G (N + 1), h1, h2, h3, fun s a ↦ by rw [h4, hτ1]⟩

end TopComb.CircleSigns
