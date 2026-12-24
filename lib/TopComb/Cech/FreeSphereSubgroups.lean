module

public import TopComb.Cech.FreeActions
public import TopComb.Cech.FreeInvolutionSpheres
public import TopComb.TransformationGroups.SemifreeSphereCohomology

/-!
# Involutions and the 2p condition for free sphere actions

J. Milnor, *Groups which act on Sⁿ without fixed point*. The centrality
theorem and Smith theory imply the uniqueness and cyclicity statements
even if the ambient group is infinite.
-/

@[expose] public section

namespace TopComb.Cech

open Multiplicative

variable {G : Type*} [Group G]

private theorem commuting_involutions {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {n : ℕ} (hs : IsModCohomologySphere 2 X n)
    (hf : ∀ (g : G) (x : X), g • x = x → g = 1) {a b : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : Commute a b) : a = b := by
  by_contra hne
  let V := Multiplicative (ZMod 2 × ZMod 2)
  let φ : V →* G :=
    { toFun := fun x => a ^ x.toAdd.1.val * b ^ x.toAdd.2.val
      map_one' := by simp
      map_mul' := by
        intro x y
        change a ^ (x.toAdd.1 + y.toAdd.1).val * b ^ (x.toAdd.2 + y.toAdd.2).val = _
        simp only [ZMod.val_add]
        have ea (n : ℕ) : a ^ (n % 2) = a ^ n := ha ▸ pow_mod_orderOf a n
        have eb (n : ℕ) : b ^ (n % 2) = b ^ n := hb ▸ pow_mod_orderOf b n
        rw [ea, eb, pow_add, pow_add]
        rw [mul_assoc, ← mul_assoc (a ^ y.toAdd.1.val), (hc.pow_pow _ _).eq,
          mul_assoc, mul_assoc] }
  let : MulAction V X := MulAction.compHom X φ
  have : ContinuousConstSMul V X := ⟨fun v => continuous_const_smul (φ v)⟩
  apply not_free_zmod_prod finitistic_of_compactSpace hs
  intro v x hv
  have he : a ^ v.toAdd.1.val * b ^ v.toAdd.2.val = 1 := hf (φ v) x hv
  have a1 : a ≠ 1 := by rintro rfl; simp at ha
  have b1 : b ≠ 1 := by rintro rfl; simp at hb
  have h11 : a * b ≠ 1 := by
    intro e
    have hbb : b * b = 1 := by rw [← sq, ← hb, pow_orderOf_eq_one]
    exact hne (mul_right_cancel (e.trans hbb.symm))
  change v = (1 : V)
  obtain ⟨i, j⟩ := v
  change a ^ i.val * b ^ j.val = 1 at he
  fin_cases i <;> fin_cases j
  · rfl
  · change a ^ 0 * b ^ 1 = 1 at he
    exact (b1 (by simpa using he)).elim
  · change a ^ 1 * b ^ 0 = 1 at he
    exact (a1 (by simpa using he)).elim
  · change a ^ 1 * b ^ 1 = 1 at he
    exact (h11 (by simpa using he)).elim

/-- The ordinary unit sphere has the required mod p cohomology including in
dimension zero. -/
theorem standardSphere_mod_cohomology (n p : ℕ) [Fact p.Prime] :
    IsModCohomologySphere p (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n :=
  (SemifreeSphere.sphere_cech p n).of_homeomorph Homeomorph.ulift

variable {n : ℕ}
variable [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
  [ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (hf : ∀ (g : G) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), g • x = x → g = 1)

include hf in
/-- A group acting freely on Sⁿ by homeomorphisms has at most one involution. -/
theorem unique_involution_of_free_sphere {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) :
    a = b :=
  commuting_involutions (standardSphere_mod_cohomology n 2) hf ha hb
    (mul_comm_of_free_sphere (n := n) (by simp) hf ha b)

include hf in
/-- Every subgroup of order 2p of a group acting freely on Sⁿ is cyclic. -/
theorem cyclic_two_mul_prime_of_free_sphere (H : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hH : Nat.card H = 2 * p) : IsCyclic H := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact (Nat.mul_pos (by decide) hp.pos).ne')
  have hfree (g : H) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (h : g • x = x) : g = 1 := Subtype.ext (hf g x h)
  by_cases h : p = 2
  · subst p
    by_contra hn
    exact not_free_of_card_eq_prime_sq finitistic_of_compactSpace
      (show Nat.card H = 2 ^ 2 by simpa [sq] using hH) hn
      (standardSphere_mod_cohomology n 2) hfree
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card H by simp [hH])
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' p (show p ∣ Nat.card H by simp [hH])
  have hc : Commute a b := mul_comm_of_free_sphere (n := n) (by simp) hfree ha b
  apply isCyclic_of_orderOf_eq_card (a * b)
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime, ha, hb, hH]
  rw [ha, hb]
  exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)

end TopComb.Cech
