module

public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TopComb.Cohomology.Projective.Detection
import Mathlib.RingTheory.Nilpotent.Basic

/-! # The top cup power on a product of three real projective spaces -/

public section

noncomputable section
namespace Trapezoid

open TopComb TopComb.Examples TopComb.Height TopComb.Geometry
open TopComb.Postnikov (pull pull_comp)

/-- If the first vanishing powers on two factors have exponents `p+1` and `q+1`,
the sum of the pulled-back classes vanishes at exponent `p+q+1`. -/
theorem product_power_vanish {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : H X 1) (b : H Y 1) {p q : ℕ} (ha : power a p = 0) (hb : power b q = 0) :
    power (pull (ContinuousMap.fst : C(X × Y,X)) R 1 a +
      pull (ContinuousMap.snd : C(X × Y,Y)) R 1 b) (p+q) = 0 := by
  let A := pull (ContinuousMap.fst : C(X × Y,X)) R 1 a
  let B := pull (ContinuousMap.snd : C(X × Y,Y)) R 1 b
  have nilA : cupAction A^(p+1) = 0 := by
    rw [← cupAction_power, ← height_map, ha, map_zero, cupAction_zero]
  have nilB : cupAction B^(q+1) = 0 := by
    rw [← cupAction_power, ← height_map, hb, map_zero, cupAction_zero]
  apply (cupAction_injective _)
  change cupAction (power (A+B) (p+q)) = cupAction (0 : H (X × Y) _)
  rw [cupAction_power, cupAction_add, cupAction_zero]
  exact (cupAction_commute A B).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero nilA nilB (by omega)

/-- A degree-one class pulling back to the sum of the three generators has
nonzero power in the sum of the dimensions when the two successive binomial coefficients are odd. -/
theorem triple_projective_bound (m p q n : ℕ)
    (hg₁ : Odd ((p+1+(q+1)).choose (p+1)))
    (hg₂ : Odd ((m+1+(p+1+(q+1))).choose (m+1)))
    (g : C(RP (m+1) × RP (p+1) × RP (q+1), RP n))
    (hg : pull g R 1 (antipodalClass n) =
      pull ContinuousMap.fst R 1 (antipodalClass (m+1)) +
        (pull (ContinuousMap.fst.comp ContinuousMap.snd) R 1 (antipodalClass (p+1)) +
         pull (ContinuousMap.snd.comp ContinuousMap.snd) R 1 (antipodalClass (q+1)))) :
    m+1+(p+1)+(q+1) ≤ n := by
  have top (d : ℕ) : power (antipodalClass (d+1)) d ≠ 0 :=
    (antipodal_power_iff _ _).2 (Nat.lt_succ_self d)
  have vanish (d : ℕ) : power (antipodalClass d) d = 0 := by
    by_contra hn
    exact (Nat.lt_irrefl d) ((antipodal_power_iff d d).1 hn)
  let b := pull (ContinuousMap.fst : C(RP (p+1) × RP (q+1),_)) R 1 (antipodalClass (p+1)) +
    pull (ContinuousMap.snd : C(RP (p+1) × RP (q+1),_)) R 1 (antipodalClass (q+1))
  have hb : power b (p+1+q) ≠ 0 :=
    binomial_product_power _ _ p q (top p) (vanish (p+1)) (top q) (vanish (q+1)) hg₁
  have hb' : power b (p+1+q+1) = 0 :=
    product_power_vanish (p := p+1) (q := q+1) (antipodalClass (p+1)) (antipodalClass (q+1))
      (vanish (p+1)) (vanish (q+1))
  have hn := binomial_product_power (antipodalClass (m+1)) b m (p+1+q) (top m) (vanish (m+1)) hb hb' hg₂
  have he : pull g R 1 (antipodalClass n) =
      pull ContinuousMap.fst R 1 (antipodalClass (m+1)) + pull ContinuousMap.snd R 1 b := by
    rw [hg]
    simp only [b, map_add, ← pull_comp]
  have htop : power (antipodalClass n) (m+1+(p+1+q)) ≠ 0 := by
    intro hz
    apply hn
    rw [← he, ← height_map, hz, map_zero]
  have := (antipodal_power_iff n _).1 htop
  omega

end Trapezoid
