module

public import TopComb.BurnsideRing.Congruences
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Orbit divisors detected by a free subgroup

A subgroup acting freely restricts to a free action on each orbit of the ambient
group. Its order therefore divides the gcd of the orbit sizes, the modulus of the
degree comparison in Kushkuley and Balanov, Theorem 2.1 and Corollary 2.8.
-/

@[expose] public section

open MulAction

namespace TopComb

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] (H : Subgroup G)
  (hfree : ∀ x : X, ∀ h : H, h • x = x → h = 1)

include hfree in
/-- A subgroup acting freely has order dividing the size of each ambient orbit. -/
theorem card_dvd_stabilizer_index_of_free_subgroup (x : X) :
    Nat.card H ∣ (stabilizer G x).index := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G x)]
  have : Finite (orbit G x) :=
    Finite.of_surjective _ (orbitEquivQuotientStabilizer G x).symm.surjective
  exact BurnsideRing.card_dvd_card_of_free fun h y hy =>
    hfree y h (congrArg Subtype.val hy)

include hfree in
/-- The order of a free subgroup divides the gcd for any list of orbit representatives. -/
theorem card_dvd_gcd_stabilizer_index_of_free_subgroup {ι : Type*} [Fintype ι] (x : ι → X) :
    Nat.card H ∣ Finset.univ.gcd (fun i => (stabilizer G (x i)).index) :=
  Finset.dvd_gcd fun i _ => card_dvd_stabilizer_index_of_free_subgroup H hfree (x i)

end TopComb
