module

public import TopComb.Cohomology.Grassmann.TripleProjection

public section

/-!
# The exceptional power on orthogonal triples of real lines

Write `q = 2^s` and `T = A+B+C` for the sum of the three antipodal classes.
The Frobenius expansion of `T^(2q−1)` has terms `T^(q−1) · A^q` and its cyclic
permutations. Each of these terms is zero by the relative cup product for a
cover by two open sets.
-/

noncomputable section
namespace TopComb.ProjectiveConf

open Examples Height
open TopComb.Postnikov (pull)

private theorem cosSq_symm {n : ℕ} (u v : RP n) : cosSq n (u,v) = cosSq n (v,u) := by
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_projection n).surjective u
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_projection n).surjective v
  change cosSq n (proj₂ n (x,y)) = cosSq n (proj₂ n (y,x))
  rw [cosSq_proj₂, cosSq_proj₂, real_inner_comm]

variable {X : Type} [TopologicalSpace X] {s : ℕ}

private theorem triple_term (hs : 2 ≤ s) (a b c : C(X, RP (2 ^ s)))
    (hab : ∀ x, cosSq (2 ^ s) (a x, b x) = 0)
    (hac : ∀ x, cosSq (2 ^ s) (a x, c x) = 0)
    (hbc : ∀ x, cosSq (2 ^ s) (b x, c x) = 0) :
    cupAction (pull a R 1 (rpClass (2 ^ s)) + pull b R 1 (rpClass (2 ^ s)) +
      pull c R 1 (rpClass (2 ^ s))) ^ (2 ^ s - 1) *
      cupAction (pull a R 1 (rpClass (2 ^ s))) ^ (2 ^ s) = 0 := by
  obtain ⟨U, V, hU, hV, hc, hu, hv⟩ := triple_cover hs a b c hab hac hbc
  rw [← cupAction_mono, ← cupAction_mono, ← cupAction_product rfl,
    cup_eq_zero_of_cover rfl hU hV hc _ _ (by rw [pull_mono]; exact hu)
      (by rw [pull_mono]; exact hv), cupAction_zero]

/-- In ambient dimension `2^s + 1`, the sum of the classes of three orthogonal
lines has vanishing `(2^(s+1) - 1)`st power. -/
theorem power_eq_zero_triple (hs : 2 ≤ s) (a b c : C(X, RP (2 ^ s)))
    (hab : ∀ x, cosSq (2 ^ s) (a x, b x) = 0)
    (hac : ∀ x, cosSq (2 ^ s) (a x, c x) = 0)
    (hbc : ∀ x, cosSq (2 ^ s) (b x, c x) = 0) :
    mono (pull a R 1 (rpClass (2 ^ s)) + pull b R 1 (rpClass (2 ^ s)) +
      pull c R 1 (rpClass (2 ^ s))) (2 ^ (s + 1) - 1) = 0 := by
  let A := pull a R 1 (rpClass (2 ^ s))
  let B := pull b R 1 (rpClass (2 ^ s))
  let C' := pull c R 1 (rpClass (2 ^ s))
  have hba (x) : cosSq (2 ^ s) (b x, a x) = 0 := (cosSq_symm _ _).trans (hab x)
  have hca (x) : cosSq (2 ^ s) (c x, a x) = 0 := (cosSq_symm _ _).trans (hac x)
  have hcb (x) : cosSq (2 ^ s) (c x, b x) = 0 := (cosSq_symm _ _).trans (hbc x)
  have ha := triple_term hs a b c hab hac hbc
  have hb := triple_term hs b a c hba hbc hac
  have hc := triple_term hs c a b hca hcb hab
  rw [show B + A = A + B from add_comm _ _] at hb
  rw [show C' + A + B = A + B + C' by ac_rfl] at hc
  have hsum : 2 ^ (s + 1) - 1 = 2 ^ s - 1 + 2 ^ s := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := s)
    omega
  have hf : cupAction (A + B + C') ^ (2 ^ s) =
      cupAction A ^ (2 ^ s) + cupAction B ^ (2 ^ s) + cupAction C' ^ (2 ^ s) := by
    rw [cupAction_add, cupAction_frobenius, cupAction_add, cupAction_frobenius]
  apply cupAction_injective
  rw [cupAction_mono, cupAction_zero, hsum, pow_add, hf, mul_add, mul_add, ha, hb, hc,
    add_zero, add_zero]

end TopComb.ProjectiveConf
