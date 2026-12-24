module

public import TopComb.Cech.FixedSphereParity
public import TopComb.Cech.AlexanderSpanierComparison

/-!
# Prime-period transformations in Alexander–Spanier cohomology

The fixed sphere conclusion of A. Borel, *Nouvelle démonstration d'un théorème
de P. A. Smith*, §3. The comparison applies separately to the ambient space
and the fixed set. The rank formula includes two generators in degree zero
for a zero-sphere.
-/

@[expose] public section

namespace TopComb.Cech

universe u

/-- Absolute mod p Alexander–Spanier cohomology ranks of an n-sphere. -/
def IsASSphere (p : ℕ) (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p)
    (AlexanderSpanier.Cohomology X (Smith.fieldCoeff.{0, u} (ZMod p)) (ZMod p) i) =
      (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞)

variable {p n : ℕ} {X : Type u} [TopologicalSpace X]

/-- The two cohomological sphere conditions are equivalent in every dimension. -/
theorem isASSphere_iff : IsASSphere p X n ↔ IsModCohomologySphere p X n := by
  unfold IsASSphere IsModCohomologySphere
  apply forall_congr'
  intro i
  exact iff_of_eq (congrArg (fun a : ℕ∞ => a = _) (congrArg Cardinal.toENat
    (equivAlexanderSpanier (Smith.fieldCoeff.{0, u} (ZMod p)) i X).symm.rank_eq))

/-- The fixed set of a prime-period homeomorphism is an Alexander–Spanier
cohomology sphere or empty. At odd primes its signed codimension is even. -/
theorem prime_homeomorph_alexanderSpanier [Fact p.Prime] [CompactSpace X] [T2Space X]
    (f : X ≃ₜ X) (hf : orderOf f = p) (hs : IsASSphere p X n) :
    ∃ r : ℤ, -1 ≤ r ∧ r ≤ n ∧
      ((r = -1 ∧ IsEmpty ↥{x : X | f x = x}) ∨
        ∃ d : ℕ, r = d ∧ IsASSphere p ↥{x : X | f x = x} d) ∧
      (p ≠ 2 → (2 : ℤ) ∣ (n : ℤ) - r) := by
  simp only [isASSphere_iff]
  exact prime_homeomorph_sphere f hf (isASSphere_iff.mp hs)

end TopComb.Cech
