module

public import TopComb.BurnsideRingLie.PrimeIdeals

/-! # Parametrization of the prime ideals of the compact Lie Burnside ring -/

@[expose] public section

namespace TopComb.LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The residue parameter is detected by the constant marks, including in
characteristic zero. -/
theorem natCast_mem_primeIdeal_iff (H : SubgroupSpace G) (p n : ℕ) :
    (n : LieBurnsideRing G) ∈ primeIdeal H p ↔ p ∣ n := by
  rw [mem_primeIdeal, map_natCast, Int.natCast_dvd_natCast]

/-- The admissible pairs of a finite-Weyl class and a residue characteristic. -/
def PrimeParameters (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :=
  {z : finiteWeylClasses G × ℕ // (z.2.Prime ∨ z.2 = 0) ∧
    ¬ (z.2 : ℤ) ∣ mark z.1.1.rep (orbit z.1.1.rep)}

/-- The prime at a given admissible pair. -/
noncomputable def parameterPrime (z : PrimeParameters G) : PrimeSpectrum (LieBurnsideRing G) :=
  ⟨primeIdeal z.1.1.1.rep z.1.2, isPrime_primeIdeal _ z.2.1⟩

/-- Joint uniqueness of the residue characteristic and the subgroup class. -/
theorem parameterPrime_bijective :
    Function.Bijective (parameterPrime (G := G)) := by
  constructor
  · rintro ⟨⟨c, p⟩, _, hc⟩ ⟨⟨d, q⟩, _, hd⟩ h
    have he : primeIdeal c.1.rep p = primeIdeal d.1.rep q := congrArg PrimeSpectrum.asIdeal h
    have hiff (n : ℕ) : p ∣ n ↔ q ∣ n := by
      rw [← natCast_mem_primeIdeal_iff c.1.rep, he, natCast_mem_primeIdeal_iff]
    have hpq := Nat.dvd_antisymm ((hiff q).mpr dvd_rfl) ((hiff p).mp dvd_rfl)
    subst q
    have hcd : c = d := Subtype.ext (by simpa using mk_eq_mk_of_primeIdeal_eq he hc hd)
    subst d
    rfl
  · rintro ⟨q, hq⟩
    obtain ⟨c, ⟨he, hc⟩, _⟩ := existsUnique_eq_primeIdeal q
    exact ⟨⟨(c, ringChar (LieBurnsideRing G ⧸ q)),
      CharP.char_is_prime_or_zero (LieBurnsideRing G ⧸ q) _, hc⟩, PrimeSpectrum.ext he.symm⟩

end TopComb.LieBurnsideRing
