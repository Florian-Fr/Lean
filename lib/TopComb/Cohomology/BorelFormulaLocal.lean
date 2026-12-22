module

public import TopComb.Cohomology.BorelFormulaFactors
public import TopComb.Cohomology.BorelFormulaExterior

/-!
# From localized Euler quotients to Borel's formula

For a family of hyperplanes, we compare the Euler quotient to the quotient for
each hyperplane fixed set. The inputs are the two vanishing statements obtained by
inverting all the defining forms and by inverting a single form respectively, and
a localized restriction isomorphism on Euler quotients. These determine both the
support and every multiplicity of the polynomial part of the Euler class.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open MvPolynomial

variable {ι σ K : Type*} [Field K] {E : Type*} [Ring E] [Algebra (MvPolynomial σ K) E]
  (L : Forms ι σ K) (π : Projection (MvPolynomial σ K) E)

/-- The algebraic form of III.(4.38). -/
theorem global_vanishing_iff (e : E) :
    Subsingleton (LocalizedModule L.global (Cokernel (MvPolynomial σ K) e)) ↔
      π.part e ∈ L.global := by
  rw [π.vanishing_iff]
  exact ⟨fun ⟨_, hs, hd⟩ => L.global_of_dvd hs hd, fun h => ⟨_, h, dvd_refl _⟩⟩

/-- III.(4.39). Inverting the linear forms distinct from the one defining `H`
annihilates the Euler quotient exactly when the polynomial part belongs to `S_H`. -/
theorem away_vanishing_iff (i : ι) (e : E) :
    Subsingleton (LocalizedModule (L.away i) (Cokernel (MvPolynomial σ K) e)) ↔
      π.part e ∈ L.away i := by
  rw [π.vanishing_iff]
  exact ⟨fun ⟨_, hs, hd⟩ => L.away_of_dvd hs hd, fun h => ⟨_, h, dvd_refl _⟩⟩

/-- Inverting just one form tests whether the Euler polynomial is a power of
that form up to a nonzero scalar. -/
theorem powers_vanishing_iff (i : ι) (e : E) :
    Subsingleton (LocalizedModule (Submonoid.powers (L.s i)) (Cokernel (MvPolynomial σ K) e)) ↔
      ∃ b : ℕ, Associated (π.part e) (L.s i ^ b) := by
  rw [π.vanishing_iff]
  constructor
  · rintro ⟨s, hs, hd⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    obtain ⟨b, _, hb⟩ := (dvd_prime_pow (L.prime i) n).mp hd
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, (Submonoid.mem_powers_iff _ _).mpr ⟨b, rfl⟩, hb.dvd⟩

/-- The localization hypotheses on Euler quotients. Here `e` is the Euler class
of the whole sphere relative to its fixed sphere, and `u i` is the class for the
fixed sphere of the `i`th subgroup relative to that same fixed sphere. The
restriction isomorphism is required to commute with the maps from the coefficient
algebra. No polynomial factorization or multiplicity is assumed. -/
structure Comparison (e : E) (u : ι → E) : Prop where
  global : Subsingleton (LocalizedModule L.global (Cokernel (MvPolynomial σ K) e))
  powers : ∀ i, Subsingleton (LocalizedModule (Submonoid.powers (L.s i))
    (Cokernel (MvPolynomial σ K) (u i)))
  restriction : ∀ i, ∃ φ : LocalizedModule (L.away i) (Cokernel (MvPolynomial σ K) e) ≃ₗ[MvPolynomial σ K]
      LocalizedModule (L.away i) (Cokernel (MvPolynomial σ K) (u i)),
    ∀ x : E, φ (residue (L.away i) e x) = residue (L.away i) (u i) x

variable {L} {e : E} {u : ι → E}

namespace Comparison

variable (c : Comparison L e u)

include c

/-- A localized restriction isomorphism preserves the multiplicity of the
defining form in the two Euler classes. -/
theorem multiplicity_iff (i : ι) (a : ℕ) :
    L.s i ^ a ∣ π.part e ↔ L.s i ^ a ∣ π.part (u i) := by
  obtain ⟨φ, hφ⟩ := c.restriction i
  constructor
  · intro hd
    have h : residue (L.away i) e (u i) = 0 := by
      rw [← φ.map_eq_zero_iff, hφ, residue_self]
    obtain ⟨s, hs, hs'⟩ := π.dvd_of_residue_zero _ h
    exact (L.prime i).pow_dvd_of_dvd_mul_left a hs.2 (hd.trans hs')
  · intro hd
    have h : residue (L.away i) (u i) e = 0 := by
      rw [← hφ, residue_self, map_zero]
    obtain ⟨s, hs, hs'⟩ := π.dvd_of_residue_zero _ h
    exact (L.prime i).pow_dvd_of_dvd_mul_left a hs.2 (hd.trans hs')

/-- The local polynomial parts identify all the exponents in the global
factorization, also at the hyperplanes where the exponent is zero. -/
theorem factors :
    ∃! m : ι →₀ ℕ, Associated (π.part e) (L.product m) ∧
      ∀ i, Associated (π.part (u i)) (L.s i ^ m i) := by
  obtain ⟨m, hm⟩ := (L.mem_global_iff _).mp ((global_vanishing_iff L π e).mp c.global)
  refine ⟨m, ⟨hm, ?_⟩, fun n hn => L.distinct_multiplicities (hn.1.symm.trans hm)⟩
  intro i
  obtain ⟨b, hb⟩ := (powers_vanishing_iff L π _ _).mp (c.powers i)
  have h (a : ℕ) : a ≤ m i ↔ a ≤ b := by
    rw [← L.pow_dvd_product_iff, ← hm.dvd_iff_dvd_right, c.multiplicity_iff π i,
      hb.dvd_iff_dvd_right, pow_dvd_pow_iff (L.ne i) (L.prime i).not_isUnit]
  rwa [show m i = b from le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)]

/-- The finite multiplicity function has the local Euler degrees as entries
and the global Euler degree as its sum. -/
theorem degrees :
    ∃ m : ι →₀ ℕ, Associated (π.part e) (L.product m) ∧
      (π.part e).totalDegree = ∑ i ∈ m.support, m i ∧
      ∀ i, (π.part (u i)).totalDegree = m i := by
  obtain ⟨m, ⟨hm, hu⟩, _⟩ := c.factors π
  refine ⟨m, hm, (totalDegree_associated (L.product_ne m) hm.symm).symm.trans
    (L.product_degree m), ?_⟩
  intro i
  have hn := pow_ne_zero (m i) (L.ne i)
  rw [← totalDegree_associated hn (hu i).symm, ((L.hom i).pow _).totalDegree hn, one_mul]

/-- The algebraic conclusion of III.(4.40) in both possible cohomological
gradings. A linear form has degree `w` (one or two). Integer dimensions allow
the value `-1` for an empty fixed sphere. -/
theorem formula {w n r : ℤ} {d : ι → ℤ} (hw : 0 < w)
    (hn : n - r = w * (π.part e).totalDegree)
    (hd : ∀ i, d i - r = w * (π.part (u i)).totalDegree) :
    ∃ m : ι →₀ ℕ, Associated (π.part e) (L.product m) ∧
      (∀ i, d i - r = w * m i) ∧
      (∀ i, r < d i ↔ ∃ j ∈ m.support,
        Ideal.span {L.s i} = Ideal.span {L.s j}) ∧
      n - r = ∑ i ∈ m.support, (d i - r) := by
  obtain ⟨m, hm, hsum, hu⟩ := c.degrees π
  have hd' (i : ι) : d i - r = w * m i := by rw [hd, hu]
  refine ⟨m, hm, hd', ?_, ?_⟩
  · intro i
    rw [← sub_pos, hd', mul_pos_iff_of_pos_left hw, Nat.cast_pos, Nat.pos_iff_ne_zero,
      ← Finsupp.mem_support_iff]
    constructor
    · intro hi
      exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, he⟩
      rwa [L.distinct (Ideal.span_singleton_eq_span_singleton.mp he)]
  · rw [hn, hsum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hd' i).symm

/-- For a finite family one may sum over all hyperplanes. -/
theorem formula_fintype [Fintype ι] {w n r : ℤ} {d : ι → ℤ} (hw : 0 < w)
    (hn : n - r = w * (π.part e).totalDegree)
    (hd : ∀ i, d i - r = w * (π.part (u i)).totalDegree) :
    n - r = ∑ i, (d i - r) := by
  obtain ⟨m, _, h, _, he⟩ := c.formula π hw hn hd
  rw [he]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [h, Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, mul_zero]

end Comparison

end TopComb.BorelFormula
