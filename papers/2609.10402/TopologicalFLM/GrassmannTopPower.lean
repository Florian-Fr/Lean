module

public import TopologicalFLM.GrassmannPresentation
public import TopologicalFLM.GrassmannAlternants
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
public import TopologicalFLM.VandermondeTruncation

/-! The first generator in the rational Grassmannian presentation has
nonzero `a*b`-th power. We evaluate the two total classes at complete and
signed elementary symmetric functions in `b` variables. The high complete
functions annihilate the Vandermonde modulo the powers `Xᵢ^(a+b)`.
The rectangle coefficient detects the required power in that quotient. -/

@[expose] public section
noncomputable section

namespace TopologicalFLM.Geometry.Borel
open Finset MvPolynomial TauCeti AlternantTest

private def rootsMap (a b : ℕ) : Poly a b →ₐ[ℚ] (Roots b ⧸ annihilator a b) :=
  aeval (Sum.elim (fun i => testMap a b (hsymm (Fin b) ℚ (i.val+1)))
    (fun j => testMap a b ((-1)^(j.val+1) * esymm (Fin b) ℚ (j.val+1))))

private theorem roots_complete (a b i : ℕ) :
    rootsMap a b (gen Sum.inl i) = testMap a b (hsymm (Fin b) ℚ i) := by
  cases i with
  | zero => simp [gen]
  | succ i =>
    by_cases h : i < a
    · simp [gen, h, rootsMap]
    · rw [gen, dite_eq_right h, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (high_complete (by omega))).symm

private theorem roots_elementary (a b j : ℕ) :
    rootsMap a b (gen Sum.inr j) = testMap a b ((-1)^j * esymm (Fin b) ℚ j) := by
  cases j with
  | zero => simp [gen]
  | succ j =>
    by_cases h : j < b
    · simp [gen, h, rootsMap]
    · have hcard : (univ : Finset (Fin b)).card < j+1 := by simpa using Nat.lt_succ_of_le (le_of_not_gt h)
      simp [gen, h, esymm, powersetCard_eq_empty.mpr hcard]

private theorem roots_relation (a b d : ℕ) : rootsMap a b (relation a b (d+1)) = 0 := by
  simp only [relation, map_sum, map_mul, roots_complete, roots_elementary]
  simp only [← map_mul, ← map_sum]
  rw [sum_range_hsymm_mul_neg_one_pow_mul_esymm]
  simp

/-- In the rational Borel presentation for an `a`-plane with complement of
rank `b`, the `a*b`-th power of the first generator is nonzero. -/
theorem first_pow_ne_zero (a b : ℕ) : first a b ^ (a*b) ≠ 0 := by
  classical
  intro hz
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hz
  have hrel : rel a b ≤ RingHom.ker (rootsMap a b).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d, rfl⟩
    exact roots_relation a b d
  have hzero := RingHom.mem_ker.mp (hrel hz)
  change rootsMap a b (gen Sum.inl 1 ^ (a*b)) = 0 at hzero
  rw [map_pow, roots_complete, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hzero
  have hmul := Submodule.mem_colon_singleton.mp hzero
  change hsymm (Fin b) ℚ 1 ^ (a*b) * staircase b ∈ truncation a b at hmul
  rw [hsymm_one, ← psum_one] at hmul
  obtain ⟨i, hi⟩ := mem_truncation.mp hmul _ (MvPolynomial.mem_support_iff.mpr (rectangle_coeff_pos a b).ne')
  change a+b ≤ b-1-i.val+a at hi
  have := i.isLt
  omega

/-- Every smaller power survives as well, including the unit in degree zero. -/
theorem first_pow_ne_zero_of_le (a b j : ℕ) (hj : j ≤ a*b) : first a b ^ j ≠ 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj
  intro hz
  exact first_pow_ne_zero a b (by rw [hr, pow_add, hz, zero_mul])

private theorem cup_cast_second {X : Type} [TopologicalSpace X] {p q q' d : ℕ}
    (eq : q = q') (h : p+q' = d) (x : Class X ℚ p) (y : Class X ℚ q) :
    Postnikov.cup (Postnikov.multiplication ℚ) h x (cast (congrArg (fun j => ↥(Class X ℚ j)) eq) y) =
      Postnikov.cup (Postnikov.multiplication ℚ) (by omega) x y := by
  subst q'
  rfl

variable {X : Type} [TopologicalSpace X] {a b s : ℕ} {c : Class X ℚ s}

/-- The coordinates of a cup power of the distinguished class in any degree. -/
theorem Chart.coord_power (C : Chart X a b s c) (l : ℕ) :
    C.coord (l+1) (posPower c l) = first a b ^ (l+1) := by
  induction l with
  | zero => simpa using C.generator
  | succ l ih =>
    rw [pow_succ, ← ih, ← C.generator, ← C.mul (l+1) 1 (posPower c l) (posPower c 0)]
    exact congrArg (C.coord (l+1+1)) (cup_cast_second (mul_one s).symm
      (Nat.mul_add s (l+1) 1).symm (posPower c l) c).symm

/-- A Borel chart supplies the positive top cup power of its distinguished class. -/
theorem Chart.top_power (C : Chart X a b s c) (l : ℕ) (h : a*b = l+1) : posPower c l ≠ 0 := by
  intro hz
  have hc := C.coord_power l
  rw [hz, map_zero, ← h] at hc
  exact first_pow_ne_zero a b hc.symm

/-- The Plücker hyperplane class is the negative of the tautological first Chern class. -/
theorem Chart.plucker {c : Class X ℚ 2} (C : Chart X a b 2 c) (l : ℕ) (h : a*b = l+1) :
    posPower (-c) l ≠ 0 := by
  intro hz
  have hc := C.power2 (-c) l
  rw [hz, map_zero, map_neg] at hc
  have hg : C.coord 1 c = first a b := C.generator
  rw [hg, ← h] at hc
  rcases Nat.even_or_odd (a*b) with he | ho
  · exact first_pow_ne_zero a b ((he.neg_pow _).symm.trans hc.symm)
  · exact first_pow_ne_zero a b (neg_eq_zero.mp ((ho.neg_pow (first a b)).symm.trans hc.symm))

end TopologicalFLM.Geometry.Borel
