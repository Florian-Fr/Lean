module

public import TopComb.GeometryOfNumbers.LatticePointInequality

/-!
# Multiples of unimodular simplices

Let `b_1, …, b_n` be a basis of the lattice `Λ` and let `K = t + m * conv {0, b_1, …, b_n}` for a
lattice point `t` and a natural number `m ≥ 1`.

* `successiveMin_simplex`: all successive minima of `(K - K) / 2` are `2 / m`;
* `volume_simplex`: the volume of `K` is `det Λ * m ^ n / n!`;
* `ncard_simplex`, `ncard_interior_simplex`: `K` has `(m + n).choose n` lattice points, and
  `(m - 1).choose n` of them are in the interior.
-/

@[expose] public section

open Finset Function MeasureTheory Module
open scoped Pointwise NNReal

namespace TopComb.GeometryOfNumbers

/-- **The number of integer points in the interior** of the simplex `{x ≥ 0 | ∑ i, x i ≤ m}`. -/
theorem ncard_integerPoints_interior_cornerSimplex (ι : Type*) [Fintype ι] {m : ℕ} (hm : 0 < m) :
    (integerPoints (interior (cornerSimplex ι m))).ncard = (m - 1).choose (Fintype.card ι) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS := isAntiBlocking_cornerSimplex (ι := ι) hm'
  have hmem (z : ι → ℤ) : z ∈ integerPoints (interior (cornerSimplex ι m)) ↔
      (∀ i, 0 < z i) ∧ ∑ i, z i < m := by
    rw [mem_integerPoints, hS.mem_interior_iff]
    have h0 : (∀ i, (0 : ℝ) < z i) ↔ ∀ i, 0 < z i := forall_congr' fun i => by norm_cast
    rw [h0]
    refine and_congr_right fun hz => ?_
    have h1 : ((∑ i, z i : ℤ) : ℝ) = ∑ i, (z i : ℝ) := by push_cast; rfl
    constructor
    · rintro ⟨ε, hε, -, h⟩
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← h1] at h
      rcases isEmpty_or_nonempty ι with h2 | h2
      · simpa using hm
      · have h3 : (0 : ℝ) < (univ : Finset ι).card * ε :=
          mul_pos (by exact_mod_cast card_pos.2 univ_nonempty) hε
        have h4 : ((∑ i, z i : ℤ) : ℝ) < (m : ℤ) := by push_cast at h ⊢; linarith
        exact_mod_cast h4
    · intro h
      have hN : (0 : ℝ) < Fintype.card ι + 1 := by positivity
      refine ⟨1 / (Fintype.card ι + 1), by positivity, fun i => ?_, ?_⟩
      · have : (0 : ℝ) < z i := by exact_mod_cast hz i
        change (0 : ℝ) ≤ z i + 1 / (Fintype.card ι + 1)
        positivity
      · rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← h1, card_univ]
        have h2 : ((∑ i, z i : ℤ) : ℝ) + 1 ≤ m := by exact_mod_cast h
        have h3 : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one hN]; linarith
        linarith
  have hsum (z : ι → ℤ) (hz : ∀ i, 0 < z i) : (Fintype.card ι : ℤ) ≤ ∑ i, z i := by
    have h1 : ∑ _i : ι, (1 : ℤ) ≤ ∑ i, z i := sum_le_sum fun i _ => hz i
    simpa using h1
  rcases lt_or_ge (m - 1) (Fintype.card ι) with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Set.ncard_eq_zero (finite_integerPoints
      (hS.isCompact.isBounded.subset interior_subset))]
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    have := hsum z h1
    omega
  · have h1 : integerPoints (interior (cornerSimplex ι m)) =
        (fun z : ι → ℤ => z + 1) ''
          integerPoints (cornerSimplex ι (m - 1 - Fintype.card ι : ℕ)) := by
      ext z
      rw [hmem]
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨z - 1, ⟨fun i => ?_, ?_⟩, sub_add_cancel z 1⟩
        · have : (1 : ℤ) ≤ z i := h2 i
          change (0 : ℝ) ≤ ((z i - 1 : ℤ) : ℝ)
          exact_mod_cast sub_nonneg.2 this
        · have h4 : ∑ i, (z - 1) i ≤ ((m - 1 - Fintype.card ι : ℕ) : ℤ) := by
            simp only [Pi.sub_apply, Pi.one_apply, sum_sub_distrib, sum_const, card_univ,
              nsmul_eq_mul, mul_one]
            omega
          have h5 : ((∑ i, (z - 1) i : ℤ) : ℝ) ≤ (((m - 1 - Fintype.card ι : ℕ) : ℤ) : ℝ) :=
            Int.cast_le.2 h4
          rw [Int.cast_sum, Int.cast_natCast] at h5
          exact h5
      · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
        have h4 (i : ι) : 0 ≤ w i := by
          have : (0 : ℝ) ≤ w i := h2 i
          exact_mod_cast this
        have h5 : ∑ i, w i ≤ ((m - 1 - Fintype.card ι : ℕ) : ℤ) := by
          have h6 : ∑ i, (w i : ℝ) ≤ ((m - 1 - Fintype.card ι : ℕ) : ℝ) := h3
          exact_mod_cast h6
        refine ⟨fun i => Int.lt_add_one_of_le (h4 i), ?_⟩
        simp only [Pi.add_apply, Pi.one_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one]
        omega
    rw [h1, Set.ncard_image_of_injective _ (add_left_injective 1),
      ncard_integerPoints_cornerSimplex, Nat.sub_add_cancel h]

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {n : ℕ} (b : Basis (Fin n) ℤ Λ)
  (t : E) {m : ℕ}

/-- All successive minima of `(K - K) / 2` are `2 / m` for `K = t + m * conv {0, b_1, …, b_n}`. -/
theorem successiveMin_simplex (hm : 0 < m) (j : Fin n) :
    (successiveMin Λ (halfDifference
      (t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E))))) j : ℝ) = 2 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← successiveMin_image_equivFun b, image_equivFun_simplex b t hm', halfDifference_vadd,
    (isAntiBlocking_cornerSimplex hm').successiveMin_eq_two_div_intercept,
    intercept_cornerSimplex hm']
  intro i j _
  rw [intercept_cornerSimplex hm', intercept_cornerSimplex hm']

omit [FiniteDimensional ℝ E] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The simplex `t + m * conv {0, b_1, …, b_n}` is compact. -/
theorem isCompact_simplex : IsCompact
    (t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) :=
  (((Set.finite_range _).insert 0).isCompact_convexHull (𝕜 := ℝ) |>.smul _).vadd t

/-- The volume of `t + m * conv {0, b_1, …, b_n}`, divided by the covolume. -/
theorem volume_simplex [MeasurableSpace E] [BorelSpace E] (hm : 0 < m) :
    volume.real (t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) /
      ZLattice.covolume Λ = (m : ℝ) ^ n / n.factorial := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← volume_real_image_equivFun b (isCompact_simplex b t).measurableSet,
    image_equivFun_simplex b t hm', Measure.real, measure_vadd]
  exact (volume_real_cornerSimplex hm').trans (by rw [Fintype.card_fin])

variable {t}

/-- **The number of lattice points** of `t + m * conv {0, b_1, …, b_n}`. -/
theorem ncard_simplex (ht : t ∈ Λ) (hm : 0 < m) :
    ((t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) ∩ Λ).ncard =
      (m + n).choose n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨z, hz⟩ := (mem_lattice_iff_exists_int b).1 ht
  rw [← ncard_integerPoints_image_equivFun b, image_equivFun_simplex b t hm', hz,
    ncard_integerPoints_vadd, ncard_integerPoints_cornerSimplex, Fintype.card_fin]

/-- **The number of lattice points in the interior** of `t + m * conv {0, b_1, …, b_n}`. -/
theorem ncard_interior_simplex (ht : t ∈ Λ) (hm : 0 < m) :
    (interior (t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) ∩ Λ).ncard =
      (m - 1).choose n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨z, hz⟩ := (mem_lattice_iff_exists_int b).1 ht
  rw [← ncard_integerPoints_image_equivFun b, image_equivFun_interior,
    image_equivFun_simplex b t hm', hz, interior_vadd, ncard_integerPoints_vadd,
    ncard_integerPoints_interior_cornerSimplex _ hm, Fintype.card_fin]

end Lattice

end TopComb.GeometryOfNumbers
