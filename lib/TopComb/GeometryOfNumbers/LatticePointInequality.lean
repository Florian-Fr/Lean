module

public import TopComb.GeometryOfNumbers.EqualityInCounting
public import TopComb.GeometryOfNumbers.LatticeSimplexBases

/-!
# Lattice points, volume and successive minima

Let `K` be a compact convex set with interior points in an `n`-dimensional Euclidean space, let `Λ`
be a lattice, and let `λ_1 ≤ ⋯ ≤ λ_n` be the successive minima of `(K - K) / 2` with respect to `Λ`.

* `exists_isFullyShifted_reduction`: a fully shifted body that is compared with `K`;
* `ncard_inter_lattice_le`: **the upper bound** `#(K ∩ Λ) ≤ vol K / det Λ * ∏ i, (1 + i * λ_i / 2)`,
  the conjecture of U. Betke, M. Henk and J. M. Wills;
* `ncard_inter_lattice_eq_iff`: **the case of equality**: equality holds if and only if
  `K = t + m * conv {0, b_1, …, b_n}` for a lattice point `t`, a positive integer `m` and a basis
  `b` of `Λ`.

In the statements the index `i` runs over `Fin n`, so `i + 1` takes the place of `i`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Theorem 1.1.
-/

@[expose] public section

open Finset Function MeasureTheory Module
open scoped Pointwise NNReal

namespace TopComb.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  {K : Set E} {n : ℕ}

section Reduction

variable (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : finrank ℝ E = n)
include hc hK hi hn

omit [MeasurableSpace E] [BorelSpace E] in
theorem two_div_successiveMin_pos (j : Fin n) :
    0 < 2 / (successiveMin Λ (halfDifference K) j : ℝ) :=
  div_pos two_pos <| by
    exact_mod_cast successiveMin_halfDifference_pos hc hK hi (j.2.trans_eq hn.symm)

omit [MeasurableSpace E] [BorelSpace E] in
theorem antitone_two_div_successiveMin :
    Antitone fun j : Fin n => 2 / (successiveMin Λ (halfDifference K) j : ℝ) := fun i j hij =>
  div_le_div_of_nonneg_left zero_le_two
    (by exact_mod_cast successiveMin_halfDifference_pos hc hK hi (i.2.trans_eq hn.symm))
    (by exact_mod_cast successiveMin_halfDifference_mono hc hK hi hij (j.2.trans_eq hn.symm))

/-- **The reduction to a fully shifted body.** There is a fully shifted body `A` in `ℝ^n` with the
volume `vol K / det Λ`, at least as many integer points as `K` has points of `Λ`, at most as many
integer points in the interior as the interior of `K` has points of `Λ`, and intercepts
`a_i ≥ 2 / λ_i`. -/
theorem exists_isFullyShifted_reduction (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : ∃ A : Set (Fin n → ℝ), IsFullyShifted A ∧
      volume.real A = volume.real K / ZLattice.covolume Λ ∧
      (K ∩ Λ).ncard ≤ (integerPoints A).ncard ∧
      (integerPoints (interior A)).ncard ≤ (interior K ∩ Λ).ncard ∧
      ∀ j : Fin n, 2 / (successiveMin Λ (halfDifference K) j : ℝ) ≤ intercept A j := by
  obtain ⟨b, hB, hb⟩ := exists_isAntiBlocking_reduction (Λ := Λ) hc hK hi hn
  set L := (b.ofZLatticeBasis ℝ Λ).equivFun '' K
  have hLc : IsCompact L := hc.image (b.ofZLatticeBasis ℝ Λ).equivFunL.continuous
  have hL : Convex ℝ L := hK.linear_image (b.ofZLatticeBasis ℝ Λ).equivFun.toLinearMap
  have hLi : (interior L).Nonempty := by
    rw [← image_equivFun_interior]; exact hi.image _
  obtain ⟨A, hA, hBA⟩ := exists_isFullyShifted hB
  obtain ⟨τ, hτ⟩ := hBA.exists_perm
  refine ⟨A, hA, ?_, ?_, ?_, le_of_antitone_of_perm
    (antitone_two_div_successiveMin hc hK hi hn) hA.antitone_intercept τ
      fun k => (hb k).trans (hτ k)⟩
  · rw [← volume_real_image_equivFun b hc.measurableSet, Measure.real, Measure.real,
      hBA.volume_eq, volume_shakeSeq hLc hL]
  · rw [← ncard_integerPoints_image_equivFun b]
    exact (ncard_integerPoints_le_shakeSeq hLc hL n).trans hBA.ncard_le
  · rw [← ncard_integerPoints_image_equivFun b, image_equivFun_interior]
    exact hBA.ncard_interior_le.trans (ncard_integerPoints_interior_shakeSeq_le hLc hL hLi n)

omit hc hK hi [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] hn
  [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private theorem prod_eq (Λ : Submodule ℤ E) (K : Set E) (n : ℕ) :
    ∏ j : Fin n, (1 + ((j : ℝ) + 1) / (2 / (successiveMin Λ (halfDifference K) j : ℝ))) =
      ∏ j : Fin n, (1 + ((j : ℝ) + 1) * successiveMin Λ (halfDifference K) j / 2) :=
  prod_congr rfl fun j _ => by rw [div_div_eq_mul_div]

/-- **The upper bound for the number of lattice points** of a compact convex set `K` with interior
points: `#(K ∩ Λ) ≤ vol K / det Λ * ∏ i, (1 + i * λ_i / 2)`, where `λ_i` are the successive minima
of `(K - K) / 2`. -/
theorem ncard_inter_lattice_le (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ((K ∩ Λ).ncard : ℝ) ≤ volume.real K / ZLattice.covolume Λ *
      ∏ j : Fin n, (1 + ((j : ℝ) + 1) * successiveMin Λ (halfDifference K) j / 2) := by
  obtain ⟨A, hA, hV, hG, -, ha⟩ := exists_isFullyShifted_reduction hc hK hi hn Λ
  rw [← hV, ← prod_eq]
  refine (Nat.cast_le.2 hG).trans (hA.ncard_integerPoints_le_prod.trans ?_)
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_)
    measureReal_nonneg
  · have := hA.intercept_pos j
    positivity
  · have := two_div_successiveMin_pos (Λ := Λ) hc hK hi hn j
    gcongr
    exact ha j

/-- **The case of equality** in the upper bound: equality holds if and only if `K` has the form
`t + m * conv {0, b_1, …, b_n}` for a lattice point `t`, a positive integer `m` and a basis `b` of
the lattice. -/
theorem ncard_inter_lattice_eq_iff (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ((K ∩ Λ).ncard : ℝ) = volume.real K / ZLattice.covolume Λ *
      ∏ j : Fin n, (1 + ((j : ℝ) + 1) * successiveMin Λ (halfDifference K) j / 2) ↔
    ∃ t ∈ Λ, ∃ m : ℕ, 0 < m ∧ ∃ b : Basis (Fin n) ℤ Λ,
      K = t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E))) := by
  constructor
  · intro h
    obtain ⟨b, hB, hb⟩ := exists_isAntiBlocking_reduction (Λ := Λ) hc hK hi hn
    set L := (b.ofZLatticeBasis ℝ Λ).equivFun '' K
    have hLc : IsCompact L := hc.image (b.ofZLatticeBasis ℝ Λ).equivFunL.continuous
    have hL : Convex ℝ L := hK.linear_image (b.ofZLatticeBasis ℝ Λ).equivFun.toLinearMap
    have hr := antitone_two_div_successiveMin (Λ := Λ) hc hK hi hn
    have hr0 := two_div_successiveMin_pos (Λ := Λ) hc hK hi hn
    have hV : volume.real (shakeSeq L n) = volume.real K / ZLattice.covolume Λ := by
      rw [← volume_real_image_equivFun b hc.measurableSet, Measure.real, Measure.real,
        volume_shakeSeq hLc hL]
    have h1 := hB.ncard_integerPoints_le_prod hr hr0 hb
    rw [prod_eq, hV, ← h, ← ncard_integerPoints_image_equivFun b] at h1
    have h2 : (integerPoints (shakeSeq L n)).ncard ≤ (integerPoints L).ncard := by exact_mod_cast h1
    obtain ⟨m, hm, hBm, -⟩ := hB.exists_eq_cornerSimplex hr hr0 hb (by
      rw [prod_eq, hV, ← h, ← ncard_integerPoints_image_equivFun b]
      exact_mod_cast ncard_integerPoints_le_shakeSeq hLc hL n)
    obtain ⟨D, hD⟩ := exists_latticeSimplex_of_shakeSeq hm hLc hL hBm h2
    obtain ⟨t, ht, b', hb'⟩ := eq_vadd_smul_convexHull hK hm b D hD
    exact ⟨t, ht, m, hm, b', hb'⟩
  · rintro ⟨t, ht, m, hm, b, hb⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hL := image_equivFun_simplex b t hm'
    rw [← hb] at hL
    obtain ⟨z, hz⟩ := (mem_lattice_iff_exists_int b).1 ht
    rw [hz] at hL
    have hS := isAntiBlocking_cornerSimplex (ι := Fin n) hm'
    have hmin (j : Fin n) : (successiveMin Λ (halfDifference K) j : ℝ) = 2 / m := by
      rw [← successiveMin_image_equivFun b, hL, halfDifference_vadd,
        hS.successiveMin_eq_two_div_intercept, intercept_cornerSimplex hm']
      intro i j _
      rw [intercept_cornerSimplex hm', intercept_cornerSimplex hm']
    rw [← ncard_integerPoints_image_equivFun b, ← volume_real_image_equivFun b hc.measurableSet, hL,
      ncard_integerPoints_vadd, ncard_integerPoints_cornerSimplex_eq n hm]
    congr 1
    · exact congrArg ENNReal.toReal (measure_vadd volume _ _).symm
    · refine prod_congr rfl fun j _ => ?_
      rw [hmin]
      field_simp

end Reduction

end TopComb.GeometryOfNumbers
