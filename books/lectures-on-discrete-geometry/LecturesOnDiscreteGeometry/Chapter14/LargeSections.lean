module

public import TopComb.AlmostSphericalSections.KashinDecomposition
public import TopComb.AlmostSphericalSections.LpBallSections
public import TopComb.AlmostSphericalSections.RandomSignSections

/-!
# Chapter 14: Almost spherical sections of large dimension

J. Matoušek, *Lectures on Discrete Geometry*, Sections 14.4 and 14.6, pp. 346–347 and 353.

The `n`-dimensional crosspolytope is the set of the `x ∈ ℝⁿ` with `|x₁| + ⋯ + |x_n| ≤ 1`, and the
unit ball of the norm of `ℓ_p`, `1 ≤ p < ∞`, is the set of the `x ∈ ℝⁿ` with
`|x₁|^p + ⋯ + |x_n|^p ≤ 1`. The section of a set `K` by a linear subspace `L` is the set `(↑) ⁻¹' K`
in `L`.
-/

public section

open MeasureTheory Module ProbabilityTheory TauCeti TauCeti.Probability TopComb

namespace LecturesOnDiscreteGeometry

variable {n k : ℕ}

/-- **Sections of the crosspolytope from random signs** (p. 346). Let `A` be a random matrix with
`n` rows and `k ≤ n / 200` columns whose entries are independent and equal to `1` or `-1` with
probability `1 / 2` each. With probability at least `1 - 3 exp (-n / 50)` the image `L` of the
linear map `A : ℝᵏ → ℝⁿ` has dimension `k` and the section of the crosspolytope by `L` is
`13`-almost spherical. -/
theorem page_346_random_signs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n × Fin k → Ω → ℝ} (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hlaw : ∀ p, HasLaw (X p) rademacherMeasure P)
    (hk : (k : ℝ) ≤ n / 200) :
    1 - 3 * Real.exp (-(n / 50)) ≤ P.real {ω |
      let L := LinearMap.range (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω))
      finrank ℝ L = k ∧
        IsAlmostSpherical 13
          ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} : Set L)} := by
  have h1 := measureReal_not_isAlmostSpherical_range_rademacher_le hX hind hlaw (by
    rw [Fintype.card_fin, Fintype.card_fin]
    rw [le_div_iff₀ (by norm_num)] at hk
    have h2 : ((200 * k : ℕ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast h2)
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  set A := {ω | ¬(finrank ℝ (LinearMap.range
      (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω))) = k ∧
    IsAlmostSpherical 13 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} :
      Set (LinearMap.range (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω)))))} with hA
  have h2 : 1 ≤ P.real A + P.real Aᶜ := by
    have h3 := measureReal_union_le (μ := P) A Aᶜ
    rwa [Set.union_compl_self, probReal_univ] at h3
  have h3 : Aᶜ = {ω | finrank ℝ (LinearMap.range
      (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω))) = k ∧
    IsAlmostSpherical 13 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} :
      Set (LinearMap.range (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω))))} := by
    ext ω
    simp only [hA, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  rw [h3] at h2
  linarith

/-- **Kashin's theorem** (p. 346). Let `B` be the crosspolytope in `ℝⁿ`. For a random rotation `ρ`
the set `B ∩ ρ(B)` is `32`-almost spherical with positive probability. The statement holds for
random elements of `SO(n)` and of `O(n)`. -/
theorem page_346_kashin (n : ℕ) :
    0 < haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) {g | IsAlmostSpherical 32
        ({x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} ∩
          specialOrthogonalAction n g '' {x | ∑ i, |x i| ≤ 1})} ∧
      0 < haarProb (Matrix.orthogonalGroup (Fin n) ℝ) {g | IsAlmostSpherical 32
        ({x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} ∩
          Matrix.UnitaryGroup.toLinearIsometryEquiv g '' {x | ∑ i, |x i| ≤ 1})} :=
  ⟨specialOrthogonalGroup_isAlmostSpherical_inter_pos n,
    orthogonalGroup_isAlmostSpherical_inter_pos n⟩

/-- **Sections of the crosspolytope of dimension `n / 2`** (p. 346). The `n`-dimensional
crosspolytope has a `32`-almost spherical section of dimension `⌊n / 2⌋`. -/
theorem page_346_half (n : ℕ) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = n / 2 ∧
      IsAlmostSpherical 32 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} : Set L) :=
  exists_isAlmostSpherical_section_crosspolytope (by
    rw [Fintype.card_fin]
    omega)

/-- **Sections of the balls of `ℓ_p`** (p. 353). Let `ε > 0` and `c = min(ε, 1)² / 3500`. The unit
ball of the norm of `ℓ_p` on `ℝⁿ` has `(1 + ε)`-almost spherical sections of all dimensions `k ≤ c
n` if `1 ≤ p ≤ 2`, and of all dimensions `k ≤ c n^(2/p)` if `p ≥ 2`. -/
theorem page_353_lp_balls {p ε : ℝ} (hε : 0 < ε)
    (h : (1 ≤ p ∧ p ≤ 2 ∧ (k : ℝ) ≤ min ε 1 ^ 2 / 3500 * n) ∨
      (2 ≤ p ∧ (k : ℝ) ≤ min ε 1 ^ 2 / 3500 * (n : ℝ) ^ (2 / p))) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
      IsAlmostSpherical (1 + ε)
        ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ^ p ≤ 1} : Set L) := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  have h1 : 1 + min ε 1 ≤ 1 + ε := by linarith [min_le_left ε 1]
  rcases h with ⟨hp, hp2, hk⟩ | ⟨hp2, hk⟩
  · obtain ⟨L, hL, h2⟩ := exists_isAlmostSpherical_section_lpBall_of_le_two (ι := Fin n) (k := k)
      hp hp2 h0 (min_le_right _ _) (by
        rw [Fintype.card_fin]
        linarith)
    exact ⟨L, hL, h2.mono h1⟩
  · obtain ⟨L, hL, h2⟩ := exists_isAlmostSpherical_section_lpBall_of_two_le (ι := Fin n) (k := k)
      hp2 h0 (min_le_right _ _) (by
        rw [Fintype.card_fin]
        linarith)
    exact ⟨L, hL, h2.mono h1⟩

/-- **Exercise 14.6.2** (p. 353). The unit ball of the norm of `ℓ_1` on `ℝⁿ` has a `2`-almost
spherical section of every dimension `k ≤ n / 3500`. -/
theorem exercise_14_6_2 (hk : (k : ℝ) ≤ n / 3500) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
      IsAlmostSpherical 2 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} : Set L) := by
  have h := page_353_lp_balls (n := n) (k := k) (p := 1) one_pos
    (.inl ⟨le_rfl, one_le_two, by
      rw [min_self]
      linarith⟩)
  simpa only [Real.rpow_one, one_add_one_eq_two] using h

end LecturesOnDiscreteGeometry
