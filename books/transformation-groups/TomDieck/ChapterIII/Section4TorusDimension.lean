module

public import TopComb.Cech.TorusDimensionFactors

/-!
# Chapter III, Section 4. The torus dimension formula

For rational Čech spheres we calculate the cohomology of the orbit pair
relative to the stationary set. The circle calculation and the fixed-set
rank theorem give the dimension sum. The resulting multiplicities also
give a polynomial and a real representation in circle coordinates.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.Cech TopComb.Cech.TorusDimension TopComb.BorelFormula MulAction
open scoped Classical

/-- **Definition (4.35)** for rational Čech spheres. The empty fixed space
has dimension `−1`. -/
abbrev definition_III_4_35_torus {G : Type*} [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] (A : Subgroup G) : ℤ := dimension (fixedPoints A X)

section Torus

variable {k n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
  (hX : TorusFinitistic k X)
  (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
  (hS : IsRatCohomologySphere X n)

include hX hfin hS

/-- **Theorem (4.40)(ii)** with a nonempty stationary sphere. The sum is
over the finite set of codimension-one subtori with a strict dimension rise. -/
theorem theorem_III_4_40_torus_fixed {r : ℕ}
    (hF : IsRatCohomologySphere (fixedPoints (Fin k → Circle) X) r) :
    r ≤ n ∧ Even (n - r) ∧ ∃ (d : Subtorus k → ℕ) (s : Finset (Subtorus k)),
      (∀ H, r ≤ d H ∧ d H ≤ n ∧ Even (d H - r) ∧
        IsRatCohomologySphere (fixedPoints H.val X) (d H)) ∧
      (∀ H, H ∈ s ↔ r < d H) ∧ n - r = ∑ H ∈ s, (d H - r) :=
  TorusDimension.formula hX hfin hF hS

/-- **Theorem (4.40)(i)–(ii)** for the polynomial constructed from primitive
weights. The integer formula includes the empty stationary set. -/
theorem theorem_III_4_40_torus_factors :
    ∃ (r : ℕ) (m : Subtorus k →₀ ℕ), Table X n r m ∧
      (∀ H, dimension (fixedPoints (Fin k → Circle) X) < dimension (fixedPoints H.val X) ↔
        ∃ J ∈ m.support, Ideal.span {(torusForms k).s H} = Ideal.span {(torusForms k).s J}) ∧
      (n : ℤ) - dimension (fixedPoints (Fin k → Circle) X) =
        ∑ H ∈ m.support, (dimension (fixedPoints H.val X) -
          dimension (fixedPoints (Fin k → Circle) X)) ∧
      n + 1 = r + 2 * ((torusForms k).product m).totalDegree ∧
      ∀ (H : Subtorus k) (j : ℕ), (torusForms k).s H ^ j ∣ (torusForms k).product m ↔
        r + 2 * j ≤ r + 2 * m H := by
  obtain ⟨r, m, h⟩ := exists_table hX hfin hS
  exact ⟨r, m, h, h.ideal, h.integer, h.polynomial⟩

/-- The strict rises are detected by any irreducible factorization of the
weight polynomial. The factors may be repeated or rescaled. -/
theorem theorem_III_4_40_torus_irreducible {ι : Type*} :
    ∃ (r : ℕ) (m : Subtorus k →₀ ℕ), Table X n r m ∧
      ∀ (s : Finset ι) (u : ι → MvPolynomial (Fin k) ℚ) (b : ι → ℕ),
        (∀ i ∈ s, Irreducible (u i)) → (∀ i ∈ s, b i ≠ 0) →
        Associated ((torusForms k).product m) (∏ i ∈ s, u i ^ b i) →
        ∀ H : Subtorus k, dimension (fixedPoints (Fin k → Circle) X) <
          dimension (fixedPoints H.val X) ↔
            ∃ i ∈ s, Ideal.span {(torusForms k).s H} = Ideal.span {u i} := by
  obtain ⟨r, m, h⟩ := exists_table hX hfin hS
  exact ⟨r, m, h, h.factorization⟩

/-- One finite list of multiplicities gives the fixed dimensions of all
connected subgroups, including nonclosed ones. -/
theorem theorem_III_4_40_torus_connected :
    ∃ (r : ℕ) (m : Subtorus k →₀ ℕ), Table X n r m ∧
      ∀ A : Subgroup (Fin k → Circle), IsConnected (A : Set (Fin k → Circle)) →
        ShiftedSphere (fixedPoints A X)
          (r + ∑ H ∈ m.support with A ≤ H.val, 2 * m H) :=
  all_connected hX hfin hS

/-- The dimension function on connected subgroups comes from a continuous
real representation. Its fixed dimensions include the shift by one. -/
theorem theorem_III_4_40_torus_linear :
    ∃ (t : ℕ) (b : Subtorus k →₀ ℕ) (π : ContRepresentation ℝ (Fin k → Circle) (Model t b)),
      Continuous π ∧ Module.finrank ℝ (Model t b) = n + 1 ∧
      ∀ H : Subgroup (Fin k → Circle), IsConnected (H : Set (Fin k → Circle)) →
        ShiftedSphere (fixedPoints H X) (Module.finrank ℝ (π.restrict H.subtype).invariants) :=
  realization hX hfin hS

end Torus

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [ConnectedSpace G]
  {n : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Theorem (4.40)** for an arbitrary compact connected abelian Lie group
acting on a compact Hausdorff rational Čech sphere with finitely many
isotropy groups. Circle coordinates are supplied by the theorem. -/
theorem theorem_III_4_40_torus_compact (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfin : (Set.range fun x : X => stabilizer G x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (k : ℕ) (e : G ≃ₜ* (Fin k → Circle)) (r : ℕ) (m : Subtorus k →₀ ℕ),
      ShiftedSphere (fixedPoints G X) r ∧
      (∀ H, ShiftedSphere (fixedPoints (kernel e H) X) (r + 2 * m H)) ∧
      (∀ H, dimension (fixedPoints G X) < dimension (fixedPoints (kernel e H) X) ↔
        ∃ J ∈ m.support, Ideal.span {(torusForms k).s H} = Ideal.span {(torusForms k).s J}) ∧
      (n : ℤ) - dimension (fixedPoints G X) =
        ∑ H ∈ m.support, (dimension (fixedPoints (kernel e H) X) - dimension (fixedPoints G X)) ∧
      ∀ A : Subgroup G, IsConnected (A : Set G) → ShiftedSphere (fixedPoints A X)
        (r + ∑ H ∈ m.support with A ≤ kernel e H, 2 * m H) :=
  TorusDimension.compact hG hfin hS

/-- A compact torus action gives a continuous real representation with
the same shifted dimensions for every connected subgroup. -/
theorem theorem_III_4_40_torus_compact_linear (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfin : (Set.range fun x : X => stabilizer G x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (d t : ℕ) (b : Subtorus d →₀ ℕ) (π : ContRepresentation ℝ G (Model t b)),
      Continuous π ∧ Module.finrank ℝ (Model t b) = n + 1 ∧
      ∀ A : Subgroup G, IsConnected (A : Set G) →
        ShiftedSphere (fixedPoints A X) (Module.finrank ℝ (π.restrict A.subtype).invariants) :=
  compact_realization hG hfin hS

end TomDieck
