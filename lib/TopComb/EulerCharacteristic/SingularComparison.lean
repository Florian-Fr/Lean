module

public import TopComb.EulerCharacteristic.CompactRetract
public import TopComb.EquivariantRetracts.Products
public import TopComb.Cech.SingularComparisonIso
public import TopComb.Cech.SingularComparisonNaturality
public import TopComb.Smith.CohomologyRank
public import TopComb.Volovikov.Kunneth
public import Mathlib.CategoryTheory.MorphismProperty.Retract

@[expose] public section

/-!
# Euclidean neighbourhood retracts: singular cohomology and products

* `IsENR.isIso_cechToSingular`: for a Euclidean neighbourhood retract the comparison map
  `Ȟⁿ(X; M) → Hⁿ(X; M)` from Čech to singular cohomology is an isomorphism, since this holds for
  the open subsets of `ℝᴺ` and passes to retracts.
* `IsENR.eulerChar_eq_singular`: the Euler characteristic of a Euclidean neighbourhood retract in
  Čech cohomology is the alternating sum of the ranks of its singular cohomology.
* `IsENR.eulerChar_prod`: `χ(X × Y) = χ(X) χ(Y)` for compact Euclidean neighbourhood retracts, by
  the Künneth theorem.
-/

noncomputable section

open Set Topology CategoryTheory Module

namespace TopComb

open Cech

/-- **The comparison map from Čech to singular cohomology passes to retracts.** -/
theorem Cech.isIso_cechToSingular_of_retract {X W : TopCat.{0}} (i : X ⟶ W) (r : W ⟶ X)
    (h : i ≫ r = 𝟙 X) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    [hW : IsIso (cechToSingular W R M n)] : IsIso (cechToSingular X R M n) := by
  have hr := cohomologyMap_comp_cechToSingular r R M n
  have hi := cohomologyMap_comp_cechToSingular i R M n
  have e : RetractArrow (cechToSingular X R M n) (cechToSingular W R M n) :=
    { i := Arrow.homMk _ _ hr
      r := Arrow.homMk _ _ hi
      retract := by
        ext1
        · change cohomologyMap (G := PUnit.{1}) .rel M n r.hom.continuous _ _ ≫
            cohomologyMap (G := PUnit.{1}) .rel M n i.hom.continuous _ _ = 𝟙 _
          ext y
          have := cohomologyMap_apply_comp (M := M) (i := n) i.hom.continuous
            r.hom.continuous continuous_id (fun x => ConcreteCategory.congr_hom h x)
            (empty_subset _) (empty_subset _) (empty_subset _) y
          refine this.trans ?_
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            (cohomologyMap_id (G := PUnit.{1}) (k := .rel) (A := (∅ : Set X)) (M := M) (n := n)
              continuous_id (fun _ _ => rfl) (empty_subset _))) y
        · change Smith.cohomologyMap _ M n ≫ Smith.cohomologyMap _ M n = 𝟙 _
          rw [← Smith.cohomologyMap_comp, ← Functor.map_comp, h, CategoryTheory.Functor.map_id,
            Smith.cohomologyMap_id] }
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) e hW

/-- The alternating sum of the Cauchy product of two finite sequences is the product of their
alternating sums. -/
theorem finsum_alternating_antidiagonal {a b c : ℕ → ℕ} {N : ℕ} (ha : ∀ i, N ≤ i → a i = 0)
    (hb : ∀ i, N ≤ i → b i = 0) (hc : ∀ m, c m = ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2) :
    ∑ᶠ m : ℕ, (-1 : ℤ) ^ m * (c m : ℤ) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (a i : ℤ)) * ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (b i : ℤ) := by
  -- compare the values at `-1` of the generating polynomials
  let P : (ℕ → ℕ) → Polynomial ℤ := fun u =>
    ∑ i ∈ Finset.range N, Polynomial.monomial i (u i : ℤ)
  have hP : ∀ u : ℕ → ℕ, (∀ i, N ≤ i → u i = 0) → ∀ i, (P u).coeff i = u i := by
    intro u hu i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases h : i < N
    · rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne' hj) fun h' =>
        (h' (Finset.mem_range.2 h)).elim, Finsupp.single_eq_same]
    · rw [hu i (not_lt.1 h), Nat.cast_zero]
      exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne'
        (ne_of_lt ((Finset.mem_range.1 hj).trans_le (not_lt.1 h)))
  have hev : ∀ (Q : Polynomial ℤ) (u : ℕ → ℕ), (∀ i, Q.coeff i = u i) →
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (u i : ℤ) = Q.eval (-1) := by
    intro Q u hu
    rw [Polynomial.eval_eq_sum_range, finsum_eq_sum_of_support_subset]
    · exact Finset.sum_congr rfl fun i _ => by rw [hu, mul_comm]
    · intro i hi
      rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
      refine Polynomial.le_natDegree_of_ne_zero fun h0 => hi ?_
      change (-1 : ℤ) ^ i * (u i : ℤ) = 0
      rw [← hu, h0, mul_zero]
  rw [hev (P a) a (hP a ha), hev (P b) b (hP b hb), ← Polynomial.eval_mul]
  refine hev _ c fun m => ?_
  rw [Polynomial.coeff_mul, hc, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hP a ha, hP b hb, Nat.cast_mul]

/-- The singular cohomology `Hⁿ(X; k)` with coefficients in a field `k` is the dual space of the
singular homology `Hₙ(X; k)`. -/
def singularCohomologyDualEquiv (k : Type) [Field k] (X : TopCat.{0}) (n : ℕ) :
    singularCohomologyOf X k (ModuleCat.of k k) n ≃ₗ[k]
      Module.Dual k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
        (ModuleCat.of k k)).obj X) :=
  have : Injective (ModuleCat.of k k) :=
    Injective.of_iso (LinearEquiv.toModuleIso (ULift.moduleEquiv : ULift.{0} k ≃ₗ[k] k))
      (inferInstance : Injective (Smith.fieldCoeff.{0, 0} k))
  (TauCeti.ChainComplex.kroneckerEquiv k
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k k)).obj X) (ModuleCat.of k k) n).trans ModuleCat.homLinearEquiv

/-- Over a field `k`, the singular cohomology groups for the two models `k` and `ULift k` of the
coefficient module have the same dimension. -/
theorem finrank_singularCohomologyOf_eq (k : Type) [Field k] (X : TopCat.{0}) (n : ℕ) :
    finrank k (singularCohomologyOf X k (Smith.fieldCoeff.{0, 0} k) n) =
      finrank k (singularCohomologyOf X k (ModuleCat.of k k) n) :=
  ((Smith.cohomologyDualEquiv.{0, 0} _ n).trans
    (singularCohomologyDualEquiv k X n).symm).finrank_eq

namespace IsENR

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Čech and singular cohomology agree for Euclidean neighbourhood retracts**: the comparison map
`Ȟⁿ(X; M) → Hⁿ(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular (h : IsENR X) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    IsIso (cechToSingular (TopCat.of X) R M n) := by
  rcases h with h | ⟨N, e, U, r, he, hU, heU, hr, hre⟩
  · -- the empty space is homeomorphic to the open subset `∅` of `ℝ⁰`
    have := isIso_cechToSingular_of_isOpen (R := R) (M := M) (n := n)
      (isOpen_empty (X := EuclideanSpace ℝ (Fin 0)))
    refine isIso_cechToSingular_of_retract (W := TopCat.of (∅ : Set (EuclideanSpace ℝ (Fin 0))))
      (TopCat.ofHom ⟨fun x => (h.false x).elim, continuous_of_const fun x => (h.false x).elim⟩)
      (TopCat.ofHom ⟨fun x => x.2.elim, continuous_of_const fun x => x.2.elim⟩)
      (by ext x; exact (h.false x).elim) R M n
  · have := isIso_cechToSingular_of_isOpen (R := R) (M := M) (n := n) hU
    exact isIso_cechToSingular_of_retract (W := TopCat.of U)
      (TopCat.ofHom ⟨fun x => ⟨e x, heU (mem_range_self x)⟩, he.continuous.subtype_mk _⟩)
      (TopCat.ofHom ⟨fun y => r y, hr.domRestrict⟩) (by ext x; exact hre x) R M n

/-- **The Euler characteristic of a Euclidean neighbourhood retract in singular cohomology**:
`χ(X) = ∑ (-1)ʲ rank Hʲ(X; ℤ)`. -/
theorem eulerChar_eq_singular (h : IsENR X) : eulerChar X ∅ =
    ∑ᶠ j : ℕ, (-1) ^ j * (finrank ℤ
      ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ intCoeff.{0} j) : ℤ) :=
  finsum_congr fun j => by
    have := h.isIso_cechToSingular ℤ intCoeff.{0} j
    rw [(asIso (cechToSingular (TopCat.of X) ℤ intCoeff.{0} j)).toLinearEquiv.finrank_eq]
    rfl

/-- **Künneth for Euler characteristics**: `χ(X × Y) = χ(X) χ(Y)` for compact Euclidean
neighbourhood retracts `X`, `Y`. -/
theorem eulerChar_prod [CompactSpace X] [CompactSpace Y] (hX : IsENR X) (hY : IsENR Y) :
    eulerChar (X × Y) ∅ = eulerChar X ∅ * eulerChar Y ∅ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- the dimensions of the singular cohomology groups with coefficients in `𝔽₂`
  let b : TopCat.{0} → ℕ → ℕ := fun Z j =>
    finrank (ZMod 2) (singularCohomologyOf Z (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) j)
  have hb : ∀ {Z : Type} [TopologicalSpace Z], IsENR Z → ∀ j,
      finrank (ZMod 2) (cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) j) =
        b (TopCat.of Z) j := by
    intro Z _ hZ j
    have := hZ.isIso_cechToSingular (ZMod 2) (Smith.fieldCoeff.{0, 0} (ZMod 2)) j
    exact (asIso (cechToSingular (TopCat.of Z) (ZMod 2) (Smith.fieldCoeff.{0, 0} (ZMod 2))
      j)).toLinearEquiv.finrank_eq.trans (finrank_singularCohomologyOf_eq (ZMod 2) _ j)
  have hχ : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z], IsENR Z →
      eulerChar Z ∅ = ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * (b (TopCat.of Z) j : ℤ) := by
    intro Z _ _ hZ
    rw [eulerChar_eq_mod 2 hZ.cohomologyFG, gradedEulerChar]
    exact finsum_congr fun j => by rw [hb hZ]
  have hbd : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z], IsENR Z →
      ∃ N, ∀ j, N ≤ j → b (TopCat.of Z) j = 0 := by
    intro Z _ _ hZ
    obtain ⟨-, n, hn⟩ := gradedFG_cohomology_mod 2 hZ.cohomologyFG
    refine ⟨n + 1, fun j hj => ?_⟩
    have := hn j hj
    rw [← hb hZ]
    exact finrank_zero_of_subsingleton
  obtain ⟨N₁, h₁⟩ := hbd hX
  obtain ⟨N₂, h₂⟩ := hbd hY
  rw [hχ hX, hχ hY, hχ (hX.prod hY)]
  refine finsum_alternating_antidiagonal (N := max N₁ N₂)
    (fun i hi => h₁ i ((le_max_left _ _).trans hi))
    (fun i hi => h₂ i ((le_max_right _ _).trans hi)) fun m => ?_
  have hfin : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z], IsENR Z → ∀ j,
      Module.Finite (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2))
        j).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of Z)) := by
    intro Z _ _ hZ j
    have h₁ := (gradedFG_cohomology_mod 2 hZ.cohomologyFG).1 j
    have := hZ.isIso_cechToSingular (ZMod 2) (Smith.fieldCoeff.{0, 0} (ZMod 2)) j
    have h₂ := Module.Finite.equiv ((asIso (cechToSingular (TopCat.of Z) (ZMod 2)
      (Smith.fieldCoeff.{0, 0} (ZMod 2)) j)).toLinearEquiv.trans
        (Smith.cohomologyDualEquiv.{0, 0} _ j))
    exact Module.finite_dual_iff (ZMod 2) |>.1 h₂
  have hfin' : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z], IsENR Z → ∀ j,
      Module.Finite (ZMod 2) (singularCohomologyOf (TopCat.of Z) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) j) := by
    intro Z _ _ hZ j
    have := hfin hZ j
    exact Module.Finite.equiv (singularCohomologyDualEquiv (ZMod 2) (TopCat.of Z) j).symm
  have hK := (LinearEquiv.ofBijective _ (Volovikov.bijective_kunnethCup (ZMod 2) (TopCat.of X)
    (TopCat.of Y) (hfin hX) m)).finrank_eq
  have := hfin' hX
  have := hfin' hY
  let F : Fintype {pq : ℕ × ℕ // pq.1 + pq.2 = m} :=
    Fintype.subtype (Finset.antidiagonal m) fun _ => Finset.mem_antidiagonal
  have ht : ∀ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, Module.Finite (ZMod 2)
      (TensorProduct (ZMod 2)
        (singularCohomologyOf (TopCat.of X) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) pq.1.1)
        (singularCohomologyOf (TopCat.of Y) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) pq.1.2)) :=
    fun _ => inferInstance
  refine hK.symm.trans ?_
  refine (@Module.finrank_directSum (ZMod 2) _ _ _ _ _ _ _ _ ht).trans ?_
  have hsum := Finset.sum_subtype (F := F) (p := fun pq : ℕ × ℕ => pq.1 + pq.2 = m)
    (Finset.antidiagonal m) (fun _ => Finset.mem_antidiagonal)
    fun pq => b (TopCat.of X) pq.1 * b (TopCat.of Y) pq.2
  rw [hsum]
  exact Finset.sum_congr rfl fun pq _ => Module.finrank_tensorProduct

end IsENR

end TopComb
