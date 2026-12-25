module

public import TopComb.ChernClasses.PowerSums
public import TopComb.CircleSigns.ClassSeries

/-!
# Multiplicative classes of complex vector bundles

Let `K` be a commutative `ℚ`-algebra and `f` a power series over `K` with invertible constant term
`f_0`. The multiplicative class of a complex vector bundle `E` of rank `r` with characteristic
series `f` is `f_0^r exp (∑ ℓ_k s_k(E) x^k)`, where `log (f / f_0) = ∑ ℓ_k x^k` and `s_k(E)` are the
power sums. If `E` is a sum of line bundles with first Chern classes `a_i`, this is
`∏ f(a_i x)`. The coefficient of `x^n` is the part of the class in degree `2n`.

* `HasRank.classSeries K f`: the class, a power series over the even cohomology;
* `HasRank.coeff_classSeries_of_line`: for a line bundle it is `f(c_1(L) x)`;
* `HasRank.classSeries_sum`: **multiplicativity** for direct sums of bundles;
* `HasRank.classSeries_mul`: multiplicativity in the characteristic series;
* `FiberMap.classSeries_eq`: naturality;
* `HasRank.coeff_classSeries_one_add_X`: for `f = 1 + x` one obtains the Chern classes;
* `HasRank.multClass K f n`, `HasRank.evenClass_multClass`: the part in `H^{2n}(X; K)`; the
  coefficient of `x^n` is homogeneous if `K` is a field.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module PowerSeries

namespace TopComb

/-! ### The even cohomology as a graded algebra -/

/-- The even cohomology with coefficients in a `ℚ`-algebra is a `ℚ`-algebra. -/
abbrev EvenCohomology.algebraRat (K : Type) [CommRing K] [Algebra ℚ K] (X : TopCat.{0}) :
    Algebra ℚ (EvenCohomology K X) :=
  ((algebraMap K (EvenCohomology K X)).comp (algebraMap ℚ K)).toAlgebra

/-- The classes of degree `2i` in the even cohomology. -/
def evenDegree (K : Type) [CommRing K] (X : TopCat.{0}) (i : ℕ) :
    Submodule K (EvenCohomology K X) := LinearMap.range (evenClass (even_two_mul i))

theorem mem_evenDegree {K : Type} [CommRing K] {X : TopCat.{0}} {i : ℕ} {x : EvenCohomology K X} :
    x ∈ evenDegree K X i ↔ evenClass (even_two_mul i) (x.val (2 * i)) = x := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rintro ⟨a, rfl⟩
  rw [val_evenClass, cohomologyOf_apply_same]

instance (K : Type) [CommRing K] (X : TopCat.{0}) : SetLike.GradedMonoid (evenDegree K X) where
  one_mem := ⟨cohomologyOne, evenClass_one⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (evenClass_mul _ _ (even_two_mul (i + j)) (mul_add 2 i j).symm a b).symm⟩

theorem isInternal_evenDegree (K : Type) [CommRing K] (X : TopCat.{0}) :
    DirectSum.IsInternal (evenDegree K X) := by
  classical
  have hval (y : DirectSum ℕ fun i ↦ evenDegree K X i) (k : ℕ) :
      (DirectSum.coeAddMonoidHom (evenDegree K X) y).val (2 * k) = (y k).1.val (2 * k) := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' h h' => rw [map_add, map_add, DirectSum.add_apply, h, h', DirectSum.add_apply,
        Submodule.coe_add, map_add, DirectSum.add_apply]
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : i = k
      · subst h
        rw [DirectSum.of_eq_same]
      · obtain ⟨a, b, rfl⟩ := a
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
        change cohomologyOf (2 * i) b (2 * k) = 0
        exact cohomologyOf_apply_of_ne (by omega) b
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ DFinsupp.ext fun k ↦ Subtype.ext ?_
    rw [← mem_evenDegree.1 (y k).2, ← hval, hy, map_zero, DirectSum.zero_apply, map_zero]
    rfl
  · intro x
    refine ⟨∑ n ∈ DFinsupp.support x.val, DirectSum.of (fun i ↦ evenDegree K X i) (n / 2)
      ⟨evenClass (even_two_mul (n / 2)) (x.val (2 * (n / 2))), _, rfl⟩, ?_⟩
    refine EvenCohomology.ext fun k ↦ ?_
    rw [hval, DFinsupp.finsetSum_apply, Finset.sum_eq_single (2 * k)]
    · rw [Nat.mul_div_cancel_left k two_pos, DirectSum.of_eq_same]
      exact cohomologyOf_apply_same _ _
    · intro n hn hnk
      have h : n / 2 ≠ k := by
        rintro rfl
        rcases Nat.even_or_odd n with h | h
        · exact hnk (Nat.two_mul_div_two_of_even h).symm
        · exact (DFinsupp.mem_support_iff.1 hn) (x.val_apply_of_odd h)
      rw [DirectSum.of_eq_of_ne _ _ _ h.symm]
    · intro h
      rw [Nat.mul_div_cancel_left k two_pos, DirectSum.of_eq_same]
      exact Subtype.ext ((congrArg (evenClass _) (DFinsupp.notMem_support_iff.1 h)).trans
        (map_zero _))

instance (K : Type) [CommRing K] (X : TopCat.{0}) : GradedAlgebra (evenDegree K X) :=
  { (inferInstance : SetLike.GradedMonoid (evenDegree K X)),
    (isInternal_evenDegree K X).chooseDecomposition with }

namespace ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : ComplexProjectionBundle X V} {r : ℕ} (K : Type) [CommRing K] [Algebra ℚ K]
  (hr : E.HasRank r) (f : K⟦X⟧)

/-- **The multiplicative class with characteristic series `f`** of a complex vector bundle: the
power series `f_0^r exp (∑ ℓ_k s_k(E) x^k)` over the even cohomology. -/
def HasRank.classSeries : (EvenCohomology K (TopCat.of X))⟦X⟧ :=
  letI := EvenCohomology.algebraRat K (TopCat.of X)
  CircleSigns.classSeries (PowerSeries.map (algebraMap K _) f) (hr.chernPoly K)

/-- The part of the multiplicative class in `H^{2n}(X; K)`. -/
def HasRank.multClass (n : ℕ) : CohomologyGroup K (TopCat.of X) (2 * n) :=
  (coeff n (hr.classSeries K f)).val (2 * n)

variable {f}

theorem isUnit_constantCoeff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {g : R⟦X⟧} (hg : IsUnit (constantCoeff g)) : IsUnit (constantCoeff (PowerSeries.map φ g)) := by
  rw [CircleSigns.constCoeff_map]
  exact hg.map φ

/-- **Multiplicativity** for direct sums of vector bundles. -/
theorem HasRank.classSeries_sum (hf : IsUnit (constantCoeff f)) {F : ComplexProjectionBundle X W}
    {s : ℕ} (hs : F.HasRank s) :
    (hr.sum hs).classSeries K f = hr.classSeries K f * hs.classSeries K f := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  rw [classSeries, hr.chernPoly_sum K hs]
  exact CircleSigns.classSeries_mul_poly (isUnit_constantCoeff_map _ hf)
    (hr.isMonicOfRank_chernPoly K).monic (hs.isMonicOfRank_chernPoly K).monic

/-- Multiplicativity in the characteristic series. -/
theorem HasRank.classSeries_mul {g : K⟦X⟧} (hf : IsUnit (constantCoeff f))
    (hg : IsUnit (constantCoeff g)) :
    hr.classSeries K (f * g) = hr.classSeries K f * hr.classSeries K g := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  rw [classSeries, map_mul]
  exact CircleSigns.classSeries_mul_series (isUnit_constantCoeff_map _ hf)
    (isUnit_constantCoeff_map _ hg) _

/-- **Naturality** of the multiplicative class. -/
theorem FiberMap.classSeries_eq (hf : IsUnit (constantCoeff f)) {Y : Type} [TopologicalSpace Y]
    {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E') (hr' : E'.HasRank r) :
    hr.classSeries K f =
      PowerSeries.map (evenMap (TopCat.ofHom g)).toRingHom (hr'.classSeries K f) := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  let _ := EvenCohomology.algebraRat K (TopCat.of Y)
  have h : PowerSeries.map (algebraMap K (EvenCohomology K (TopCat.of X))) f =
      PowerSeries.map (evenMap (TopCat.ofHom g)).toRingHom
        (PowerSeries.map (algebraMap K (EvenCohomology K (TopCat.of Y))) f) := by
    ext n
    rw [coeff_map, coeff_map, coeff_map]
    exact ((evenMap (TopCat.ofHom g)).commutes _).symm
  rw [HasRank.classSeries, φ.chernPoly_eq K hr hr', h]
  exact (CircleSigns.map_classSeries _ (isUnit_constantCoeff_map _ hf)
    (hr'.isMonicOfRank_chernPoly K).monic).symm

/-- Naturality of the part of degree `2n`. -/
theorem FiberMap.multClass_eq (hf : IsUnit (constantCoeff f)) {Y : Type} [TopologicalSpace Y]
    {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E') (hr' : E'.HasRank r)
    (n : ℕ) : hr.multClass K f n =
      cohomologyMap (TopCat.ofHom g) (2 * n) (hr'.multClass K f n) := by
  rw [HasRank.multClass, φ.classSeries_eq K hr hf hr', coeff_map]
  exact cohomologyRingMap_apply _ _ _

/-- **The multiplicative class of a line bundle** is `f(c_1(L) x)`. -/
theorem HasRank.coeff_classSeries_of_line (h : E.HasRank 1) (hf : IsUnit (constantCoeff f))
    (n : ℕ) : coeff n (h.classSeries K f) = coeff n f • h.evenChern K 1 ^ n := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  have h₂ := CircleSigns.map_classSeries_eq_prod (RingHom.id (EvenCohomology K (TopCat.of X)))
    (isUnit_constantCoeff_map (algebraMap K _) hf) (h.isMonicOfRank_chernPoly K).monic
    (s := {h.evenChern K 1}) (by rw [Polynomial.map_id, h.chernPoly_of_line K]; simp)
  rw [Multiset.map_singleton, Multiset.prod_singleton] at h₂
  have h₃ := congrArg (coeff n) h₂
  rw [coeff_map, coeff_rescale, coeff_map, coeff_map] at h₃
  exact h₃.trans (by rw [RingHom.id_apply, mul_comm, Algebra.smul_def])

/-- For `f = 1 + x` the multiplicative class is the total Chern class. -/
theorem HasRank.coeff_classSeries_one_add_X (n : ℕ) :
    coeff n (hr.classSeries K (1 + PowerSeries.X)) = hr.evenChern K n := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  rw [classSeries, map_add, map_one, map_X, ← hr.lowerCoeff_chernPoly K]
  exact CircleSigns.classSeries_one_add_X (hr.isMonicOfRank_chernPoly K).monic n

/-- **The coefficient of `x^n` is homogeneous** of degree `2n`. -/
theorem HasRank.evenClass_multClass (k : Type) [Field k] [CharZero k] {f : k⟦X⟧}
    (hf : constantCoeff f ≠ 0) (n : ℕ) :
    evenClass (even_two_mul n) (hr.multClass k f n) = coeff n (hr.classSeries k f) := by
  let _ := EvenCohomology.algebraRat k (TopCat.of X)
  refine mem_evenDegree.1 (CircleSigns.coeff_classSeries_mem (evenDegree k (TopCat.of X)) hf
    (hr.isMonicOfRank_chernPoly k).monic (fun i hi ↦ ?_) n)
  have h := hr.lowerCoeff_chernPoly k i
  rw [CircleSigns.lowerCoeff, ite_eq_left hi] at h
  exact h ▸ ⟨_, rfl⟩

end ComplexProjectionBundle

end TopComb
