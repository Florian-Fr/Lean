module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TopComb.CechBorel.FixedPointExercises.RealProjectiveCohomology
public import TopComb.ConstructibleComplexes.Basic
public import TopComb.ConstructibleComplexes.Coefficients
public import TopComb.Embedding.HemiIcosahedron
public import TopComb.LocalHomology.Balls
public import TopComb.MonomialIdeals.ProjectivePlaneSix
public import TopComb.Polytope.BoundaryPoly

/-!
# Triangulated real projective spaces

The real projective spaces show that acyclicity and the Cohen–Macaulay property depend on the
coefficients. Let `d ≥ 2`, and let `K` be a finite complex whose polyhedron is homeomorphic to
`ℝPᵈ`.

* `TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace`: for `3 ≤ m ≤ d + 1`
  the reduced homology of `K` with coefficients in `R` vanishes in the degrees below `m - 1` if and
  only if `2` is a unit of `R`.
* `TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace_of_even`: for even `d`
  this holds for all `m ≥ 3`. So `K` is acyclic over all fields of characteristic different from `2`
  and over no other field.
* `TopComb.Coefficients.isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace`: **`K` is
  Cohen–Macaulay over `R` if and only if `2` is a unit of `R`**. So `K` is Cohen–Macaulay over `ℚ`
  and modulo every odd prime number, but not modulo `2` and not over `ℤ`.
* `TopComb.Coefficients.isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace`: for a field,
  in any universe, the condition is that `2 ≠ 0`.
* `TopComb.Coefficients.isCohenMacaulay_iff_of_homologyManifold`: a triangulation of a homology
  manifold of dimension `d` is Cohen–Macaulay if and only if the reduced homology of the manifold
  vanishes below the degree `d`.

So `K` is not constructible
(`TopComb.Coefficients.not_isConstructible_of_homeomorph_realProjectiveSpace`).

For `d = 2` such a complex is the triangulation of the projective plane with six vertices
(`TopComb.Coefficients.nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace`), for which the
statement over fields is also `TopComb.MonomialIdeals.isCohenMacaulay_projectivePlaneSix_iff`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  Section 11.
* A. Hatcher, *Algebraic topology*, Cambridge University Press (2002), Example 2.42.
-/

public section

open CategoryTheory Limits AlgebraicTopology TauCeti PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TopComb.LocalHomology

namespace TopComb.Coefficients

section Manifold

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {d : ℕ} {ι : Type*} [Finite ι]
  [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- Let `X` be a homology manifold of dimension `d` over `R`, with or without boundary. A
triangulation of `X` is Cohen–Macaulay over `R` if and only if the reduced homology of `X` vanishes
below the degree `d`. -/
theorem isCohenMacaulay_iff_of_homologyManifold
    (h : ∀ x : X, ∀ i, i ≠ d → IsZero (localHomology (ModuleCat.of R R) {x} i))
    (e : Nerve.Poly K ≃ₜ X) : IsCohenMacaulay R K ↔ IsHomologyAcyclicBelow R X d := by
  refine ⟨fun hCM => ?_, fun h' => isCohenMacaulay_of_homologyManifold h h' e⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fun _ _ => isZero_of_subsingleton R _
  by_cases hK : K = ⊥
  · have : IsEmpty (TopCat.of X) := e.symm.isEmpty_congr.2
      (not_nonempty_iff.1 fun h => nonempty_poly_iff.1 h hK)
    exact fun i _ => isZero_reducedSingularHomologyFunctor_of_isEmpty _ _ i
  have := Fintype.ofFinite ι
  obtain ⟨d', hd', hσ'⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨x, hx⟩ := (localHomology_dimension (R := R) hd' hσ' e).2
  obtain rfl : d' = d := by
    by_contra hne
    exact hx (h x d' hne)
  exact ((isCohenMacaulay_iff_of_homeomorph hd' hσ' e).1 hCM).1

end Manifold

section Homology

variable {R : Type} [CommRing R] {d m : ℕ}

/-- The local homology of the real projective space of dimension `d` vanishes outside the degree
`d`. -/
theorem isZero_localHomology_realProjectiveSpace (x : RealProjectiveSpace d) {i : ℕ} (hi : i ≠ d) :
    IsZero (localHomology (ModuleCat.of R R) {x} i) := by
  obtain ⟨φ, hφ, u, rfl⟩ :=
    Cech.isLocallyEuclidean_iff.1 (CechBorel.isLocallyEuclidean_realProjectiveSpace d) x
  exact isZero_of_isOpenEmbedding finrank_euclideanSpace_fin hφ .id u hi

/-- If the first homology of `ℝPᵈ`, where `d ≥ 2`, vanishes, then `2` is a unit. -/
theorem isUnit_two_of_isHomologyAcyclicBelow (hd : 2 ≤ d) (hm : 2 ≤ m)
    (h : IsHomologyAcyclicBelow R (RealProjectiveSpace d) m) : IsUnit (2 : R) := by
  have h₁ := h 1 (by omega)
  rw [reducedSingularHomologyFunctor_succ] at h₁
  have := ModuleCat.subsingleton_of_isZero h₁
  have h₂ := (RealProjectiveSpace.singularHomologyLinearEquivOfOdd (N := d) R odd_one
    (by omega)).symm.injective.subsingleton
  rw [Submodule.Quotient.subsingleton_iff] at h₂
  exact Ideal.span_singleton_eq_top.1 h₂

/-- If `2` is a unit, the reduced homology of `ℝPᵈ` vanishes, except possibly in the degree `d` for
odd `d`. -/
theorem isZero_reducedHomology_realProjectiveSpace (h2 : IsUnit (2 : R)) {i : ℕ}
    (hi : i = d → Even d) : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) i).obj
      (TopCat.of (RealProjectiveSpace d))) := by
  match i with
  | 0 =>
    have : PathConnectedSpace (TopCat.of (RealProjectiveSpace d)) :=
      RealProjectiveSpace.instPathConnectedSpace d
    exact isZero_reducedSingularHomologyFunctor_zero _ _
  | i + 1 =>
    rw [reducedSingularHomologyFunctor_succ]
    rcases Nat.even_or_odd (i + 1) with he | ho
    · exact RealProjectiveSpace.isZero_singularHomology_of_even R h2.isRegular.right he
        i.succ_ne_zero
    · rcases lt_trichotomy (i + 1) d with hlt | heq | hgt
      · have : Subsingleton (R ⧸ Submodule.span R {(2 : R)}) :=
          Submodule.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 h2)
        have :=
          (RealProjectiveSpace.singularHomologyLinearEquivOfOdd R ho hlt).injective.subsingleton
        exact ModuleCat.isZero_of_subsingleton _
      · exact absurd (hi heq) (by rw [← heq]; exact Nat.not_even_iff_odd.2 ho)
      · exact RealProjectiveSpace.isZero_singularHomology_of_lt R hgt

/-- For `2 ≤ m ≤ d`, the reduced homology of `ℝPᵈ` vanishes below the degree `m` if and only if `2`
is a unit. -/
theorem isHomologyAcyclicBelow_realProjectiveSpace_iff (hm : 2 ≤ m) (hmd : m ≤ d) :
    IsHomologyAcyclicBelow R (RealProjectiveSpace d) m ↔ IsUnit (2 : R) :=
  ⟨isUnit_two_of_isHomologyAcyclicBelow (hm.trans hmd) hm, fun h2 _ hi =>
    isZero_reducedHomology_realProjectiveSpace h2 fun h => by omega⟩

/-- For even `d ≥ 2` and all `m ≥ 2`, the reduced homology of `ℝPᵈ` vanishes below the degree `m` if
and only if `2` is a unit. -/
theorem isHomologyAcyclicBelow_realProjectiveSpace_iff_of_even (hd : 2 ≤ d) (hd' : Even d)
    (hm : 2 ≤ m) : IsHomologyAcyclicBelow R (RealProjectiveSpace d) m ↔ IsUnit (2 : R) :=
  ⟨isUnit_two_of_isHomologyAcyclicBelow hd hm, fun h2 _ _ =>
    isZero_reducedHomology_realProjectiveSpace h2 fun _ => hd'⟩

end Homology

section Complexes

variable {d m : ℕ} {ι : Type*} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

omit [DecidableEq ι] in
theorem ne_bot_of_homeomorph_realProjectiveSpace (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) :
    K ≠ ⊥ := nonempty_poly_iff.1 (e.toEquiv.nonempty_congr.2 inferInstance)

omit [DecidableEq ι] in
/-- Let `K` be a triangulation of `ℝPᵈ`, and let `3 ≤ m ≤ d + 1`. The reduced homology of `K` with
coefficients in `R` vanishes in the degrees below `m - 1` if and only if `2` is a unit of `R`. -/
theorem isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace {R : Type} [CommRing R] (hm : 3 ≤ m)
    (hmd : m ≤ d + 1) (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) :
    IsAcyclicBelow R K m ↔ IsUnit (2 : R) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← isHomologyAcyclicBelow_iff (ne_bot_of_homeomorph_realProjectiveSpace e) e,
    isHomologyAcyclicBelow_realProjectiveSpace_iff (by omega) (by omega)]

omit [DecidableEq ι] in
/-- Let `K` be a triangulation of `ℝPᵈ` for an even number `d ≥ 2`, and let `m ≥ 3`. The reduced
homology of `K` with coefficients in `R` vanishes in the degrees below `m - 1` if and only if `2` is
a unit of `R`. -/
theorem isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace_of_even {R : Type} [CommRing R]
    (hd : 2 ≤ d) (hd' : Even d) (hm : 3 ≤ m) (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) :
    IsAcyclicBelow R K m ↔ IsUnit (2 : R) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← isHomologyAcyclicBelow_iff (ne_bot_of_homeomorph_realProjectiveSpace e) e,
    isHomologyAcyclicBelow_realProjectiveSpace_iff_of_even hd hd' (by omega)]

/-- **A triangulation of the real projective space of dimension `d ≥ 2` is Cohen–Macaulay over `R`
if and only if `2` is a unit of `R`.** -/
theorem isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace {R : Type} [CommRing R] (hd : 2 ≤ d)
    (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) : IsCohenMacaulay R K ↔ IsUnit (2 : R) :=
  (isCohenMacaulay_iff_of_homologyManifold
    (fun x _ hi => isZero_localHomology_realProjectiveSpace x hi) e).trans
      (isHomologyAcyclicBelow_realProjectiveSpace_iff hd le_rfl)

/-- **A triangulation of the real projective space of dimension `d ≥ 2` is Cohen–Macaulay over a
field if and only if the characteristic of the field is not `2`.** -/
theorem isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace {k : Type*} [Field k]
    (hd : 2 ≤ d) (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) :
    IsCohenMacaulay k K ↔ (2 : k) ≠ 0 := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have := Fact.mk hpp
    let _ := _root_.ZMod.algebra k p
    rw [isCohenMacaulay_iff_of_algebra (ZMod p) k,
      isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace hd e, isUnit_iff_ne_zero,
      ← map_ne_zero_iff _ (algebraMap (ZMod p) k).injective, map_ofNat]
  · have := CharP.charP_to_charZero k
    exact iff_of_true ((isCohenMacaulay_iff_of_algebra ℚ k).2
      ((isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace hd e).2
        (isUnit_iff_ne_zero.2 two_ne_zero))) two_ne_zero

/-- A triangulation of the real projective space of dimension `d ≥ 2` is not Cohen–Macaulay over
`ℤ`. -/
theorem not_isCohenMacaulay_int_of_homeomorph_realProjectiveSpace (hd : 2 ≤ d)
    (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) : ¬ IsCohenMacaulay ℤ K := by
  rw [isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace hd e, Int.isUnit_iff]
  decide

/-- A triangulation of the real projective space of dimension `d ≥ 2` is not constructible. -/
theorem not_isConstructible_of_homeomorph_realProjectiveSpace (hd : 2 ≤ d)
    (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) (n : ℕ) : ¬ IsConstructible K n := fun h =>
  not_isCohenMacaulay_int_of_homeomorph_realProjectiveSpace hd e h.isCohenMacaulay

/-- The polyhedron of the complex with six vertices is the real projective plane. -/
theorem nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace :
    Nonempty (Nerve.Poly MonomialIdeals.projectivePlaneSix ≃ₜ RealProjectiveSpace 2) :=
  ⟨(Polytope.polyHomeomorphSpace _ Embedding.rp2Six fun _ => Iff.rfl).trans
    Embedding.hemiIcosahedronHomeomorph⟩

end Complexes

end TopComb.Coefficients
