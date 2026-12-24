module

public import TopComb.Cech.Gysin
public import TopComb.Cech.LocalFiniteness
public import TopComb.Cech.ProductFiberZero
public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.SquaresCech
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace

/-!
# Čech cohomology of the complex projective spaces

* `Cech.nonempty_cohomology_zero_equiv`: `Ȟ⁰(X; M) ≅ M` for a connected Hausdorff space `X`.
* `Cech.subsingleton_cohomology_sphere`: `Ȟⁱ(Sᵐ; M) = 0` for `i ≠ 0, m`.
* `Cech.cohomology_complexProjectiveSpace`: `Ȟⁱ(ℂPⁿ; M) ≅ M` for `i = 0, 2, …, 2n`, and
  `Ȟⁱ(ℂPⁿ; M) = 0` for all other `i`.
* `Cech.sq_two_complexProjectiveSpace_ne_zero`: `Sq²` is nonzero on `Ȟ²(ℂPⁿ; ℤ₂)`, `n ≥ 2`.

The proof uses the Gysin sequence of the free action of the circle on `S²ⁿ⁺¹`: the product with
the Euler class `e ∈ Ȟ²(ℂPⁿ)` is bijective from the degree `i` to the degree `i + 2` for
`i + 2 ≤ 2n`. Above the degree `2n` the groups vanish, since `ℂPⁿ` is a manifold of dimension `2n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction Module Set TopComb.Smith
open TauCeti (ComplexProjectiveSpace)

universe u v

namespace TopComb.Cech

section Connected

variable {X : Type u} [TopologicalSpace X] [T2Space X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **`Ȟ⁰(X; M) ≅ M`** for a connected Hausdorff space `X`. -/
theorem nonempty_cohomology_zero_equiv [ConnectedSpace X] :
    Nonempty (cohomology PUnit.{1} X ∅ M 0 ≃ₗ[R] M) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have : Unique ↥({x₀} : Set X) := Set.uniqueSingleton x₀
  have hr := bijective_cohomologyRestriction_singleton_zero M x₀
    (subsingleton_cohomology_zero_of_preconnected (singleton_nonempty x₀) _)
  exact ⟨(LinearEquiv.ofBijective _ hr).trans ((LinearEquiv.ofBijective _
    (bijective_pointCohomologyMap (Y := ↥({x₀} : Set X)) M 0)).symm.trans (pointEquiv M))⟩

/-- **Spheres have no cohomology in the other degrees**: `Ȟⁱ(Sᵐ; M) = 0` for `i ≠ 0, m`, where
`Sᵐ` is the unit sphere of a real inner product space of dimension `m + 1`. -/
theorem subsingleton_cohomology_sphere {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m i : ℕ} (hE : finrank ℝ E = m + 1) (hi : i ≠ 0) (him : i ≠ m) :
    Subsingleton (cohomology PUnit.{1} (Metric.sphere (0 : E) 1) ∅ M i) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have : Fact (finrank ℝ E = m + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have := subsingleton_cohomology_onePoint M (Submodule.finrank_orthogonal_span_singleton hv0) him
  have := (bijective_restrictMap_singleton M (OnePoint.infty : OnePoint (Submodule.span ℝ {v})ᗮ)
    j).2.subsingleton
  exact (cohomologyIsoOfHomeomorph .rel M (j + 1) (onePointHyperplaneHomeoUnitSphere hv).symm
    preimage_empty).toLinearEquiv.symm.toEquiv.subsingleton

end Connected

section Sphere

variable (n : ℕ)

/-- The unit sphere `S²ⁿ⁺¹` of `ℂⁿ⁺¹`, with the action of the circle by scalar multiplication. -/
def HopfSphere : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

instance : TopologicalSpace (HopfSphere n) :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1))

instance : CompactSpace (HopfSphere n) :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1))

instance : T2Space (HopfSphere n) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1))

instance : MulAction Circle (HopfSphere n) where
  smul g x := ⟨(g : ℂ) • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul]
    exact mem_sphere_zero_iff_norm.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℂ x.1)
  mul_smul g h x := Subtype.ext (mul_smul (g : ℂ) (h : ℂ) x.1)

instance : ContinuousSMul Circle (HopfSphere n) where
  continuous_smul := ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The orbit space `S²ⁿ⁺¹/S¹` is the complex projective space `ℂPⁿ`. -/
def hopfOrbitHomeomorph : orbitRel.Quotient Circle (HopfSphere n) ≃ₜ ComplexProjectiveSpace n where
  toFun := Quotient.lift (fun x => ComplexProjectiveSpace.mk n x) fun x y ⟨g, hg⟩ =>
    (ComplexProjectiveSpace.mk_eq_mk_iff n x y).2 ⟨⟨g, mem_sphere_zero_iff_norm.2 g.norm_coe⟩, hg⟩
  invFun := ComplexProjectiveSpace.lift n (fun x => Quotient.mk (orbitRel Circle (HopfSphere n)) x)
    fun c _ => Quotient.sound ⟨⟨c.1, c.2⟩, rfl⟩
  left_inv x := Quotient.inductionOn x fun y => ComplexProjectiveSpace.lift_mk n _ _ y
  right_inv x := by
    induction x using ComplexProjectiveSpace.inductionOn with
    | h x => rw [ComplexProjectiveSpace.lift_mk]; rfl
  continuous_toFun := (ComplexProjectiveSpace.continuous_mk n).quotient_lift _
  continuous_invFun := by
    have h : Continuous fun x : HopfSphere n =>
        (Quotient.mk _ x : orbitRel.Quotient Circle (HopfSphere n)) := continuous_quotient_mk'
    exact (ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2
      (h.congr fun x => (ComplexProjectiveSpace.lift_mk n _ _ x).symm)

end Sphere

section Projective

variable (n : ℕ) {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The circle acts freely on the sphere. -/
theorem hopfSphere_free (g : Circle) (x : HopfSphere n) (h : g • x = x) : g = 1 := by
  have h1 : (g : ℂ) • x.1 = x.1 := congrArg Subtype.val h
  have hx : x.1 ≠ 0 := fun h0 => by
    simpa [h0] using mem_sphere_zero_iff_norm.1 x.2
  refine Circle.ext ?_
  rw [Circle.coe_one]
  by_contra hne
  refine hx ((smul_eq_zero.1 (?_ : ((g : ℂ) - 1) • x.1 = 0)).resolve_left (sub_ne_zero.2 hne))
  rw [sub_smul, one_smul, h1, sub_self]

/-- `ℂPⁿ` has dimension `2n`. -/
theorem isLocallyEuclidean_complexProjectiveSpace :
    IsLocallyEuclidean (2 * n) (ComplexProjectiveSpace n) :=
  isLocallyEuclidean_iff.2 fun x => by
    have h := isLocallyEuclideanAt_of_chartedSpace (E := Fin n → ℂ) x
    rwa [show finrank ℝ (Fin n → ℂ) = 2 * n by
      rw [Module.finrank_pi_fintype]; simp [mul_comm]] at h

theorem subsingleton_cohomology_hopfSphere {i : ℕ} (hi : i ≠ 0) (hin : i ≠ 2 * n + 1) :
    Subsingleton (cohomology PUnit.{1} (HopfSphere n) ∅ M i) := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin (n + 1))) := InnerProductSpace.rclikeToReal ℂ _
  exact subsingleton_cohomology_sphere (E := EuclideanSpace ℂ (Fin (n + 1))) M
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; ring) hi hin

/-- The orbit space of the sphere is `ℂPⁿ`, on cohomology. -/
def orbitCohomologyEquiv (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle (HopfSphere n)) ∅ M i ≃ₗ[R]
      cohomology PUnit.{1} (ComplexProjectiveSpace n) ∅ M i :=
  (cohomologyIsoOfHomeomorph .rel M i (hopfOrbitHomeomorph n)
    preimage_empty).toLinearEquiv.symm

theorem finitistic_orbit :
    Finitistic (orbitRel.Quotient Circle (HopfSphere n)) :=
  have : CompactSpace (orbitRel.Quotient Circle (HopfSphere n)) :=
    (hopfOrbitHomeomorph n).symm.compactSpace
  finitistic_of_compactSpace

/-- The product with the Euler class is injective from the degree `i ≠ 2n`. -/
theorem injective_gysinCup {i : ℕ} (hi : i ≠ 2 * n) : Function.Injective
    (gysinCup (eulerClass (thomClass R (hopfSphere_free n) (finitistic_orbit n))) M
      (∅ : Set (orbitRel.Quotient Circle (HopfSphere n))) i) := by
  have : Subsingleton (cohomology PUnit.{1} (HopfSphere n)
      (circleProj (HopfSphere n) ⁻¹' ∅) M (i + 1)) :=
    subsingleton_cohomology_hopfSphere n M (Nat.succ_ne_zero i) (by omega)
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨y, rfl⟩ := (exact_gysinConnecting_gysinCup R M (hopfSphere_free n) (finitistic_orbit n)
    isClosed_empty i a).1 ha
  rw [Subsingleton.elim y 0, map_zero]

/-- The product with the Euler class is onto the degree `i + 2` for `i + 1 ≠ 2n`. -/
theorem surjective_gysinCup {i : ℕ} (hi : i + 1 ≠ 2 * n) : Function.Surjective
    (gysinCup (eulerClass (thomClass R (hopfSphere_free n) (finitistic_orbit n))) M
      (∅ : Set (orbitRel.Quotient Circle (HopfSphere n))) i) := by
  have : Subsingleton (cohomology PUnit.{1} (HopfSphere n)
      (circleProj (HopfSphere n) ⁻¹' ∅) M (i + 2)) :=
    subsingleton_cohomology_hopfSphere n M (by omega) (by omega)
  exact fun b => (exact_gysinCup_pullback R M (hopfSphere_free n) (finitistic_orbit n)
    isClosed_empty i b).1 (Subsingleton.elim _ _)

/-- **The Čech cohomology of `ℂPⁿ`**: `Ȟⁱ(ℂPⁿ; M) ≅ M` for even `i ≤ 2n`, and `Ȟⁱ(ℂPⁿ; M) = 0` for
all other `i`. -/
theorem cohomology_complexProjectiveSpace (i : ℕ) :
    (Even i ∧ i ≤ 2 * n →
      Nonempty (cohomology PUnit.{1} (ComplexProjectiveSpace n) ∅ M i ≃ₗ[R] M)) ∧
    (¬(Even i ∧ i ≤ 2 * n) →
      Subsingleton (cohomology PUnit.{1} (ComplexProjectiveSpace n) ∅ M i)) := by
  have hbig : ∀ {i}, 2 * n < i →
      Subsingleton (cohomology PUnit.{1} (ComplexProjectiveSpace n) ∅ M i) := fun hi =>
    subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
      (isLocallyEuclidean_complexProjectiveSpace n) M hi
  rcases lt_or_ge (2 * n) i with hi | hi
  · exact ⟨fun h => absurd h.2 (not_le.2 hi), fun _ => hbig hi⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => exact ⟨fun _ => nonempty_cohomology_zero_equiv M, fun h => absurd ⟨Even.zero, hi⟩ h⟩
    | 1 =>
      refine ⟨fun h => absurd h.1 (by decide), fun _ => ?_⟩
      have h1 : Subsingleton (cohomology PUnit.{1} (HopfSphere n)
          (circleProj (HopfSphere n) ⁻¹' ∅) M 1) :=
        subsingleton_cohomology_hopfSphere n M one_ne_zero (by omega)
      have h2 := injective_circlePullback_one R M (hopfSphere_free n) (finitistic_orbit n)
        (isClosed_empty (X := orbitRel.Quotient Circle (HopfSphere n)))
      have := h2.subsingleton
      exact (orbitCohomologyEquiv n M 1).symm.toEquiv.subsingleton
    | i + 2 =>
      have e := (orbitCohomologyEquiv n M i).symm.trans ((LinearEquiv.ofBijective _
        ⟨injective_gysinCup n M (by omega), surjective_gysinCup n M (by omega)⟩).trans
          (orbitCohomologyEquiv n M (i + 2)))
      obtain ⟨h1, h2⟩ := ih i (by omega) (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨e.symm.trans (h1 ⟨(Nat.even_add.1 h.1).2 even_two, by omega⟩).some⟩
      · have := h2 fun h' => h ⟨h'.1.add even_two, hi⟩
        exact e.symm.toEquiv.subsingleton

/-- **`Sq²` on `ℂPⁿ`**: for `n ≥ 2` the square `Sq² : Ȟ²(ℂPⁿ; ℤ₂) → Ȟ⁴(ℂPⁿ; ℤ₂)` is not zero. -/
theorem sq_two_complexProjectiveSpace_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    Cech.sq (∅ : Set (ComplexProjectiveSpace n)) 2 2 4 rfl ≠ 0 := by
  let e := eulerClass (thomClass (ZMod 2) (hopfSphere_free n) (finitistic_orbit n))
  let N := fieldCoeff.{0, 0} (ZMod 2)
  have hi₀ : Function.Injective (gysinCup e N ∅ 0) := injective_gysinCup n N (by omega)
  have hi₂ : Function.Injective (gysinCup e N ∅ 2) := injective_gysinCup n N (by omega)
  have he : e ≠ 0 := by
    intro h0
    have h1 : gysinCup e N ∅ 0 = 0 := by
      rw [h0]
      exact map_zero _
    obtain ⟨φ⟩ := (cohomology_complexProjectiveSpace n N 0).1 ⟨Even.zero, Nat.zero_le _⟩
    have : Nontrivial N := inferInstanceAs (Nontrivial (ULift (ZMod 2)))
    obtain ⟨x, hx⟩ := exists_ne (0 : N)
    refine hx (((orbitCohomologyEquiv n N 0).trans φ).symm.injective (hi₀ ?_))
    rw [h1]
    rfl
  have h1 : (Cech.sq (∅ : Set (orbitRel.Quotient Circle (HopfSphere n))) 2 2 4 rfl).hom e ≠ 0 := by
    intro h0
    rw [sq_self] at h0
    exact he (hi₂ (Eq.trans h0 (map_zero _).symm))
  intro h0
  refine h1 ?_
  let ψ := hopfOrbitHomeomorph n
  let E := fun i => (cohomologyIsoOfHomeomorph .rel N i ψ preimage_empty).toLinearEquiv
  obtain ⟨y, hy⟩ := (E 2).surjective e
  have h2 := cohomologyMap_sq ψ.continuous (empty_subset _) 2 2 4 rfl y
  rw [h0] at h2
  rw [← hy]
  exact h2.symm.trans (map_zero (E 4))

end Projective

end TopComb.Cech
