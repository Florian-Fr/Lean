module

public import TopComb.Cohomology.SpherePeriodIntegral
public import TopComb.IntegralCohomologySpheres.RationalCharacters
public import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Integral cohomology spheres are integral homology spheres

Let `X` be a space and `i` a degree such that the homomorphisms to `ℤ` separate the points of the
integral singular cohomology groups of `X` in the degrees `i` and `i + 1`. Then all characters of
the integral homology group `H_i(X)` lift to `ℚ`, and the evaluation `Hⁱ(X) → Hom(H_i(X), ℤ)` is
bijective. The proof uses the exact cohomology sequence of the coefficients `ℤ → ℚ → ℚ/ℤ`.
Consequently

* `TopComb.IntegralCohomologySpheres.subsingleton_homology`: if `Hⁱ(X) = 0`, then `H_i(X) = 0`;
* `TopComb.IntegralCohomologySpheres.nonempty_homology_equiv`: if `Hⁱ(X) ≅ ℤ`, then `H_i(X) ≅ ℤ`;
* `TopComb.IntegralCohomologySpheres.homologySphere`: a path connected space with the integral
  cohomology of an `n`-sphere, `n > 0`, and invariant orientation has the integral homology of an
  `n`-sphere with invariant orientation.

The homology groups are not assumed to be finitely generated.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicTopology

namespace TopComb.IntegralCohomologySpheres

open SpherePeriod RationalCharacters

attribute [local instance 2000] ModuleCat.instLinear

local notation "A" => ModuleCat.of ℤ ℤ

/-- The rational numbers as a coefficient module. -/
abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℚ

/-- The group `ℚ/ℤ` as a coefficient module. -/
abbrev T : ModuleCat.{0} ℤ := ModuleCat.of ℤ RatCircle

instance : Injective Q :=
  Module.injective_object_of_injective_module (inj := (Module.Baer.of_divisible ℚ).injective)

instance : Injective T :=
  Module.injective_object_of_injective_module
    (inj := (Module.Baer.of_divisible RatCircle).injective)

/-- The inclusion of the integers into the rational numbers. -/
def incl : A ⟶ Q := ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap

/-- The projection of the rational numbers onto `ℚ/ℤ`. -/
def proj : Q ⟶ T :=
  ModuleCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

theorem incl_apply (a : ℤ) : incl a = (a : ℚ) := rfl

theorem proj_apply (q : ℚ) : proj q = (q : RatCircle) := rfl

/-- The coefficient sequence `ℤ → ℚ → ℚ/ℤ`. -/
abbrev coefficients : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk incl proj (by
    ext
    exact (coe_eq_zero_iff_int _).2 ⟨_, rfl⟩)

theorem coefficients_exact : coefficients.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 fun (_ _ : ℤ) h ↦ Int.cast_injective (α := ℚ) h
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ (coe_eq_zero_iff_int x).1 hx
  epi_g := (ModuleCat.epi_iff_surjective _).2 QuotientAddGroup.mk_surjective

/-- The homomorphisms to `ℤ` separate the points of an abelian group. -/
def Separated (M : Type*) [AddCommGroup M] : Prop := ∀ x : M, (∀ θ : M →+ ℤ, θ x = 0) → x = 0

theorem Separated.of_subsingleton (M : Type*) [AddCommGroup M] [Subsingleton M] : Separated M :=
  fun _ _ ↦ Subsingleton.elim _ _

theorem Separated.of_equiv {M : Type*} [AddCommGroup M] (e : M ≃+ ℤ) : Separated M :=
  fun _ h ↦ e.injective ((h e.toAddMonoidHom).trans (map_zero e).symm)

/-- A homomorphism of abelian groups as a morphism of modules, for any module structure. -/
def homOf (M N : ModuleCat.{0} ℤ) (f : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f, map_add' := f.map_add, map_smul' := fun a x ↦ map_intCast_smul f ℤ ℤ a x }

theorem homOf_apply (M N : ModuleCat.{0} ℤ) (f : M →+ N) (x : M) : homOf M N f x = f x := rfl

variable (X : TopCat.{0}) (i : ℕ)

/-- If the homomorphisms to `ℤ` separate the points of `Hⁱ⁺¹(X)`, the connecting homomorphism
`Hⁱ(X; ℚ/ℤ) → Hⁱ⁺¹(X)` is zero. -/
theorem bockstein_eq_zero (h : Separated (Coh X (i + 1))) (x : X.singularCohomology A ℤ T i) :
    X.singularCohomologyBockstein A ℤ coefficients_exact i (i + 1) rfl x = 0 := by
  refine h _ fun θ ↦ ?_
  let δ := X.singularCohomologyBockstein A ℤ coefficients_exact i (i + 1)
  let u := X.singularKroneckerEquiv (R := A) (M := T) ℤ i
  let v : (H X i →+ RatCircle) →+ X.singularCohomology A ℤ T i :=
    AddMonoidHom.mk' (fun χ ↦ u.symm (homOf (H X i) T χ)) fun χ χ' ↦ by
      rw [← map_add]
      rfl
  have h₀ := eq_zero_of_hom_int ((θ.comp δ.hom.toAddMonoidHom).comp v)
  have hx : v (u x).hom.toAddMonoidHom = x := u.symm_apply_apply x
  have h₁ : θ (δ (v (u x).hom.toAddMonoidHom)) = 0 := DFunLike.congr_fun h₀ _
  rwa [hx] at h₁

/-- If the homomorphisms to `ℤ` separate the points of `Hⁱ⁺¹(X)`, all characters of `H_i(X)` lift
to `ℚ`. -/
theorem lifts (h : Separated (Coh X (i + 1))) (χ : H X i →+ RatCircle) : Lifts χ := by
  obtain ⟨a, ha⟩ := (X.singularKroneckerEquiv (R := A) (M := T) ℤ i).surjective
    (homOf (H X i) T χ)
  rw [TopCat.singularKroneckerEquiv_apply] at ha
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (X.singularCohomology_exact_coefficient₃ A ℤ coefficients_exact i (i + 1)) a
    (bockstein_eq_zero X i h a)
  let g : H X i ⟶ Q := X.singularKronecker ℤ i b
  have he : g ≫ proj = homOf (H X i) T χ :=
    (X.singularKronecker_coefficient_naturality ℤ proj i b).symm.trans
      ((congrArg (X.singularKronecker ℤ i) hb).trans ha)
  exact ⟨g.hom.toAddMonoidHom, fun x ↦ ConcreteCategory.congr_hom he x⟩

/-- If the homomorphisms to `ℤ` separate the points of `Hⁱ(X)`, the evaluation of `Hⁱ(X)` on
`H_i(X)` is bijective. -/
theorem bijective_kronecker (h : Separated (Coh X i)) :
    Function.Bijective (X.singularKronecker (R := A) (M := A) ℤ i) := by
  refine ⟨?_, X.singularKronecker_surjective A A i⟩
  obtain _ | j := i
  · exact (X.singularKronecker_bijective_zero (R := A) (M := A) ℤ).1
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h₀ : homologyMap (((TopCat.toSSet.obj X).chainComplex A).linearYonedaObjMap ℤ incl)
      (j + 1) x = 0 := by
    apply (X.singularKroneckerEquiv (R := A) (M := Q) ℤ (j + 1)).injective
    rw [map_zero, TopCat.singularKroneckerEquiv_apply]
    exact (X.singularKronecker_coefficient_naturality ℤ incl (j + 1) x).trans
      ((congrArg (· ≫ incl) hx).trans zero_comp)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (X.singularCohomology_exact_coefficient₁ A ℤ coefficients_exact j (j + 1)) x h₀
  exact hy.symm.trans (bockstein_eq_zero X j h y)

/-- The evaluation of `Hⁱ(X)` as an isomorphism onto the group of homomorphisms. -/
def evaluation (h : Separated (Coh X i)) : Coh X i ≃+ (H X i →+ ℤ) :=
  (AddEquiv.ofBijective (X.singularKronecker (R := A) (M := A) ℤ i)
    (bijective_kronecker X i h)).trans
    { toFun := fun f ↦ f.hom.toAddMonoidHom
      invFun := fun f ↦ homOf (H X i) A f
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- If `Hⁱ(X) = 0` and the homomorphisms to `ℤ` separate the points of `Hⁱ⁺¹(X)`, then
`H_i(X) = 0`. -/
theorem subsingleton_homology [Subsingleton (Coh X i)] (h : Separated (Coh X (i + 1))) :
    Subsingleton (H X i) :=
  subsingleton_of_lifts (lifts X i h) fun φ ↦ by
    let e := evaluation X i (.of_subsingleton _)
    rw [← e.apply_symm_apply φ, Subsingleton.elim (e.symm φ) 0, map_zero]

/-- If `Hⁱ(X) ≅ ℤ` and the homomorphisms to `ℤ` separate the points of `Hⁱ⁺¹(X)`, then
`H_i(X) ≅ ℤ`. -/
theorem nonempty_homology_equiv (e : Coh X i ≃+ ℤ) (h : Separated (Coh X (i + 1))) :
    Nonempty (H X i ≃+ ℤ) :=
  nonempty_equiv_int (lifts X i h) ((evaluation X i (.of_equiv e)).symm.trans e)

section Spheres

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {n : ℕ} (s : CohSphere G Y n)

include s

theorem separated (i : ℕ) (hi : i ≠ 0) : Separated (Coh (TopCat.of Y) i) := by
  by_cases h : i = n
  · subst h
    exact .of_equiv s.generator.toAddEquiv
  · have := ModuleCat.isZero_iff_subsingleton.1 (s.vanish i hi h)
    exact .of_subsingleton _

/-- An integral cohomology sphere has finitely generated integral homology. -/
theorem finite_homology (i : ℕ) : Module.Finite ℤ (H (TopCat.of Y) i) := by
  have hs := separated s (i + 1) i.succ_ne_zero
  have key (e : H (TopCat.of Y) i ≃+ ℤ) : Module.Finite ℤ (H (TopCat.of Y) i) := by
    let e' : ℤ ≃ₗ[ℤ] H (TopCat.of Y) i :=
      { e.symm with map_smul' := fun a x ↦ map_intCast_smul e.symm ℤ ℤ a x }
    exact Module.Finite.equiv e'
  rcases eq_or_ne i 0 with rfl | hi
  · have := s.connected
    have : PathConnectedSpace (TopCat.of Y) := inferInstanceAs (PathConnectedSpace Y)
    exact Module.Finite.equiv (asIso ((TopCat.of Y).singularHomology₀ε A)).toLinearEquiv.symm
  rcases eq_or_ne i n with rfl | hn
  · exact key (nonempty_homology_equiv _ i s.generator.toAddEquiv hs).some
  · have := ModuleCat.isZero_iff_subsingleton.1 (s.vanish i hi hn)
    have := subsingleton_homology (TopCat.of Y) i hs
    infer_instance

/-- **Integral cohomology spheres are integral homology spheres.** A path connected space with the
integral cohomology of an `n`-sphere, `n > 0`, and an action preserving the orientation class has
the integral homology of an `n`-sphere, and the action is trivial on homology. Finite generation of
the homology is not assumed. -/
def homologySphere : Sphere G Y n := s.sphere (finite_homology s)

end Spheres

end TopComb.IntegralCohomologySpheres
