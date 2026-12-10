module

public import AdmissiblePrescribable.Volovikov.Borel
public import AdmissiblePrescribable.Volovikov.Periodicity
public import AdmissiblePrescribable.Volovikov.Kunneth

@[expose] public section

/-!
# Assembly of Volovikov's theorem (part E)

The proof of `VolovikovInput` has five parts: A, characters of `H` and a cover of
`S(W_r^{⊕D})` (`Volovikov/Characters.lean`); B, vanishing on Borel constructions of covered
spaces, and C, injectivity from connectivity (`Volovikov/Borel.lean`); D1, periodicity of
`H^*(Bℤ/p; 𝔽_p)` (`Volovikov/Periodicity.lean`); D2, reduction to a cyclic factor
(`Volovikov/Kunneth.lean`); and E, the assembly in this file.

* `normCircle`, `nzSet`, `toCircleMap`, `toSignMap`: a continuous `φ : X → ℂ` that transforms by
  `φ (g • x) = ζ^{χ g} φ x` gives the open invariant set `{φ ≠ 0}` and an equivariant map from it
  to the circle (to `S⁰` if `φ` is real), `x ↦ φ x / ‖φ x‖`.
* `volovikovInput`: `VolovikovInput r D`, assembling parts A (`exists_character_cover`), B
  (vanishing on the Borel construction), C (injectivity from connectivity), D1
  (`exists_injective_singularCup`) and D2 (`injective_singularCup_classifyingSpaceMap`).
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace AdmissiblePrescribable.Volovikov

/-- The point `z / ‖z‖` of the unit circle, for `z ≠ 0`. -/
def normCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz)]⟩

@[simp]
theorem coe_normCircle (z : ℂ) (hz : z ≠ 0) : (normCircle z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem norm_ζ_pow {p : ℕ} [NeZero p] (a : ZMod p) : ‖ζ p ^ a.val‖ = 1 := by
  rw [ζ_pow_val, ZMod.stdAddChar_apply, Circle.norm_coe]

section Equivariant

variable {p : ℕ} [NeZero p] {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  (χ : G →* Multiplicative (ZMod p)) (φ : X → ℂ)
  (heq : ∀ (g : G) (x : X), φ (g • x) = ζ p ^ (Multiplicative.toAdd (χ g)).val * φ x)

/-- The invariant set `{φ ≠ 0}`. -/
def nzSet : SubMulAction G X where
  carrier := {x | φ x ≠ 0}
  smul_mem' g x hx := by
    change φ (g • x) ≠ 0
    rw [heq]
    exact mul_ne_zero (fun h0 ↦ by simpa [h0] using norm_ζ_pow (Multiplicative.toAdd (χ g))) hx

omit [TopologicalSpace X] in
theorem mem_nzSet {x : X} : x ∈ nzSet χ φ heq ↔ φ x ≠ 0 := Iff.rfl

theorem isOpen_nzSet (hφ : Continuous φ) : IsOpen (nzSet χ φ heq : Set X) :=
  isOpen_ne_fun hφ continuous_const

/-- The equivariant map `x ↦ φ x / ‖φ x‖` from `{φ ≠ 0}` to the circle. -/
def toCircleMap (hφ : Continuous φ) : C(nzSet χ φ heq, Circle) where
  toFun y := normCircle (φ y) y.2
  continuous_toFun := by
    have h1 : Continuous fun y : nzSet χ φ heq ↦ φ y := hφ.comp continuous_subtype_val
    refine Continuous.subtype_mk (h1.div (Complex.continuous_ofReal.comp h1.norm) ?_) _
    intro y
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr y.2)

theorem toCircleMap_smul (hφ : Continuous φ) (g : G) (y : nzSet χ φ heq) :
    toCircleMap χ φ heq hφ (g • y) = χ g • toCircleMap χ φ heq hφ y := by
  apply Circle.ext
  rw [coe_circle_smul]
  change φ (g • (y : X)) / (‖φ (g • (y : X))‖ : ℂ) = _ * (φ y / (‖φ y‖ : ℂ))
  rw [heq, norm_mul, norm_ζ_pow, one_mul, mul_div_assoc]

end Equivariant

section Sign

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  (χ : G →* Multiplicative (ZMod 2)) (φ : X → ℂ)
  (heq : ∀ (g : G) (x : X), φ (g • x) = ζ 2 ^ (Multiplicative.toAdd (χ g)).val * φ x)

theorem normCircle_mem_signSpace {z : ℂ} (hz : z ≠ 0) (him : z.im = 0) :
    normCircle z hz ∈ signSpace := by
  rw [mem_signSpace]
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hre : z.re ≠ 0 := fun h0 ↦ hz (by rw [hzr, h0, Complex.ofReal_zero])
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · right
    apply Circle.ext
    rw [coe_normCircle, hzr, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hlt,
      Complex.ofReal_neg, div_neg, div_self (Complex.ofReal_ne_zero.mpr hre)]
    rfl
  · left
    apply Circle.ext
    rw [coe_normCircle, hzr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgt,
      div_self (Complex.ofReal_ne_zero.mpr hre)]
    rfl

/-- The equivariant map `x ↦ φ x / ‖φ x‖ ∈ S⁰` from `{φ ≠ 0}`, for real `φ`. -/
def toSignMap (hφ : Continuous φ) (him : ∀ x, (φ x).im = 0) : C(nzSet χ φ heq, signSpace) where
  toFun y := ⟨toCircleMap χ φ heq hφ y, normCircle_mem_signSpace y.2 (him y)⟩
  continuous_toFun := (toCircleMap χ φ heq hφ).continuous.subtype_mk _

theorem toSignMap_smul (hφ : Continuous φ) (him : ∀ x, (φ x).im = 0) (g : G)
    (y : nzSet χ φ heq) :
    toSignMap χ φ heq hφ him (g • y) = χ g • toSignMap χ φ heq hφ him y :=
  Subtype.ext (toCircleMap_smul χ φ heq hφ g y)

end Sign

/-- **Local vanishing.** For `φ` transforming by `χ` (real if `p = 2`), the pullback of
`(Bχ)^* e` to the Borel construction of `{φ ≠ 0}` vanishes, for every class `e` of degree
`periodicityDegree p`. -/
theorem borel_nzSet_eq_zero {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace X]
    [MulAction G X] (χ : G →* Multiplicative (ZMod p)) (φ : X → ℂ)
    (heq : ∀ (g : G) (x : X), φ (g • x) = ζ p ^ (Multiplicative.toAdd (χ g)).val * φ x)
    (hφ : Continuous φ) (hreal : p = 2 → ∀ x, (φ x).im = 0)
    (e : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) (periodicityDegree p)) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G (nzSet χ φ heq)))
      (periodicityDegree p)
      (TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) (periodicityDegree p) e)
      = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact singularCohomologyMap_borelBaseProj_classifyingSpaceMap_signSpace_eq_zero
      χ (toSignMap χ φ heq hφ (hreal rfl)) (toSignMap_smul χ φ heq hφ (hreal rfl))
      (by decide) e
  · exact singularCohomologyMap_borelBaseProj_classifyingSpaceMap_circle_eq_zero
      χ (toCircleMap χ φ heq hφ) (toCircleMap_smul χ φ heq hφ)
      (by simp [periodicityDegree, hp2]) e

/-- **Volovikov's theorem** (`VolovikovInput r D`) for every `r` and `D`. -/
theorem volovikovInput (r D : ℕ) : VolovikovInput r D := by
  classical
  intro p hp H hcomm hpow hfix X _ _ _ hconn g hgc hgS hgeq
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀⟩ := hconn.nonempty
  obtain ⟨ι, _, χ, φ, hχ, hcard, hφc, hcov, hφeq, hreal⟩ :=
    exists_character_cover hp hcomm hpow hfix
  let n := periodicityDegree p
  obtain ⟨e, he⟩ := exists_injective_singularCup p
  let m := Fintype.card ι
  let σ := (Fintype.equivFin ι).symm
  -- The transformed coefficients `φ_j ∘ g` and the open cover of `X`.
  let ψ : Fin m → X → ℂ := fun j x ↦ φ (σ j) (g x)
  have hψc : ∀ j, Continuous (ψ j) := fun j ↦ (hφc (σ j)).comp hgc
  have hψeq : ∀ j (h : H) (x : X),
      ψ j (h • x) = ζ p ^ (Multiplicative.toAdd (χ (σ j) h)).val * ψ j x := by
    intro j h x
    simp only [ψ]
    rw [hgeq, hφeq]
  let U : Fin m → SubMulAction H X := fun j ↦ nzSet (χ (σ j)) (ψ j) (hψeq j)
  have hUo : ∀ j, IsOpen (U j : Set X) := fun j ↦ isOpen_nzSet _ _ _ (hψc j)
  have hcover : ∀ x : X, ∃ j, x ∈ U j := by
    intro x
    obtain ⟨i, hi⟩ := hcov (g x) (hgS x)
    refine ⟨(Fintype.equivFin ι) i, ?_⟩
    change φ (σ ((Fintype.equivFin ι) i)) (g x) ≠ 0
    simpa [σ] using hi
  -- The classes `u_j = (Bχ_j)^* e`.
  let u : Fin m → (TopCat.of (classifyingSpace H)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) n :=
    fun j ↦ TopCat.singularCohomologyMap (TopCat.ofHom (χ (σ j)).classifyingSpaceMap) n e
  have hu : ∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj H (U j))) n
      (u j) = 0 := fun j ↦
    borel_nzSet_eq_zero (χ (σ j)) (ψ j) (hψeq j) (hψc j) (fun h2 x ↦ hreal h2 _ _) e
  have hzero := singularCohomologyMap_borelBaseProj_cupProd_eq_zero u U hUo hcover hu
  -- The product is nonzero in `H^*(BH)`.
  have hne : cupProd (TopCat.of (classifyingSpace H)) n m u ≠ 0 :=
    cupProd_classifyingSpace_ne_zero' u fun j ↦
      injective_singularCup_classifyingSpaceMap (fun a b ↦ Subtype.ext (hcomm a a.2 b b.2))
        (fun a ↦ Subtype.ext (by simpa using hpow a a.2)) (χ (σ j)) (hχ _) e he
  -- Injectivity from connectivity.
  have hpos : 1 ≤ n * m := by
    obtain ⟨j, -⟩ := hcover x₀
    have : 1 ≤ n := by
      change 1 ≤ periodicityDegree p
      unfold periodicityDegree
      split_ifs <;> omega
    have : 1 ≤ m := Fin.pos j
    nlinarith
  have hdeg : n * m = (r - 1) * D := by
    rw [← hcard]
    exact mul_comm _ _
  rw [← hdeg] at hconn
  have hinj : ∀ (k : ℕ) (x : (TopCat.of (classifyingSpace H)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) k),
      k = n * m - 1 + 1 →
      TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj H X)) k x = 0 → x = 0 := by
    intro k x hk hx
    subst hk
    exact injective_borelBaseProj_singularCohomologyMap_of_isNConnected hconn (ZMod p)
      (hx.trans (map_zero _).symm)
  exact hne (hinj _ _ (by omega) hzero)

end AdmissiblePrescribable.Volovikov
