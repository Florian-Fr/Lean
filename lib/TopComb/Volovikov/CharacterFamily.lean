module

public import TopComb.Volovikov.Borel
public import TopComb.Volovikov.Periodicity
public import TopComb.Volovikov.Kunneth

@[expose] public section

/-!
# Volovikov's theorem for a family of characters

Let `G` be an elementary abelian `p`-group and `X` a `G`-space. Suppose `φ_j : X → ℂ`
(`j ∈ ι`) are continuous functions, `φ_j` transforming by a nontrivial character `χ_j` of `G`
(real-valued if `p = 2`). If `X` is `(|ι| n - 1)`-connected, where `n = 1` for `p = 2` and `n = 2`
for odd `p`, then the `φ_j` have a common zero (`exists_common_zero`). Equivalently: there is no
`G`-map from such a space to the complement of the origin in the representation
`⊕_j ℂ_{χ_j}` (`⊕_j ℝ_{χ_j}` for `p = 2`). This is the form of Volovikov's theorem
(A. Yu. Volovikov, *On a topological generalization of the Tverberg theorem*, Math. Notes 59
(1996), 324–326) in which `S(W_r^{⊕D})` is replaced by an arbitrary character cover.

* `normCircle`, `nzSet`, `toCircleMap`, `toSignMap`: a continuous `φ : X → ℂ` that transforms by
  `φ (g • x) = ζ^{χ g} φ x` gives the open invariant set `{φ ≠ 0}` and an equivariant map from it
  to the circle (to `S⁰` if `φ` is real), `x ↦ φ x / ‖φ x‖`.
* `borel_nzSet_eq_zero`: the class `(Bχ)^* e` vanishes on the Borel construction of `{φ ≠ 0}`.
* `exists_common_zero`: the theorem. Vanishing on the Borel constructions of the cover
  `{φ_j ≠ 0}` (part B, `Volovikov/Borel.lean`) kills the product of the classes `(Bχ_j)^* e`
  pulled back to `X_G`; the product is nonzero in `H^*(BG; 𝔽_p)` (parts D1, D2,
  `Volovikov/Periodicity.lean`, `Volovikov/Kunneth.lean`), and connectivity makes the pullback
  injective in that degree (part C).
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.Volovikov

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

/-- **Volovikov's theorem for a family of characters.** Let `G` be a commutative group of
exponent `p`, `p` prime, and let `X` be a `G`-space that is `(|ι| n - 1)`-connected, where
`n = periodicityDegree p` (`1` for `p = 2`, `2` otherwise). Let `φ_j : X → ℂ`, `j ∈ ι`, be
continuous functions with `φ_j (g • x) = ζ_p^{χ_j(g)} φ_j x` for nontrivial characters
`χ_j : G → ℤ/p`, real-valued if `p = 2`. Then the `φ_j` have a common zero.

A. Yu. Volovikov, *On a topological generalization of the Tverberg theorem*, Math. Notes 59
(1996), 324–326; the proof is the cohomological index argument of that paper. -/
theorem exists_common_zero {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hconn : TopologicalSpace.IsNConnected (Fintype.card ι * periodicityDegree p - 1) X)
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x, φ j (g • x) = ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) :
    ∃ x, ∀ j, φ j x = 0 := by
  classical
  obtain ⟨x₀⟩ := hconn.nonempty
  by_contra hno
  push Not at hno
  let n := periodicityDegree p
  obtain ⟨e, he⟩ := exists_injective_singularCup p
  let m := Fintype.card ι
  let σ := (Fintype.equivFin ι).symm
  -- The open cover `{φ_j ≠ 0}` of `X`.
  let U : Fin m → SubMulAction G X := fun j ↦ nzSet (χ (σ j)) (φ (σ j)) (heq (σ j))
  have hUo : ∀ j, IsOpen (U j : Set X) := fun j ↦ isOpen_nzSet _ _ _ (hφ (σ j))
  have hcover : ∀ x : X, ∃ j, x ∈ U j := by
    intro x
    obtain ⟨i, hi⟩ := hno x
    refine ⟨(Fintype.equivFin ι) i, ?_⟩
    change φ (σ ((Fintype.equivFin ι) i)) x ≠ 0
    simpa [σ] using hi
  -- The classes `u_j = (Bχ_j)^* e`.
  let u : Fin m → (TopCat.of (classifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) n :=
    fun j ↦ TopCat.singularCohomologyMap (TopCat.ofHom (χ (σ j)).classifyingSpaceMap) n e
  have hu : ∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G (U j))) n
      (u j) = 0 := fun j ↦
    borel_nzSet_eq_zero (χ (σ j)) (φ (σ j)) (heq (σ j)) (hφ (σ j))
      (fun h2 x ↦ hreal h2 _ _) e
  have hzero := singularCohomologyMap_borelBaseProj_cupProd_eq_zero u U hUo hcover hu
  -- The product is nonzero in `H^*(BG)`.
  have hne : cupProd (TopCat.of (classifyingSpace G)) n m u ≠ 0 :=
    cupProd_classifyingSpace_ne_zero' u fun j ↦
      injective_singularCup_classifyingSpaceMap hcomm hexp (χ (σ j)) (hχ _) e he
  -- Injectivity from connectivity.
  have hpos : 1 ≤ n * m := by
    obtain ⟨j, -⟩ := hcover x₀
    have : 1 ≤ n := by
      change 1 ≤ periodicityDegree p
      unfold periodicityDegree
      split_ifs <;> omega
    have : 1 ≤ m := Fin.pos j
    nlinarith
  rw [show Fintype.card ι * periodicityDegree p = n * m from mul_comm _ _] at hconn
  have hinj : ∀ (k : ℕ) (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) k),
      k = n * m - 1 + 1 →
      TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) k x = 0 → x = 0 := by
    intro k x hk hx
    subst hk
    exact injective_borelBaseProj_singularCohomologyMap_of_isNConnected hconn (ZMod p)
      (hx.trans (map_zero _).symm)
  exact hne (hinj _ _ (by omega) hzero)

end TopComb.Volovikov
