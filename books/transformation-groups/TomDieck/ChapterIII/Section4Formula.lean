module

public import TopComb.Cohomology.BorelFormulaDimension
public import TopComb.Cohomology.BorelFormulaRestriction
public import TopComb.Cohomology.BorelFormulaSubtori

/-!
# Chapter III, Section 4. Linear forms, localization and Borel's formula

We use Čech cohomology for the fixed sphere dimensions and the geometric
torus formula. The finite-prime character products and localization use singular
cohomology. The algebraic argument applies to the polynomial and polynomial–exterior
models. Its application to a general finite-prime action requires a polynomial
projection on cohomology and the principal Euler ideal hypotheses stated below.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BorelFormula TopComb.ElementaryLocalization
open AlgebraicTopology MulAction
open scoped Classical

section Dimensions

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X]

/-- **Definition (4.35)** (p. 205). The dimension `n(H)` of the mod-`p` Čech fixed
sphere, including dimension `-1` for the empty set. -/
abbrev definition_III_4_35_dimension (p : ℕ) (X : Type) [TopologicalSpace X] [MulAction G X]
    (H : Subgroup G) : ℤ := fixedDimension p X H

/-- **Standing assumptions (4.35)** in the Čech setting. Smith theory gives
a fixed sphere or the empty set for every subgroup. The dimension is decreasing. -/
theorem fixed_dimensions_III_4_35 [Finite G] [T2Space X] [ParacompactSpace X]
    [ContinuousConstSMul G X] (hG : IsPGroup p G) (hX : Cech.Finitistic X)
    {n : ℕ} (hS : Cech.IsModCohomologySphere p X n) :
    Antitone (definition_III_4_35_dimension (G := G) p X) ∧
    ∀ H : Subgroup G,
      (IsEmpty (fixedPoints H X) ∧ definition_III_4_35_dimension p X H = -1 ∧ (p ≠ 2 → Odd n)) ∨
      ∃ d ≤ n, Cech.IsModCohomologySphere p (fixedPoints H X) d ∧
        definition_III_4_35_dimension p X H = d ∧ (p ≠ 2 → Even (n - d)) :=
  ⟨fixedDimension_antitone hG hX hS, fixedDimension_spec hG hX hS⟩

variable {σ : Type*} [Fintype σ] (b : G ≃* Multiplicative (σ → ZMod p))

/-- The defining linear form `s_H` for an index-`p` subgroup has zero set `H`. -/
theorem linear_III_4_35 (H : Hyperplane p G) (g : G) :
    MvPolynomial.eval (Multiplicative.toAdd (b g)) ((hyperplaneForms b).s H) = 0 ↔ g ∈ H.val :=
  hyperplane_zeros b H g

/-- **Denominators in (4.36)**. The same character expression, evaluated in
the polynomial ring and in singular cohomology, passes the same localization test. -/
theorem denominators_III_4_36 {z : MvPolynomial σ (ZMod p)} {a : BorelClass G (ZMod p)}
    (h : CharacterProduct b z a) (H : Hyperplane p G) :
    (z ∈ (hyperplaneForms b).global ↔ a ∈ denominators p ⊤) ∧
    (z ∈ (hyperplaneForms b).away H ↔ a ∈ denominators p H.val) :=
  ⟨h.mem_global_iff, h.mem_away_iff H⟩

end Dimensions

section Algebra

variable {ι σ K : Type*} [Field K]

/-- **Display (4.37)** (p. 206) in the polynomial–exterior model. The
polynomial part is the projection onto exterior degree zero. -/
theorem display_III_4_37 {M : Type*} [AddCommGroup M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (e : ExteriorAlgebra (MvPolynomial σ K) M) :
    ∃ (z : MvPolynomial σ K) (a : ExteriorAlgebra (MvPolynomial σ K) M),
      e = algebraMap (MvPolynomial σ K) _ z + a ∧ IsNilpotent a :=
  ⟨ExteriorAlgebra.algebraMapInv e, _, (add_sub_cancel _ _).symm, exterior_nilpotent e⟩

variable {E : Type*} [Ring E] [Algebra (MvPolynomial σ K) E]
  (L : Forms ι σ K) (π : Projection (MvPolynomial σ K) E)

/-- **Lemma (4.38)** (p. 206), starting with vanishing of the localized
Euler quotient. The factorization has finite support, also for tori. -/
theorem lemma_III_4_38 (e : E)
    (h : Subsingleton (LocalizedModule L.global (Cokernel (MvPolynomial σ K) e))) :
    π.part e ∈ L.global ∧ ∃! m : ι →₀ ℕ, Associated (π.part e) (L.product m) := by
  have hz := (global_vanishing_iff L π e).mp h
  obtain ⟨m, hm⟩ := (L.mem_global_iff _).mp hz
  exact ⟨hz, m, hm, fun _ hn => L.distinct_multiplicities (hn.symm.trans hm)⟩

/-- **Lemma (4.39)** (p. 206) for the Euler quotient as a module over the
polynomial ring, also when the exterior part is noncommutative. -/
theorem lemma_III_4_39 (i : ι) (e : E) :
    Subsingleton (LocalizedModule (L.away i) (Cokernel (MvPolynomial σ K) e)) ↔
      π.part e ∈ L.away i :=
  away_vanishing_iff L π i e

/-- **Theorem (4.40)** (p. 206), the algebraic step from localized Euler
quotients to multiplicities, support and the dimension formula. -/
theorem theorem_III_4_40_algebra {e : E} {u : ι → E} (c : Comparison L e u)
    {w n r : ℤ} {d : ι → ℤ} (hw : 0 < w) (hn : n - r = w * (π.part e).totalDegree)
    (hd : ∀ i, d i - r = w * (π.part (u i)).totalDegree) :
    ∃ m : ι →₀ ℕ, Associated (π.part e) (L.product m) ∧
      (∀ i, d i - r = w * m i) ∧
      (∀ i, r < d i ↔ ∃ j ∈ m.support, Ideal.span {L.s i} = Ideal.span {L.s j}) ∧
      n - r = ∑ i ∈ m.support, (d i - r) :=
  c.formula π hw hn hd

end Algebra

section Finite

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] {σ : Type*} [Fintype σ]
  {b : G ≃* Multiplicative (σ → ZMod p)} (π : PolynomialPart b)
  {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] (hX : Cech.Finitistic X)
  {e : BorelClass G (ZMod p)} {u : Hyperplane p G → BorelClass G (ZMod p)}

local notation "F" => ModuleCat.of (ZMod p) (ZMod p)
local notation "Z" => fixedSetSubMulAction G X

include hX in
/-- **Theorem (4.40)**, no stationary points. Given the polynomial projection
and Gysin kernels on `X` and its hyperplane fixed spaces, localization gives the
factorization and the sum of the Euler degrees `n+1 = ∑ (n(H)+1)`. -/
theorem theorem_III_4_40_gysin (hfree : fixedPoints G X = ∅) (he : GysinKernel X e)
    (htaut : ∀ H : Hyperplane p G, IsBorelTaut F (fixed H.val X))
    (hu : ∀ H, GysinKernel (fixed H.val X) (u H)) :
    DimensionFormula π e u :=
  formula_of_gysin π hX hfree he htaut hu

include hX in
/-- **Theorem (4.40)**, a fixed class `z` in degree `r`. The Euler input is
that the ideals of multiples of `z` extending over `X` and `X^H` are principal.
The comparison uses actual singular Borel localization. -/
theorem theorem_III_4_40_restriction {r : ℕ} (z : borelCohomology G Z F (ZMod p) F r)
    (ht : IsBorelTaut F Z) (htH : ∀ H : Hyperplane p G, IsBorelTaut F (fixed H.val X))
    (htG : ∀ H : Hyperplane p G, IsBorelTaut F (fixedSetSubMulAction G (fixed H.val X)))
    (he : EulerImage (Volovikov.subMulActionIncl Z) z e)
    (hu : ∀ H, EulerImage (fixedInclusion X H.val) z (u H)) :
    DimensionFormula π e u :=
  formula_of_restriction π hX z ht htH htG he hu

/-- The numerical statement of (4.40)(ii) for integer dimensions, once
the Euler degrees have been identified with the dimension drops. -/
theorem theorem_III_4_40_sum [Fintype (Hyperplane p G)] (h : DimensionFormula π e u)
    {n r : ℤ} {d : Hyperplane p G → ℤ} (hn : n - r = e.1) (hd : ∀ H, d H - r = (u H).1) :
    n - r = ∑ H, (d H - r) :=
  h.integer hn hd

end Finite

section Torus

variable {k n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
  (hfin : (Set.range fun z : X => stabilizer (Fin k → Circle) z).Finite)
  (hfree : fixedPoints (Fin k → Circle) X = ∅) (hS : Cech.IsRatCohomologySphere X n)

include hfin hfree hS

/-- **Theorem (4.40)** for tori without stationary points in rational Čech
cohomology. The polynomial records fixed dimensions via its character factors. -/
theorem theorem_III_4_40_torus [ParacompactSpace X] (hX : Cech.TorusFinitistic k X) :
    ∃ m : Subtorus k →₀ ℕ, (∀ H, ShiftedSphere (fixedPoints H.val X) (2 * m H)) ∧
      (∀ H, (fixedPoints H.val X).Nonempty ↔ (torusForms k).s H ∣ (torusForms k).product m) ∧
      n + 1 = ∑ H ∈ m.support, 2 * m H ∧
      n + 1 = 2 * ((torusForms k).product m).totalDegree :=
  torus_formula hX hfin hfree hS

/-- For compact spheres the same multiplicities compute the shifted
dimensions for images of all continuous torus homomorphisms. -/
theorem theorem_III_4_40_subtori [CompactSpace X] :
    ∃ m : Subtorus k →₀ ℕ, n + 1 = ∑ H ∈ m.support, 2 * m H ∧
      ∀ (l : ℕ) (ρ : (Fin l → Circle) →* (Fin k → Circle)), Continuous ρ →
        ShiftedSphere (fixedPoints ρ.range X)
          (∑ H ∈ m.support with ρ.range ≤ H.val, 2 * m H) :=
  torus_formula_subtori hfin hfree hS

end Torus

end TomDieck
