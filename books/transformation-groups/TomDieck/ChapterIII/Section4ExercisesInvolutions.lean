module

public import TopComb.Cohomology.BorelInvolution.Complexes

/-!
# Section III.4: Exercise (4.45).6

T. tom Dieck, *Transformation Groups*, p. 209, Exercise 6 of (4.45): the localization of
`H*(BG; ℤ)`, `G = ℤ/2`, the homomorphism `η` and the isomorphism `H*_G(X; ℤ) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)`,
also with the coefficients `ℤ_(2)`.

**Setting.** The cohomology is singular cohomology, `s` is the nonzero class of `H¹(BG; 𝔽₂)` and
`t ∈ H²(BG; ℤ)` is its image under the Bockstein homomorphism of `0 → ℤ → ℤ → 𝔽₂ → 0`. We localize
at the set `S` of the powers of `t`, where the book takes the Euler classes of the complex
representations without trivial direct summand; `t` is the only nonzero element of `H²(BG; ℤ)`.
That `𝔽₂[t, t⁻¹]` is the localization of `H*(BG; ℤ)` at `S` is expressed by the three properties of
the homomorphism `H*(BG; ℤ) → 𝔽₂[t, t⁻¹]` in `TomDieck.exercise_III_4_45_6_laurent` and
`TomDieck.exercise_III_4_45_6_localization`.

The isomorphism is proved for spaces `X` with `A = ∅`. The coefficients are a ring `R` with a
reduction to `𝔽₂` (`TopComb.ResidueTwo`), for example `R = ℤ` (`TopComb.intResidueTwo`) and
`R = ℤ_(2)` (`TopComb.localizedResidueTwo`). The tensor product `H*_G(X; R) ⊗ 𝔽₂` along `η` is given
by generators and relations (`TopComb.BorelInvolution.Special`); `special i x` is `x ⊗ 1`.

**The algebra structures.** Two isomorphisms are given. The first,
`TopComb.BorelInvolution.toFixedPoints`, respects the grading modulo two; it carries the cup product
to `a b + β(a) β(b)`, where `β` is the Bockstein operation of `H*(X^G; 𝔽₂)`. The second,
`TopComb.BorelInvolution.fixedPointsEval`, is the first one followed by the bijection `1 + β`. It
carries the cup product to the cup product; it is given by evaluating the reduction modulo two of
the restriction to `X^G` at `s = 1`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BorelInvolution TopComb.CyclicCohomologyRing TopComb.ResidueTwo
open TopComb.BorelCyclicDegrees Set
open Volovikov.Periodicity (BG Cg)
open scoped LaurentPolynomial DirectSum

variable {s : Coh 2 1} (hs : s ≠ 0)

include hs in
/-- **Exercise III(4.45).6** (p. 209), the class `t`: it is the only nonzero element of
`H²(BG; ℤ)`, and `2t = 0`. -/
theorem exercise_III_4_45_6_class :
    classT intResidueTwo s ≠ 0 ∧ 2 • classT intResidueTwo s = 0 ∧
      ∀ z : Coho ℤ (BG 2) 2, z = 0 ∨ z = classT intResidueTwo s :=
  ⟨classT_ne_zero intResidueTwo hs, two_nsmul_classT intResidueTwo s,
    eq_zero_or_eq_classT intResidueTwo hs⟩

/-- **Exercise III(4.45).6** (p. 209), the homomorphism `η : H*(BG; ℤ) → 𝔽₂`: it is multiplicative,
it vanishes in odd degrees and `η(t) = 1`. -/
theorem exercise_III_4_45_6_eta :
    evR intResidueTwo hs 2 (classT intResidueTwo s) = 1 ∧
      (∀ (i : ℕ) (u : Coho ℤ (BG 2) i), ¬ Even i → evR intResidueTwo hs i u = 0) ∧
      ∀ (i j k : ℕ) (h : i + j = k) (u : Coho ℤ (BG 2) i) (v : Coho ℤ (BG 2) j),
        evR intResidueTwo hs k (cupH h u v) =
          evR intResidueTwo hs i u * evR intResidueTwo hs j v :=
  ⟨evR_classT intResidueTwo hs, fun _ u hi => evR_of_odd intResidueTwo hs hi u,
    fun _ _ _ h u v => evR_cup intResidueTwo hs h u v⟩

/-- **Exercise III(4.45).6** (p. 209), the homomorphism `H*(BG; ℤ) → 𝔽₂[t, t⁻¹]`: it is
multiplicative, it maps a class `u` of degree `i` to `η(u) t^{i/2}`, hence is zero in odd degrees,
and it maps `t` to `t`. -/
theorem exercise_III_4_45_6_laurent :
    toLaurent intResidueTwo hs (inclBase 2 (classT intResidueTwo s)) = LaurentPolynomial.T 1 ∧
      (∀ (i : ℕ) (u : Coho ℤ (BG 2) i), toLaurent intResidueTwo hs (inclBase i u) =
        evR intResidueTwo hs i u • LaurentPolynomial.T ((i / 2 : ℕ) : ℤ)) ∧
      ∀ (i j k : ℕ) (h : i + j = k) (u : Coho ℤ (BG 2) i) (v : Coho ℤ (BG 2) j),
        toLaurent intResidueTwo hs (inclBase k (cupH h u v)) =
          toLaurent intResidueTwo hs (inclBase i u) * toLaurent intResidueTwo hs (inclBase j v) :=
  ⟨toLaurent_classT intResidueTwo hs, toLaurent_incl intResidueTwo hs,
    fun _ _ _ h u v => toLaurent_cup intResidueTwo hs h u v⟩

/-- **Exercise III(4.45).6** (p. 209), `S⁻¹H*(BG; ℤ) ≅ 𝔽₂[t, t⁻¹]`: the kernel of the homomorphism
`H*(BG; ℤ) → 𝔽₂[t, t⁻¹]` consists of the classes annihilated by `t`, and every Laurent polynomial
becomes a value after multiplication by a power of `t`. -/
theorem exercise_III_4_45_6_localization :
    (∀ x : TotalBase ℤ, toLaurent intResidueTwo hs x = 0 ↔ mulT intResidueTwo s x = 0) ∧
      ∀ f : (ZMod 2)[T;T⁻¹], ∃ (k : ℕ) (x : TotalBase ℤ),
        toLaurent intResidueTwo hs x = LaurentPolynomial.T k * f :=
  ⟨toLaurent_eq_zero_iff intResidueTwo hs, exists_toLaurent_eq intResidueTwo hs⟩

section Isomorphism

variable {R : Type} [CommRing R] (π : ResidueTwo R) (X : Type) [TopologicalSpace X]
  [MulAction (Cg 2) X]

local notation "F" => (fixedSetSubMulAction (Cg 2) X)

/-- **Exercise III(4.45).6** (p. 209), the isomorphism `H*_G(X; R) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)` for `R = ℤ`
or `R = ℤ_(2)`, under the hypotheses of the localization theorem: `X` is a Hausdorff space, `X^G` is
taut in `X` and `X ∖ X^G` is of finite type. The isomorphism respects the grading modulo two, and it
carries the cup product to the product `a b + β(a) β(b)`. -/
theorem exercise_III_4_45_6_taut [T2Space X] [ContinuousConstSMul (Cg 2) X]
    (htaut : IsBorelTaut (ModuleCat.of R R) F)
    (hfin : IsFiniteSType R (powersT π s) (subMulActionCompl F)) :
    Function.Bijective (toFixedPoints π hs X) ∧
      (∀ (b i : ℕ) (x : Coho R (Base 2 X) i), ¬ Even (b + i) →
        toFixedPoints π hs X (special π hs i x) b = 0) ∧
      ∀ (i j k : ℕ) (h : i + j = k) (x : Coho R (Base 2 X) i) (y : Coho R (Base 2 X) j),
        toFixedPoints π hs X (special π hs k (cupH h x y)) =
          ordinaryCup F (toFixedPoints π hs X (special π hs i x))
              (toFixedPoints π hs X (special π hs j y)) +
            ordinaryCup F (squareTotal π F (toFixedPoints π hs X (special π hs i x)))
              (squareTotal π F (toFixedPoints π hs X (special π hs j y))) :=
  ⟨(fixedPointsEquiv π hs X htaut hfin).bijective,
    fun _ _ x hb => fixedPointsEquiv_component π hs X htaut hfin hb x,
    fun _ _ _ h x y => toFixedPoints_cup π hs X h x y⟩

/-- **Exercise III(4.45).6** (p. 209), the isomorphism as an isomorphism for the cup products, under
the hypotheses of the localization theorem: evaluation of the reduction modulo two of the
restriction to `X^G` at `s = 1` is a bijection from `H*_G(X; R) ⊗ 𝔽₂` to `H*(X^G; 𝔽₂)` which
preserves cup products. -/
theorem exercise_III_4_45_6_products_taut [T2Space X] [ContinuousConstSMul (Cg 2) X]
    (htaut : IsBorelTaut (ModuleCat.of R R) F)
    (hfin : IsFiniteSType R (powersT π s) (subMulActionCompl F)) :
    Function.Bijective (fixedPointsEval π hs X) ∧
      ∀ (i j k : ℕ) (h : i + j = k) (x : Coho R (Base 2 X) i) (y : Coho R (Base 2 X) j),
        fixedPointsEval π hs X (special π hs k (cupH h x y)) =
          ordinaryCup F (fixedPointsEval π hs X (special π hs i x))
            (fixedPointsEval π hs X (special π hs j y)) :=
  ⟨bijective_fixedPointsEval π hs X htaut hfin,
    fun _ _ _ h x y => fixedPointsEval_cup π hs X h x y⟩

variable {X} [ContinuousSMul (Cg 2) X]
  (K : GCWComplex (Cg 2) (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)

include K hd

/-- **Exercise III(4.45).6** (p. 209) for a finite dimensional `G`-complex `X`, `G = ℤ/2`, with
integral coefficients: `H*_G(X; ℤ) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)`. The first isomorphism respects the grading
modulo two, the second one preserves cup products. -/
theorem exercise_III_4_45_6 :
    (Function.Bijective (toFixedPoints intResidueTwo hs X) ∧
      ∀ (b i : ℕ) (x : Coho ℤ (Base 2 X) i), ¬ Even (b + i) →
        toFixedPoints intResidueTwo hs X (special intResidueTwo hs i x) b = 0) ∧
    Function.Bijective (fixedPointsEval intResidueTwo hs X) ∧
      ∀ (i j k : ℕ) (h : i + j = k) (x : Coho ℤ (Base 2 X) i) (y : Coho ℤ (Base 2 X) j),
        fixedPointsEval intResidueTwo hs X (special intResidueTwo hs k (cupH h x y)) =
          ordinaryCup F (fixedPointsEval intResidueTwo hs X (special intResidueTwo hs i x))
            (fixedPointsEval intResidueTwo hs X (special intResidueTwo hs j y)) := by
  have : T2Space X := t2Space_of_univ K
  obtain ⟨h1, h2⟩ := taut_and_finiteType intResidueTwo s K hd
  have h := exercise_III_4_45_6_taut hs intResidueTwo X h1 h2
  exact ⟨⟨h.1, h.2.1⟩, exercise_III_4_45_6_products_taut hs intResidueTwo X h1 h2⟩

/-- **Exercise III(4.45).6** (p. 209), the last sentence: the same with coefficients `ℤ_(2)`. -/
theorem exercise_III_4_45_6_localized :
    (Function.Bijective (toFixedPoints localizedResidueTwo hs X) ∧
      ∀ (b i : ℕ) (x : Coho (LocalizedInt 2) (Base 2 X) i), ¬ Even (b + i) →
        toFixedPoints localizedResidueTwo hs X (special localizedResidueTwo hs i x) b = 0) ∧
    Function.Bijective (fixedPointsEval localizedResidueTwo hs X) ∧
      ∀ (i j k : ℕ) (h : i + j = k) (x : Coho (LocalizedInt 2) (Base 2 X) i)
        (y : Coho (LocalizedInt 2) (Base 2 X) j),
        fixedPointsEval localizedResidueTwo hs X (special localizedResidueTwo hs k (cupH h x y)) =
          ordinaryCup F
            (fixedPointsEval localizedResidueTwo hs X (special localizedResidueTwo hs i x))
            (fixedPointsEval localizedResidueTwo hs X (special localizedResidueTwo hs j y)) := by
  have : T2Space X := t2Space_of_univ K
  obtain ⟨h1, h2⟩ := taut_and_finiteType localizedResidueTwo s K hd
  have h := exercise_III_4_45_6_taut hs localizedResidueTwo X h1 h2
  exact ⟨⟨h.1, h.2.1⟩, exercise_III_4_45_6_products_taut hs localizedResidueTwo X h1 h2⟩

end Isomorphism

end TomDieck
