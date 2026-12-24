module

public import TopComb.InvolutionPairs.Subcomplexes
public import TopComb.FixedPointSpheres.FreeParity
public import TopComb.Cohomology.BorelEulerCone
public import TopComb.BorelPairDimensions.FixedPairs

/-!
# Chapter III, Section 4: pairs of spaces, spheres and the Leray–Serre spectral sequence

T. tom Dieck, *Transformation Groups*, III.4, pp. 199–209.

**Exercise (4.45), 6** (p. 209) for a pair `(X, A)`, `G = ℤ/2`. As in
`TomDieck.exercise_III_4_45_6`, the cohomology is singular, `s` is the nonzero class of
`H¹(BG; 𝔽₂)`, `t ∈ H²(BG; R)` is its Bockstein class, and the coefficients are a ring `R` with a
reduction to `𝔽₂` (`TopComb.ResidueTwo`), for example `R = ℤ` (`TopComb.intResidueTwo`) and
`R = ℤ_(2)` (`TopComb.localizedResidueTwo`). The tensor product `H*_G(X, A; R) ⊗ 𝔽₂` along `η` is
given by generators and relations (`TopComb.InvolutionPairs.SpecialPair`), and `specialPair i x` is
`x ⊗ 1`. As for `A = ∅` there are two isomorphisms to `H*(X^G, A^G; 𝔽₂)`:
`TopComb.InvolutionPairs.toFixedPair` respects the grading modulo two, and
`TopComb.InvolutionPairs.fixedPairEval`, the first one followed by the bijection `1 + β` with the
Bockstein operation `β`, respects the products.

* `exercise_III_4_45_6_pair_taut`: under the hypotheses of the localization theorem;
* `exercise_III_4_45_6_pair_products`: the products;
* `exercise_III_4_45_6_pair`, `exercise_III_4_45_6_pair_localized`: for a finite dimensional
  `G`-complex and a subcomplex, with coefficients `ℤ` and `ℤ_(2)`.

**(4.23)–(4.29)** (pp. 202–204) for finite dimensional `G`-complexes, `G = ℤ/p`, and singular
cohomology with coefficients in `𝔽_p`. Only `X` (and `Y`) is assumed to be a cohomology sphere;
that the fixed point set is empty or a cohomology sphere is part of the statements. The number of
cells is arbitrary. In the displays the dimension `r` of the fixed sphere enters through a nonzero
class `u` of `H̃ʳ(X^G)`, which is also the orientation of `X^G`.

* `theorem_III_4_23_complex`: the fixed point set;
* `proposition_III_4_24_complex`, `display_III_4_25_complex` (with (4.26)),
  `display_III_4_28_complex` (with (4.27)), `display_III_4_29_complex`;
* `lemma_III_4_26_complex_free`, `display_III_4_29_complex_free`: the case `r = -1`.

**(4.16)** (pp. 199–200) for a pair `(X, A)`, `G = ℤ/p`, and singular cohomology with coefficients
in `𝔽_p`: the inequality (i) and the equivalence of (ii)–(v), where (v) refers to the Leray–Serre
spectral sequence `TopComb.borelTower A (ZMod p)` of `(X_G, A_G) → BG` for the filtration of `BG`
by skeleta. The hypothesis is the localization theorem for `X` and for `A`; it holds for finite
dimensional `G`-complexes and subcomplexes.

* `proposition_III_4_16_pair`: under the hypotheses of the localization theorem;
* `proposition_III_4_16_pair_taut`, `proposition_III_4_16_pair_complex`: sufficient conditions.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TomDieck

/-! ### Exercise (4.45), 6, for pairs -/

section Involutions

open TopComb TopComb.BorelInvolution TopComb.CyclicCohomologyRing TopComb.ResidueTwo
open TopComb.BorelCyclicDegrees TopComb.InvolutionPairs
open TopComb.CyclicPairs (fixedPart ordinaryProduct)
open Volovikov.Periodicity (Cg)

variable {s : Coh 2 1} (hs : s ≠ 0) {R : Type} [CommRing R] (π : ResidueTwo R) {X : Type}
  [TopologicalSpace X] [MulAction (Cg 2) X]

/-- **Exercise III(4.45).6** (p. 209) for a pair, `H*_G(X, A; R) ⊗ 𝔽₂ ≅ H*(X^G, A^G; 𝔽₂)` under the
hypotheses of the localization theorem: `X` is a Hausdorff space, `X^G` and `A^G` are taut in `X`
and `A`, and `X ∖ X^G` is of finite type. The first isomorphism respects the grading modulo two. -/
theorem exercise_III_4_45_6_pair_taut [T2Space X] [ContinuousConstSMul (Cg 2) X]
    (A : SubMulAction (Cg 2) X)
    (hX : IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) X))
    (hA : IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) A))
    (hfin : IsFiniteSType R (powersT π s) (subMulActionCompl (fixedSetSubMulAction (Cg 2) X))) :
    (Function.Bijective (toFixedPair π hs A) ∧
      ∀ (b i : ℕ) (x : BorelRel R A i), ¬ Even (b + i) →
        toFixedPair π hs A (specialPair π hs A i x) b = 0) ∧
    Function.Bijective (fixedPairEval π hs A) :=
  have h := relative_of_taut π s A hX hA hfin
  ⟨⟨(fixedPairEquiv π hs A h).bijective, fun _ _ x hb ↦ toFixedPair_component π hs A hb x⟩,
    bijective_fixedPairEval π hs A h⟩

/-- **Exercise III(4.45).6** (p. 209) for a pair, the products: the second homomorphism
`H*_G(X, A; R) ⊗ 𝔽₂ → H*(X^G, A^G; 𝔽₂)` carries the product with a class of `H*_G(X; R)` to the
product with its image in `H*(X^G; 𝔽₂)`, it is compatible with the maps from relative to absolute
cohomology, and it preserves the cup product of two relative classes. -/
theorem exercise_III_4_45_6_pair_products [ContinuousConstSMul (Cg 2) X]
    (A : SubMulAction (Cg 2) X) :
    (∀ (i j k : ℕ) (h : i + j = k) (u : Coho R (Base 2 X) i) (x : BorelRel R A j),
      fixedPairEval π hs A (specialPair π hs A k (PairCohomology.cup (P := borelPair A) h u x)) =
        ordinaryProduct 2 (fixedPart 2 A) (fixedPointsEval π hs X (special π hs i u))
          (fixedPairEval π hs A (specialPair π hs A j x))) ∧
    (∀ (i : ℕ) (x : BorelRel R A i),
      PairCohomology.forget (ZMod 2) (CyclicPairs.fixedTopPair 2 A)
          (fixedPairEval π hs A (specialPair π hs A i x)) =
        fixedPointsEval π hs X (special π hs i
          (PairLocalization.forget (ModuleCat.of R R) (borelPair A) i x))) ∧
    ∀ (i j k : ℕ) (h : i + j = k) (x : BorelRel R A i) (y : BorelRel R A j),
      fixedPairEval π hs A (specialPair π hs A k (PairCohomology.cup (P := borelPair A) h
          (PairLocalization.forget (ModuleCat.of R R) (borelPair A) i x) y)) =
        ordinaryProduct 2 (fixedPart 2 A)
          (PairCohomology.forget (ZMod 2) (CyclicPairs.fixedTopPair 2 A)
            (fixedPairEval π hs A (specialPair π hs A i x)))
          (fixedPairEval π hs A (specialPair π hs A j y)) :=
  ⟨fun _ _ _ h u x ↦ fixedPairEval_cup π hs A h u x, forget_fixedPairEval π hs A,
    fun _ _ _ h x y ↦ (fixedPairEval_cup π hs A h _ y).trans
      (congrArg (fun a ↦ ordinaryProduct 2 (fixedPart 2 A) a
        (fixedPairEval π hs A (specialPair π hs A _ y))) (forget_fixedPairEval π hs A _ x).symm)⟩

variable [ContinuousSMul (Cg 2) X] (K : GCWComplex (Cg 2) (univ : Set X)) {d : ℕ}
  (hd : K.skeletonLT d = univ) (A : SubMulAction (Cg 2) X) (hA : K.IsSubcomplex (A : Set X) ∅)

include K hd hA

/-- **Exercise III(4.45).6** (p. 209) for a finite dimensional `G`-complex `X`, `G = ℤ/2`, a
subcomplex `A` and integral coefficients: `H*_G(X, A; ℤ) ⊗ 𝔽₂ ≅ H*(X^G, A^G; 𝔽₂)`. The first
isomorphism respects the grading modulo two; the second one respects the products by
`TomDieck.exercise_III_4_45_6_pair_products`. -/
theorem exercise_III_4_45_6_pair :
    (Function.Bijective (toFixedPair intResidueTwo hs A) ∧
      ∀ (b i : ℕ) (x : BorelRel ℤ A i), ¬ Even (b + i) →
        toFixedPair intResidueTwo hs A (specialPair intResidueTwo hs A i x) b = 0) ∧
    Function.Bijective (fixedPairEval intResidueTwo hs A) :=
  have h := relative_subcomplex intResidueTwo s K hd A hA
  ⟨⟨(fixedPairEquiv _ hs A h).bijective, fun _ _ x hb ↦ toFixedPair_component _ hs A hb x⟩,
    bijective_fixedPairEval _ hs A h⟩

/-- **Exercise III(4.45).6** (p. 209), the last sentence, for a pair: the same with coefficients
`ℤ_(2)`. -/
theorem exercise_III_4_45_6_pair_localized :
    (Function.Bijective (toFixedPair localizedResidueTwo hs A) ∧
      ∀ (b i : ℕ) (x : BorelRel (LocalizedInt 2) A i), ¬ Even (b + i) →
        toFixedPair localizedResidueTwo hs A (specialPair localizedResidueTwo hs A i x) b = 0) ∧
    Function.Bijective (fixedPairEval localizedResidueTwo hs A) :=
  have h := relative_subcomplex localizedResidueTwo s K hd A hA
  ⟨⟨(fixedPairEquiv _ hs A h).bijective, fun _ _ x hb ↦ toFixedPair_component _ hs A hb x⟩,
    bijective_fixedPairEval _ hs A h⟩

end Involutions

/-! ### Cohomology spheres -/

section Spheres

open TopComb TopComb.BorelEuler
open TopComb.BorelCyclicDegrees (ordinaryPull onFixed)
open Volovikov.Periodicity (Cg)

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Cg p) X] [MulAction (Cg p) Y] [ContinuousSMul (Cg p) X] [ContinuousSMul (Cg p) Y]
  (K : GCWComplex (Cg p) (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)
  (L : GCWComplex (Cg p) (univ : Set Y)) {e : ℕ} (he : L.skeletonLT e = univ)
  {n r : ℕ} (hX : IsSphere p X n) (hY : IsSphere p Y n)

include K hd hX

/-- **Theorem (4.23)** (p. 202) for a finite dimensional `G`-complex `X`, `G = ℤ/p`, in singular
cohomology: if `X` is an `𝔽_p`-cohomology sphere of dimension `n`, then `X^G` is empty or an
`𝔽_p`-cohomology sphere of a dimension `r ≤ n`; for `p ≠ 2` the number `n - r` is even, where
`r = -1` if `X^G` is empty. -/
theorem theorem_III_4_23_complex :
    (IsEmpty (Fixed p X) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsSphere p (Fixed p X) r ∧ (p ≠ 2 → Even (n - r)) :=
  (isEmpty_or_sphereAction_complex K hd hX).imp
    (fun hF ↦ ⟨hF, odd_of_isEmpty_complex K hd hX hF⟩)
    fun ⟨r, hr, h, hp⟩ ↦ ⟨r, hr, h.fixed, hp⟩

/-- **Proposition (4.24)** (p. 203) for a finite dimensional `G`-complex: if `H̃ⁿ(X^G)` is not zero,
the inclusion `X^G ⊆ X` induces isomorphisms of the cohomology groups in all degrees. -/
theorem proposition_III_4_24_complex {u : Reduced p (Fixed p X) n} (hu : u ≠ 0) (i : ℕ) :
    Function.Bijective (ordinaryPull p (inclusion p X) i) :=
  have := t2Space_of_complex K
  (sphereAction_complex K hd hX hu).bijective_inclusion i

/-- **Display (4.25) and Lemma (4.26)** (p. 203) for a finite dimensional `G`-complex: the Thom
class of `X` restricts to the product of the Euler class `e(X, X^G) ∈ H^{n-r}(BG)` with the Thom
class of `X^G`, and the Euler class is not zero. -/
theorem display_III_4_25_complex {x : Reduced p X n} (hx : x ≠ 0) {u : Reduced p (Fixed p X) r}
    (hu : u ≠ 0) : ∃ (_ : T2Space X) (h : SphereAction p X n r),
      reducedBorelPull p (inclusion p X) n (h.thom x) =
        external p (fixed_trivial p X) (Nat.sub_add_cancel h.le) (euler h x hu) u ∧
      euler h x hu ≠ 0 :=
  have := t2Space_of_complex K
  ⟨this, sphereAction_complex K hd hX hu, euler_spec _ x hu, euler_ne_zero _ hx hu⟩

include L he hY

/-- **Displays (4.27) and (4.28)** (p. 203) for finite dimensional `G`-complexes: the degrees `d(f)`
and `d(f^G)` of a `G`-map `f : X → Y` are defined by `f^* y = d(f) x` and `(f^G)^* v = d(f^G) u`,
and `d(f^G) e(Y, Y^G) = d(f) e(X, X^G)`. -/
theorem display_III_4_28_complex {x : Reduced p X n} (hx : x ≠ 0) (y : Reduced p Y n)
    {u : Reduced p (Fixed p X) r} (hu : u ≠ 0) {v : Reduced p (Fixed p Y) r} (hv : v ≠ 0)
    (f : EquivariantMap (Cg p) X Y) :
    ∃ (_ : T2Space X) (_ : T2Space Y) (h : SphereAction p X n r) (h' : SphereAction p Y n r),
      reducedPull p f n y = degree p h.sphere hx y f • x ∧
      reducedPull p (onFixed p f) r v = degree p h.fixed hu v (onFixed p f) • u ∧
      degree p h.fixed hu v (onFixed p f) • euler h' y hv =
        degree p h.sphere hx y f • euler h x hu :=
  have := t2Space_of_complex K
  have := t2Space_of_complex L
  have h := sphereAction_complex K hd hX hu
  have h' := sphereAction_complex L he hY hv
  ⟨‹_›, ‹_›, h, h', degree_spec p h.sphere hx y f, degree_spec p h.fixed hu v (onFixed p f),
    degree_formula h h' hx hu hv f⟩

/-- **Display (4.29)** (p. 204) for finite dimensional `G`-complexes: `d(f^G) ≠ 0` if and only if
`d(f) ≠ 0`. In terms of the induced maps: `(f^G)^*` is not zero on `H̃ʳ(Y^G)` if and only if `f^*`
is not zero on `H̃ⁿ(Y)`. -/
theorem display_III_4_29_complex {y : Reduced p Y n} (hy : y ≠ 0)
    {u : Reduced p (Fixed p X) r} (hu : u ≠ 0) {v : Reduced p (Fixed p Y) r} (hv : v ≠ 0)
    (f : EquivariantMap (Cg p) X Y) :
    reducedPull p (onFixed p f) r v ≠ 0 ↔ reducedPull p f n y ≠ 0 := by
  have := t2Space_of_complex K
  have := t2Space_of_complex L
  have h := sphereAction_complex K hd hX hu
  have h' := sphereAction_complex L he hY hv
  obtain ⟨x, hx⟩ := hX.exists_orientation
  rw [degree_spec p h.sphere hx y f, degree_spec p h.fixed hu v (onFixed p f), smul_ne_zero_iff,
    smul_ne_zero_iff, and_iff_left hu, and_iff_left hx]
  exact degree_ne_zero_iff h h' hx hy hu hv f

omit K hd L he hY in
include K hd in
/-- **Displays (4.25) and (4.26)** (p. 203) for `r = -1`: for a finite dimensional `G`-complex `X`
without fixed points the class of `Hⁿ⁺¹(BG)` attached to the orientation `x` is not zero, and its
image in `Hⁿ⁺¹_G(X)` is zero. -/
theorem lemma_III_4_26_complex_free (hF : IsEmpty (Fixed p X)) {x : Reduced p X n} (hx : x ≠ 0) :
    freeEuler hX x ≠ 0 ∧ baseClass p X (n + 1) (freeEuler hX x) = 0 :=
  have ⟨_, ht⟩ := exists_class_two_ne_zero p
  ⟨freeEuler_ne_zero hX hx ht (finiteType_complex_of_isEmpty K hd hF ht), baseClass_freeEuler hX x⟩

omit K hd in
/-- **Display (4.29)** (p. 204) for `r = -1`: if the finite dimensional `G`-complex `Y` has no fixed
points, every `G`-map `X → Y` of cohomology spheres of the same dimension has a nonzero degree. -/
theorem display_III_4_29_complex_free (hF : IsEmpty (Fixed p Y)) {x : Reduced p X n} (hx : x ≠ 0)
    {y : Reduced p Y n} (hy : y ≠ 0) (f : EquivariantMap (Cg p) X Y) :
    degree p hX hx y f ≠ 0 :=
  have ⟨_, ht⟩ := exists_class_two_ne_zero p
  degree_ne_zero_free hX hY ht (finiteType_complex_of_isEmpty L he hF ht) hx hy f

end Spheres

/-! ### Proposition (4.16) for pairs -/

section Betti

open TauCeti TopComb TopComb.BorelCyclicDegrees TopComb.CyclicPairs TopComb.BorelEuler
open TopComb.RelativeDouble (pair)
open TopComb.CyclicCohomologyRing (Coh)
open Volovikov.Periodicity (Cg Fp)
open Module (finrank)

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X] [MulAction (Cg p) X]

/-- **Proposition (4.16)** (pp. 199–200) for a pair `(X, A)` and `p ≠ 0`. Let the restrictions of
the Borel cohomology of `X` and of `A` to the fixed point sets be isomorphisms after inverting `t`,
let `H*(X, A)` be finite dimensional and `Hʲ(X, A) = 0` for `j > n`. Then
(i) `dim H*(X^G, A^G) ≤ dim H*(X, A)`, and the following are equivalent:
(ii) equality holds in (i);
(iii) `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`;
(iv) `dim Hʳ_G(X, A) = dim H*(X, A)` for all `r > n`;
(v) `G` acts trivially on `H*(X, A)` and the Leray–Serre spectral sequence of
`(X, A) → (X_G, A_G) → BG` degenerates. -/
theorem proposition_III_4_16_pair [ContinuousConstSMul (Cg p) X] (A : SubMulAction (Cg p) X)
    {t : Coh p 2} (ht : t ≠ 0)
    (hX : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))
    (hA : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)))
    [Module.Finite (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))] {n : ℕ}
    (hn : ∀ j, n < j → Subsingleton (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))
    (e : universalGSpace (Cg p)) :
    (Module.Finite (ZMod p) (FixedTotal p A) ∧ finrank (ZMod p) (FixedTotal p A) ≤
      finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))) ∧
    List.TFAE [
      finrank (ZMod p) (FixedTotal p A) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))),
      ∀ j, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p))
        (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p)) (borelPairFiberInclAt A e) j),
      ∀ r, n < r → finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))),
      (∀ j (u : PairCohomology.Group (ZMod p) (pair (A : Set X)) j) (g : Cg p),
        TopPair.singularCohomologyMap (smulPairMap A g) j u = u) ∧
          (borelTower A (ZMod p)).Degenerates] := by
  refine ⟨⟨finite_fixedTotal ht hX hA, finrank_fixedTotal_le ht hX hA⟩, ?_⟩
  tfae_have 1 ↔ 2 := finrank_eq_iff_surjective ht hX hA e
  tfae_have 2 ↔ 3 := surjective_iff_stable A e hn
  tfae_have 1 ↔ 4 := finrank_eq_iff_degenerates ht hX hA
  tfae_finish

/-- **Proposition (4.16)** (pp. 199–200) for a pair: the localization theorem holds for `X` and `A`
if `X` is a Hausdorff space, `X^G` and `A^G` are taut in `X` and `A`, and `X ∖ X^G` is of finite
type. -/
theorem proposition_III_4_16_pair_taut [T2Space X] [ContinuousConstSMul (Cg p) X]
    (A : SubMulAction (Cg p) X) {t : Coh p 2} (ht : t ≠ 0)
    (hX : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hA : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) A))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X)))
    [Module.Finite (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))] {n : ℕ}
    (hn : ∀ j, n < j → Subsingleton (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))
    (e : universalGSpace (Cg p)) :
    (Module.Finite (ZMod p) (FixedTotal p A) ∧ finrank (ZMod p) (FixedTotal p A) ≤
      finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))) ∧
    List.TFAE [
      finrank (ZMod p) (FixedTotal p A) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))),
      ∀ j, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p))
        (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p)) (borelPairFiberInclAt A e) j),
      ∀ r, n < r → finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))),
      (∀ j (u : PairCohomology.Group (ZMod p) (pair (A : Set X)) j) (g : Cg p),
        TopPair.singularCohomologyMap (smulPairMap A g) j u = u) ∧
          (borelTower A (ZMod p)).Degenerates] :=
  have h := isBorelLocalIso_pair p A hX hA hfin
  proposition_III_4_16_pair A ht h.1 h.2 hn e

/-- **Proposition (4.16)** (pp. 199–200) for a finite dimensional `G`-complex `X` and a subcomplex
`A`, with an arbitrary number of cells. -/
theorem proposition_III_4_16_pair_complex [ContinuousSMul (Cg p) X]
    (K : GCWComplex (Cg p) (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (A : SubMulAction (Cg p) X) (hA : K.IsSubcomplex (A : Set X) ∅)
    [Module.Finite (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))] {n : ℕ}
    (hn : ∀ j, n < j → Subsingleton (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))
    (e : universalGSpace (Cg p)) :
    (Module.Finite (ZMod p) (FixedTotal p A) ∧ finrank (ZMod p) (FixedTotal p A) ≤
      finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))) ∧
    List.TFAE [
      finrank (ZMod p) (FixedTotal p A) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))),
      ∀ j, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p))
        (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p)) (borelPairFiberInclAt A e) j),
      ∀ r, n < r → finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))),
      (∀ j (u : PairCohomology.Group (ZMod p) (pair (A : Set X)) j) (g : Cg p),
        TopPair.singularCohomologyMap (smulPairMap A g) j u = u) ∧
          (borelTower A (ZMod p)).Degenerates] := by
  have := t2Space_of_complex K
  obtain ⟨t, ht⟩ := exists_class_two_ne_zero p
  obtain ⟨h₁, h₂⟩ := taut_and_finiteType_complex K hd ht
  exact proposition_III_4_16_pair_taut A ht h₁
    (isBorelTaut_of_cofibration _ _ (isGCofibration_fixed_subcomplex K A hA)) h₂ hn e

end Betti

end TomDieck
