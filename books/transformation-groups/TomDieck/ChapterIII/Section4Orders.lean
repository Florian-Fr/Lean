module

public import TopComb.Cohomology.SpherePeriod
public import TopComb.IntegralCohomologySpheres.HomologyOfCohomologySpheres
public import TopComb.IntegralCohomologySpheres.RelativeTransgression

/-!
# Chapter III, Section 4. Free actions on integral cohomology spheres

T. tom Dieck, *Transformation Groups*, III (4.44), pp. 207–208, for a finite-dimensional free
`G`-complex `X` with the integral cohomology of a sphere and trivial action on `Hⁿ(X; ℤ)`. We write
`n > 0` for the dimension of the sphere, so the period is `n + 1`. The complex may have infinitely
many cells, and nothing is assumed about the homology of `X`.

The Euler class is defined by the cellular chains of `X`. By `euler_class_III_4_44_fibration` it is
the Euler class of the bundle `EG ×_G X → BG`, described as the transgression of the orientation of
the fibre. With the coboundary of cochains given by composition with the boundary of chains, the
class of the fibre which transgresses to `e(X)` is the negative of the orientation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopComb TopComb.SpherePeriod
  TopComb.IntegralCohomologySpheres TopComb.SphereTransgression

namespace TomDieck

/-- **III (4.44), the hypothesis.** A path connected space with the integral cohomology of an
`n`-sphere, `n > 0`, has the integral homology of an `n`-sphere: `Hₙ(X) ≅ ℤ` and `H_i(X) = 0` for
`i ≠ 0, n`. An action which preserves the orientation class in cohomology is trivial on the
homology. -/
theorem hypothesis_III_4_44 {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ} (s : CohSphere G X n) :
    Nonempty (H (TopCat.of X) n ≃ₗ[ℤ] ℤ) ∧
      (∀ i, i ≠ 0 → i ≠ n → Subsingleton (H (TopCat.of X) i)) ∧
      ∀ i ≠ 0, ∀ (g : G) (x : (homologyRep G ℤ X i).V), (homologyRep G ℤ X i).ρ g x = x := by
  have hz (i : ℕ) (hi : i ≠ 0) (hn : i ≠ n) : Subsingleton (homologyRep G ℤ X i).V :=
    (Rep.isZero_iff _).1 ((homologySphere s).vanish i hi hn)
  refine ⟨⟨(homologySphere s).generator⟩, hz, fun i hi g x ↦ ?_⟩
  by_cases hn : i = n
  · subst hn
    exact (homologySphere s).preserves g x
  · have := hz i hi hn
    exact Subsingleton.elim _ _

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X))
  (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hb : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i))
  {n : ℕ} (s : CohSphere G X n)

/-- The Euler class `e(X) ∈ Hⁿ⁺¹(BG; ℤ)` of a finite-dimensional free `G`-complex which is an
integral cohomology `n`-sphere with invariant orientation. It is given by the connecting
homomorphisms of the cellular chain complex. -/
def eulerClass_III_4_44 : Coh (TopCat.of (TauCeti.classifyingSpace G)) (n + 1) :=
  baseEuler K hfree hb (homologySphere s)

attribute [local instance 2000] ModuleCat.instLinear in
/-- **III (4.44), the Euler class of the bundle `π : EG ×_G X → BG`.** Let `F ≅ X` be the fibre over
the image `b` of `e ∈ EG`. The Euler class `e(X)` is the only class `u ∈ Hⁿ⁺¹(BG; ℤ)` which is the
image of a class `ε ∈ Hⁿ⁺¹(BG, b; ℤ)` such that `π^* ε ∈ Hⁿ⁺¹(EG ×_G X, F; ℤ)` is the coboundary of
the class in `Hⁿ(F; ℤ)` whose value on `Hₙ(F) ≅ Hₙ(X)` is the negative of the orientation. -/
theorem euler_class_III_4_44_fibration (e : TauCeti.universalGSpace G)
    (u : Coh (TopCat.of (TauCeti.classifyingSpace G)) (n + 1)) :
    u = eulerClass_III_4_44 K hfree hb s ↔
      ∃ (ε : (basePair e).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1))
        (o : (fibrePair X e).snd.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n),
        (basePair e).singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1) ε = u ∧
        TopPair.singularCohomologyMap (pairProjection X e) (n + 1) ε =
          (fibrePair X e).singularCohomologyδ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
            n (n + 1) rfl o ∧
        ∀ x, (TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ n
          (TopCat.singularCohomologyMap (toFibre X e) n o) x = -(homologySphere s).generator x :=
  eq_baseEuler_iff_relative K hfree hb (homologySphere s) e u

/-- **III (4.44)**: the Euler class depends only on the action and the orientation, and not on the
cell structure of `X`. -/
theorem euler_class_III_4_44_independent (K' : GCWComplex G (Set.univ : Set X))
    (hb' : ∃ m : ℕ, ∀ i > m, IsEmpty (K'.cell i)) :
    eulerClass_III_4_44 K hfree hb s = eulerClass_III_4_44 K' hfree hb' s :=
  baseEuler_eq K hfree hb (homologySphere s) K' hb'

/-- **Proposition III (4.44)** for integral cohomology spheres. Cup product with the Euler class
is bijective in all degrees of Tate cohomology, for all coefficients; the Euler class has order
`|G|` and generates the group in its degree. -/
theorem proposition_III_4_44_cohomology :
    let e := SpherePeriod.euler K hfree hb (homologySphere s)
    IsPeriod e ∧ addOrderOf e = Nat.card G ∧
      ∀ y : tateCohomology (𝟙_ (Rep ℤ G)) ((n : ℤ) + 1), ∃ m : ℤ, m • e = y :=
  let hu := periodicity K hfree hb (homologySphere s)
  ⟨hu, hu.order, hu.generates⟩

/-- **III (4.44)** for integral cohomology spheres: `Hⁿ⁺¹(BG; ℤ)` is cyclic of order `|G|` and
generated by the Euler class. -/
theorem proposition_III_4_44_cohomology_generator :
    ∃ u : ZMod (Nat.card G) ≃+ Coh (TopCat.of (TauCeti.classifyingSpace G)) (n + 1),
      u 1 = eulerClass_III_4_44 K hfree hb s :=
  baseEuler_generator K hfree hb (homologySphere s)

include K hfree hb s in
/-- **III (4.44)** for integral cohomology spheres: the integral cohomology of `BG` is periodic in
positive degrees with period `n + 1`. -/
theorem proposition_III_4_44_cohomology_periodic (i : ℕ) (hi : i ≠ 0) :
    Nonempty (Coh (TopCat.of (TauCeti.classifyingSpace G)) i ≃+
      Coh (TopCat.of (TauCeti.classifyingSpace G)) (i + (n + 1))) :=
  have : NeZero i := ⟨hi⟩
  ⟨IsPeriod.baseEquiv (d := n + 1)
    (e := SpherePeriod.euler K hfree hb (homologySphere s))
    (periodicity K hfree hb (homologySphere s)) i⟩

end TomDieck
