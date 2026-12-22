module

public import TopComb.GCW.FundamentalSigned
public import TopComb.GCW.FundamentalDegree

/-!
# Chapter II, Section 3. The fundamental class and degree

T. tom Dieck, *Transformation Groups*, p. 121. We work in degree
`n = m + 2` and use singular cohomology with the additive homotopy group
as coefficients. The Hurewicz and universal coefficient theorems give the
fundamental class and characterize it uniquely.

For the ordinary case, cellular cohomology and relative singular cohomology
are identified by an additive equivalence on the entire pair. For discrete
groups the formulas still hold after forgetting the action. The signed
suspension of (3.9) accounts for the sign in (3.19). We give the other
normalization as well, using the difference with coboundary as in (3.14).

For (3.20) the degree is a cohomology class of the source. The criterion
uses ordinary continuous maps on any CW complex of dimension at most n.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory Limits TauCeti Topology Set TopComb TopComb.Fundamental
open TopComb.RelGCWComplex

attribute [local instance 2000] ModuleCat.instLinear

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

section Target

variable {y : Y} (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))

/-- **Fundamental class, p. 121.** Its Kronecker evaluation is inverse Hurewicz. -/
theorem fundamentalClass_II_3_evaluation :
    (TopCat.of Y).singularKronecker ℤ (m + 2) (fundamentalClass hY) =
      (inverseHurewicz hY).hom :=
  eval_fundamentalClass hY

/-- The evaluation property characterizes the fundamental class. -/
theorem fundamentalClass_II_3_unique
    (u : (TopCat.of Y).singularCohomology Z ℤ (piModule m y) (m + 2))
    (hu : (TopCat.of Y).singularKronecker ℤ (m + 2) u = (inverseHurewicz hY).hom) :
    u = fundamentalClass hY :=
  fundamentalClass_unique hY u hu

end Target

section Relative

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  [MulAction G Y] [ContinuousSMul G Y]

/-- In the ordinary case the comparison with singular cohomology is
an isomorphism of abelian groups for each choice of coefficient isomorphism. -/
def comparison_II_3_18 [Subsingleton G] {M : Rep.{0} ℤ G} {N : ModuleCat.{0} ℤ}
    (e : ModuleCat.of ℤ M ≅ N) (n : ℕ) :
    letI := K.toRelCWComplex
    K.cellularCohomology ℤ M (n + 2) ≃+
      (complexBasePair C).singularCohomology Z ℤ N (n + 2) :=
  K.comparisonEquiv (M := M) e.hom n

/-- **Proposition II(3.18).** The primary obstruction is the connecting
class of the pullback of the fundamental class. For a discrete group the
comparison forgets equivariance and we require free relative cells. -/
theorem proposition_II_3_18 [Nonempty Y]
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (y : Y) (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    letI := K.toRelCWComplex
    let h := fun i hi ↦ hY i hi y
    K.singularComparison (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz h).hom (m + 1)
        (K.primaryObstruction hfree hY ℤ f hf) =
      (complexBasePair C).singularCohomologyδ Z ℤ (piModule m y) (m + 2) (m + 3) rfl
        (TopCat.singularCohomologyMap (K.baseTop f) (m + 2) (fundamentalClass h)) :=
  K.primaryObstruction_eq_δ hY hfree y f hf

/-- **Proposition II(3.18), application.** In the ordinary case the
connecting class vanishes precisely when the map extends over the (n+1)-skeleton. -/
theorem proposition_II_3_18_extension [Subsingleton G]
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (y : Y) (f : C(D, Y)) :
    letI := K.toRelCWComplex
    let h := fun i hi ↦ hY i hi y
    (∃ b : SkeletonGMap K (Y := Y) (m + 3), b.baseMap = f) ↔
      (complexBasePair C).singularCohomologyδ Z ℤ (piModule m y) (m + 2) (m + 3) rfl
        (TopCat.singularCohomologyMap (K.baseTop f) (m + 2) (fundamentalClass h)) = 0 :=
  K.extension_iff_δ_eq_zero hY y f

/-- **Display II(3.19).** The signed suspension normalization gives the factor
`(-1)^n` multiplying the second pullback minus the first. -/
theorem display_II_3_19 {y : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))
    (F H : C(C, Y))
    (hF : ∀ (γ : G) (x : C), F ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • F x)
    (hH : ∀ (γ : G) (x : C), H ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • H x)
    (k : (K.wholeRestriction F hF (m + 2)).BelowHomotopy (K.wholeRestriction H hH _)) :
    letI := K.toRelCWComplex
    (complexBasePair C).singularCohomologyπ Z ℤ (piModule m y) (m + 2)
      (K.comparisonHom (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz hY).hom m
        (k.gammaSigned (K.wholeRestriction_extendable F hF _)
          (K.wholeRestriction_extendable H hH _))) =
      (-1 : ℤ) ^ (m + 2) •
        (TopCat.singularCohomologyMap (TopCat.ofHom H) (m + 2) (fundamentalClass hY) -
          TopCat.singularCohomologyMap (TopCat.ofHom F) (m + 2) (fundamentalClass hY)) :=
  K.gammaSigned_fundamental hY F H hF hH k

/-- **Display II(3.19), difference convention.** Using the cochain of
(3.14), the difference is the first pullback minus the second. -/
theorem display_II_3_19_difference {y : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))
    (F H : C(C, Y))
    (hF : ∀ (γ : G) (x : C), F ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • F x)
    (hH : ∀ (γ : G) (x : C), H ⟨γ • x.1, K.smul_mem γ x.2⟩ = γ • H x)
    (k : (K.wholeRestriction F hF (m + 2)).BelowHomotopy (K.wholeRestriction H hH _)) :
    letI := K.toRelCWComplex
    (complexBasePair C).singularCohomologyπ Z ℤ (piModule m y) (m + 2)
      (K.singularComparison (M := homologyRep G ℤ Y (m + 2)) (inverseHurewicz hY).hom m
        (k.gammaExtended (K.wholeRestriction_extendable F hF _)
          (K.wholeRestriction_extendable H hH _))) =
      TopCat.singularCohomologyMap (TopCat.ofHom F) (m + 2) (fundamentalClass hY) -
        TopCat.singularCohomologyMap (TopCat.ofHom H) (m + 2) (fundamentalClass hY) :=
  K.gammaWhole_fundamental hY F H hF hH k

end Relative

section Degree

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- **Display II(3.20), general coefficients.** The pullbacks of the
fundamental class agree precisely for homotopic maps. -/
theorem display_II_3_20_fundamental
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 3 : ℕ) : ℕ∞) : Set X))
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (y : Y) (f g : C(X, Y)) :
    let h := fun i hi ↦ hY i hi y
    f.Homotopic g ↔
      TopCat.singularCohomologyMap (TopCat.ofHom f) (m + 2) (fundamentalClass h) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (m + 2) (fundamentalClass h) :=
  homotopic_iff_fundamental hX hY y f g

/-- **Display II(3.20).** When the homotopy group is infinite cyclic,
equality of degree detects homotopy. -/
theorem display_II_3_20
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 3 : ℕ) : ℕ∞) : Set X))
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (y : Y) (e : piModule m y ≅ Z) (f g : C(X, Y)) :
    let h := fun i hi ↦ hY i hi y
    f.Homotopic g ↔ degree h e (TopCat.ofHom f) = degree h e (TopCat.ofHom g) :=
  homotopic_iff_degree hX hY y e f g

end Degree

end TomDieck
