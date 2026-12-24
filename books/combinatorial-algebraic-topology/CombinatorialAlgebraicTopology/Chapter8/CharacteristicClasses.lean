module

public import TopComb.Covering.CharacteristicClass
public import TopComb.Covering.FreeCellularAction

/-!
# Chapter 8, Section 8.2.3: Characteristic classes

D. N. Kozlov, *Combinatorial Algebraic Topology*, pp. 119–121: Definition 8.19, Proposition 8.20
and display (8.2), and the characteristic class of the group `ℤ₂`.

The cohomology is singular cohomology with coefficients: `singularCohomology R k M n` for objects
`R` and `M` of an abelian category which is linear over a ring `k`. For `R = k` and a `k`-module `M`
this is the cohomology with coefficients in `M`.

The characteristic classes are given for a `Γ`-space `X` whose orbit map is a numerable principal
`Γ`-bundle, `IsNumerablePrincipal Γ X`. This holds for each free cellular action on a CW complex
(`definition_8_19_cellular`), and it is equivalent to the existence of a `Γ`-map `X → 𝐄Γ`
(`definition_8_19_exists`).
-/

@[expose] public section

noncomputable section

open Set Topology Topology.RelCWComplex MulAction Function TauCeti CategoryTheory
  CategoryTheory.Limits
open TopComb TopComb.MilnorJoin

namespace CombinatorialAlgebraicTopology

universe u v

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] {R : C} {k : Type*}
  [Ring k] [Linear k C] {M : C}

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction Γ X] [MulAction Γ Y] [ContinuousSMul Γ X]
  [ContinuousSMul Γ Y]

/-- The condition on the action in Definition 8.19 holds for free cellular actions on CW complexes
(p. 119). -/
theorem definition_8_19_cellular [T2Space X] [CWComplex (univ : Set X)] (h : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) : IsNumerablePrincipal Γ X :=
  h.isNumerablePrincipal_of_cwComplex hsk

omit [ContinuousSMul Γ X] in
/-- The condition on the action in Definition 8.19 means that there is a `Γ`-map `w : X → 𝐄Γ`
(p. 119). -/
theorem definition_8_19_exists :
    IsNumerablePrincipal Γ X ↔ Nonempty (EquivariantMap Γ X (universalGSpace Γ)) :=
  isNumerablePrincipal_iff_nonempty_map

/-- The map `w/Γ : X/Γ → 𝐁Γ` which is induced by a `Γ`-map `w : X → 𝐄Γ` (p. 118). -/
def quotientMap (hX : IsNumerablePrincipal Γ X) (w : EquivariantMap Γ X (universalGSpace Γ)) :
    C(orbitRel.Quotient Γ X, classifyingSpace Γ) :=
  (hasEquivariantCharts_of_numerable hX).classifyingMap w

/-- The values of the map `w/Γ` (p. 118). -/
theorem quotientMap_mk (hX : IsNumerablePrincipal Γ X)
    (w : EquivariantMap Γ X (universalGSpace Γ)) (x : X) :
    quotientMap hX w (Quotient.mk _ x) = classifyingSpaceProj Γ (w x) :=
  HasEquivariantCharts.classifyingMap_proj _ w x

/-- **The induced map in cohomology does not depend on the choice of `w`** (p. 119). -/
theorem section_8_2_3_independence (hX : IsNumerablePrincipal Γ X)
    (w w' : EquivariantMap Γ X (universalGSpace Γ)) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom (quotientMap hX w)) n =
      TopCat.singularCohomologyMap (TopCat.ofHom (quotientMap hX w')) n :=
  singularCohomologyMap_eq_of_homotopic
    ((hasEquivariantCharts_of_numerable hX).homotopic_classifyingMap w w') n

/-- **Definition 8.19** (p. 119). The **characteristic class** `w(z, X) ∈ Hⁿ(X/Γ)` of a `Γ`-space
`X` which is associated to `z ∈ Hⁿ(𝐁Γ)`; it is a linear function of `z`. -/
def definition_8_19 (hX : IsNumerablePrincipal Γ X) (n : ℕ) :
    (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n →ₗ[k]
      (TopCat.of (orbitRel.Quotient Γ X)).singularCohomology R k M n :=
  characteristicClass (hasEquivariantCharts_of_numerable hX) hX n

/-- **Definition 8.19, the value** (p. 119): `w(z, X) = (w/Γ)^*(z)` for every `Γ`-map
`w : X → 𝐄Γ`. -/
theorem definition_8_19_eq (hX : IsNumerablePrincipal Γ X)
    (w : EquivariantMap Γ X (universalGSpace Γ)) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    definition_8_19 hX n z = TopCat.singularCohomologyMap (TopCat.ofHom (quotientMap hX w)) n z :=
  characteristicClass_eq_of_map _ hX w n z

/-- **Proposition 8.20 and display (8.2)** (pp. 119–120). Let `φ : X → Y` be a `Γ`-map between
`Γ`-spaces. Then `w(z, X) = (φ/Γ)^*(w(z, Y))` for each `z ∈ Hⁿ(𝐁Γ)`. -/
theorem proposition_8_20 (hX : IsNumerablePrincipal Γ X) (hY : IsNumerablePrincipal Γ Y)
    (φ : EquivariantMap Γ X Y) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    definition_8_19 hX n z =
      TopCat.singularCohomologyMap (TopCat.ofHom φ.orbitMap) n (definition_8_19 hY n z) :=
  (map_characteristicClass _ hX _ hY φ φ.orbitMap (fun x ↦ (φ.orbitMap_mk x).symm) n z).symm

/-- **Characteristic classes of principal bundles** (p. 119). For a principal `Γ`-bundle `p : E → B`
with a numerable action, the characteristic class in `Hⁿ(B)` is `f^*(z)` for each map `f : B → 𝐁Γ`
such that the bundle is isomorphic to the pullback of the universal bundle along `f`. -/
theorem definition_8_19_bundle {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction Γ E] {p : E → B} (h : HasEquivariantCharts Γ p) (hE : IsNumerablePrincipal Γ E)
    (f : C(B, classifyingSpace Γ)) (H : BundlesIso Γ p (universalPullbackProj f)) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    characteristicClass h hE n z = TopCat.singularCohomologyMap (TopCat.ofHom f) n z :=
  characteristicClass_eq_of_bundlesIso h hE f H n z

open Height Height.DoubleCover

/-- **The class of the universal double cover** (p. 121): the group `H¹(𝐁ℤ₂; ℤ₂)` has exactly one
nonzero element, and this is the class `w₁` of the double cover `𝐄ℤ₂ → 𝐁ℤ₂`. -/
theorem section_8_2_4_generator (z : H (classifyingSpace ℤˣ) 1) :
    z ≠ 0 ↔ z = w₁ isQuotientCoveringMap_universalDoubleCover :=
  (eq_w₁_universalDoubleCover_iff z).symm

/-- **The characteristic class of the group `ℤ₂`** (p. 121). For the group `ℤ₂` and the nonzero
class `z ∈ H¹(𝐁ℤ₂; ℤ₂)`, the characteristic class of a double cover `p : E → B` which is associated
to `z` is the class `w₁` of the double cover. -/
theorem section_8_2_4_w₁ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
    {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ) (hE : IsNumerablePrincipal ℤˣ E)
    {z : H (classifyingSpace ℤˣ) 1} (hz : z ≠ 0) :
    characteristicClass hp.hasEquivariantCharts hE 1 z = w₁ hp :=
  characteristicClass_eq_w₁ hp hE hz

end CombinatorialAlgebraicTopology
