module

public import TopComb.Cohomology.DoubleCover.PullbackKernel
public import TopComb.Covering.ClassifyingCW
public import TopComb.Covering.FreeCellularAction

/-!
# Characteristic classes of principal bundles of discrete groups

Let `Γ` be a discrete group, let `EΓ → BΓ` be its universal bundle, and let `p : E → X` be a
numerable principal `Γ`-bundle, for example a principal bundle over a CW complex or the orbit map of
a free cellular action on a CW complex. Each class `z ∈ Hⁿ(BΓ)`, with any coefficients, gives a
class `w(z, p) ∈ Hⁿ(X)`: the pullback of `z` along the classifying map of `p`.

* `TopComb.characteristicClass`: the class `w(z, p)`, as a linear map in `z`;
* `TopComb.characteristicClass_eq_of_map`, `TopComb.characteristicClass_eq_of_bundlesIso`: it does
  not depend on the choice of the equivariant map `E → EΓ` or of the classifying map `X → BΓ`;
* `TopComb.map_characteristicClass`: naturality with respect to equivariant maps;
* `TopComb.characteristicClass_eq_w₁`: if `Γ` is the group with two elements and `z` is the nonzero
  class of `H¹(BΓ; 𝔽₂)`, then `w(z, p)` is the class `w₁` of the double cover `p`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Function CategoryTheory CategoryTheory.Limits

namespace TopComb

open MilnorJoin

universe u v

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] {R : C} {k : Type*}
  [Ring k] [Linear k C] {M : C}

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {E E' : Type*} [TopologicalSpace E]
  [TopologicalSpace E'] [MulAction Γ E] [MulAction Γ E'] {p : E → X} {p' : E' → X'}

/-- Homotopic maps induce the same map on singular cohomology. -/
theorem singularCohomologyMap_eq_of_homotopic {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] {f g : C(Y, Z)} (h : f.Homotopic g) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom f) n =
      TopCat.singularCohomologyMap (TopCat.ofHom g) n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f) (g := TopCat.ofHom g)
    H R k M n

/-- A **classifying map** of a numerable principal `Γ`-bundle `p : E → X`: a map `X → BΓ` which is
induced by an equivariant map `E → EΓ`. -/
def someClassifyingMap (h : HasEquivariantCharts Γ p) (hE : IsNumerablePrincipal Γ E) :
    C(X, classifyingSpace Γ) :=
  h.classifyingMap (isNumerablePrincipal_iff_nonempty_map.1 hE).some

/-- The **characteristic class** `w(z, p) ∈ Hⁿ(X)` of a numerable principal `Γ`-bundle `p : E → X`
for a class `z ∈ Hⁿ(BΓ)`: the pullback of `z` along the classifying map of the bundle. The
cohomology is singular cohomology with arbitrary coefficients, and the map `z ↦ w(z, p)` is
linear. -/
def characteristicClass (h : HasEquivariantCharts Γ p) (hE : IsNumerablePrincipal Γ E) (n : ℕ) :
    (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n →ₗ[k]
      (TopCat.of X).singularCohomology R k M n :=
  (TopCat.singularCohomologyMap (TopCat.ofHom (someClassifyingMap h hE)) n).hom

/-- **Independence of the equivariant map.** The characteristic class can be computed with every
equivariant map `w : E → EΓ`. -/
theorem characteristicClass_eq_of_map (h : HasEquivariantCharts Γ p)
    (hE : IsNumerablePrincipal Γ E) (w : EquivariantMap Γ E (universalGSpace Γ)) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    characteristicClass h hE n z =
      TopCat.singularCohomologyMap (TopCat.ofHom (h.classifyingMap w)) n z := by
  have H := h.homotopic_classifyingMap (isNumerablePrincipal_iff_nonempty_map.1 hE).some w
  exact ConcreteCategory.congr_hom (singularCohomologyMap_eq_of_homotopic H n) z

/-- **Naturality of characteristic classes.** Let `φ : E → E'` be an equivariant map of the total
spaces of two numerable principal `Γ`-bundles over the map `f : X → X'` of the bases. Then
`w(z, p) = f*(w(z, p'))` for all `z ∈ Hⁿ(BΓ)`. -/
theorem map_characteristicClass (h : HasEquivariantCharts Γ p) (hE : IsNumerablePrincipal Γ E)
    (h' : HasEquivariantCharts Γ p') (hE' : IsNumerablePrincipal Γ E') (φ : EquivariantMap Γ E E')
    (f : C(X, X')) (hf : ∀ e, p' (φ e) = f (p e)) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n (characteristicClass h' hE' n z) =
      characteristicClass h hE n z := by
  let w := (isNumerablePrincipal_iff_nonempty_map.1 hE').some
  have hw : (h'.classifyingMap w).comp f = h.classifyingMap (w.comp φ) :=
    h.eq_classifyingMap _ _ fun e ↦ by
      rw [ContinuousMap.comp_apply, ← hf, h'.classifyingMap_proj]
      rfl
  rw [characteristicClass_eq_of_map h hE (w.comp φ), characteristicClass_eq_of_map h' hE' w, ← hw,
    TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]
  rfl

/-- Isomorphic principal bundles over `X` have the same characteristic classes. -/
theorem BundlesIso.characteristicClass_eq {E' : Type*} [TopologicalSpace E'] [MulAction Γ E']
    {p' : E' → X} (H : BundlesIso Γ p p') (h : HasEquivariantCharts Γ p)
    (hE : IsNumerablePrincipal Γ E) (h' : HasEquivariantCharts Γ p')
    (hE' : IsNumerablePrincipal Γ E') (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    characteristicClass h hE n z = characteristicClass h' hE' n z := by
  obtain ⟨e, he, heG⟩ := H
  have := map_characteristicClass h hE h' hE' ⟨⟨e, e.continuous⟩, heG⟩ (.id X) he n z
  rw [← this, TopCat.ofHom_id, TopCat.singularCohomologyMap_id]
  rfl

/-- The characteristic class of the pullback of the universal bundle along `f : X → BΓ` for `z` is
`f*(z)`. -/
theorem characteristicClass_universalPullback (f : C(X, classifyingSpace Γ)) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    characteristicClass (hasEquivariantCharts_universalPullback f)
      (isNumerablePrincipal_universalPullback f) n z =
        TopCat.singularCohomologyMap (TopCat.ofHom f) n z := by
  rw [characteristicClass_eq_of_map _ _ (universalPullbackMap f), classifyingMap_universalPullback]

/-- **Independence of the classifying map.** If the principal bundle `p : E → X` is isomorphic to
the pullback of the universal bundle along `f : X → BΓ`, then `w(z, p) = f*(z)`. -/
theorem characteristicClass_eq_of_bundlesIso (h : HasEquivariantCharts Γ p)
    (hE : IsNumerablePrincipal Γ E) (f : C(X, classifyingSpace Γ))
    (H : BundlesIso Γ p (universalPullbackProj f)) (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    characteristicClass h hE n z = TopCat.singularCohomologyMap (TopCat.ofHom f) n z := by
  rw [← characteristicClass_universalPullback]
  exact H.characteristicClass_eq _ _ _ _ _ _

/-- The characteristic class of the universal bundle for `z` is `z`. -/
theorem characteristicClass_classifyingSpaceProj (n : ℕ)
    (z : (TopCat.of (classifyingSpace Γ)).singularCohomology R k M n) :
    characteristicClass (hasEquivariantCharts_classifyingSpaceProj Γ)
      (isNumerablePrincipal_universalGSpace Γ) n z = z := by
  have := hasEquivariantCharts_classifyingSpaceProj Γ
  rw [characteristicClass_eq_of_map this _ (.id Γ _),
    ← this.eq_classifyingMap (.id Γ _) (.id _) fun _ ↦ rfl, TopCat.ofHom_id,
    TopCat.singularCohomologyMap_id]
  rfl

/-! ### The group with two elements -/

section Two

open Height Height.DoubleCover

/-- The universal double cover `EΓ → BΓ` for the group `Γ` with two elements. -/
theorem isQuotientCoveringMap_universalDoubleCover : IsQuotientCoveringMap
    (⟨_, continuous_classifyingSpaceProj ℤˣ⟩ : C(universalGSpace ℤˣ, classifyingSpace ℤˣ)) ℤˣ :=
  isQuotientCoveringMap_classifyingSpaceProj ℤˣ

/-- For the group `Γ` with two elements, the group `H¹(BΓ; 𝔽₂)` has exactly one nonzero element, the
class `w₁` of the universal double cover. -/
theorem eq_w₁_universalDoubleCover_iff (z : H (classifyingSpace ℤˣ) 1) :
    z = w₁ isQuotientCoveringMap_universalDoubleCover ↔ z ≠ 0 :=
  eq_w₁_iff_ne_zero_of_contractibleSpace _ z

/-- **The first Stiefel–Whitney class as a characteristic class.** Let `z` be the nonzero class of
`H¹(BΓ; 𝔽₂)` for the group `Γ` with two elements. For each numerable principal double cover
`p : E → X`, the class `w(z, p)` is the class `w₁` of the double cover. -/
theorem characteristicClass_eq_w₁ {E : Type} [TopologicalSpace E] [MulAction ℤˣ E] {p : C(E, X)}
    (hp : IsQuotientCoveringMap p ℤˣ) (hE : IsNumerablePrincipal ℤˣ E)
    {z : H (classifyingSpace ℤˣ) 1} (hz : z ≠ 0) :
    characteristicClass hp.hasEquivariantCharts hE 1 z = w₁ hp := by
  let w := (isNumerablePrincipal_iff_nonempty_map.1 hE).some
  rw [characteristicClass_eq_of_map _ _ w, (eq_w₁_universalDoubleCover_iff z).2 hz]
  exact w₁_natural hp isQuotientCoveringMap_universalDoubleCover ⟨w, w.continuous⟩ _
    (fun e ↦ (hp.hasEquivariantCharts.classifyingMap_proj w e).symm) fun e ↦ w.map_smul _ _

end Two

end TopComb
