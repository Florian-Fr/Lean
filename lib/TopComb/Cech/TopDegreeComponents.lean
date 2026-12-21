module

public import TopComb.Cech.OrientationProper
public import TopComb.Cech.TripleExcision
public import TopComb.Cech.SemifreeThom

@[expose] public section

/-!
# Top-degree Čech cohomology and the components of complements

Bredon, *Introduction to Compact Transformation Groups*, the proofs of Theorem IV.2.6 (p. 179) and
Theorem IV.3.12 (p. 186). For a connected Hausdorff, second countable space `X` that is locally
Euclidean of dimension `n` and a closed set `D ⊆ X`, the book uses the exact sequence of the
triple `(X⁺, D⁺, ∞)` mod `2`,

`Ȟⁿ⁻¹(X⁺, ∞) → Ȟⁿ⁻¹(D⁺, ∞) → Ȟⁿ(X⁺, D⁺) → Ȟⁿ(X⁺, ∞)`,

together with `Ȟⁿ(X⁺, D⁺; ℤ₂) ≅ H₀(X − D; ℤ₂)`. Here the top-degree form of this duality is used:
`Ȟⁿ(X⁺, D⁺) ≅ Ȟⁿ((X − D)⁺, ∞)` (`Cech.collapseEquiv`), which is `≅ ℤ₂` when `X − D` is nonempty
and connected (`Cech.nonempty_linearEquiv_zmod_two`). The last map of the sequence is onto (an
open `n`-cell in `X − D` carries `Ȟⁿ(X⁺, ∞)`, `Cech.surjective_toInftyMap`) and nonzero, so a class
of `Ȟⁿ⁻¹(D⁺, ∞)` that does not come from `X⁺` makes `Ȟⁿ(X⁺, D⁺; ℤ₂)` larger than `ℤ₂`, and
`X − D` is not connected.

* `Cech.isClosedEmbedding_onePointMap_val`, `Cech.onePointRestriction`: for closed `D ⊆ X`, the
  extension `D⁺ → X⁺` of the inclusion and the restriction `Ȟⁱ(X⁺, ∞; M) → Ȟⁱ(D⁺, ∞; M)`.
* `Cech.not_isPreconnected_compl_of_not_surjective`: if
  `Ȟⁿ⁻¹(X⁺, ∞; ℤ₂) → Ȟⁿ⁻¹(D⁺, ∞; ℤ₂)` is not onto, then `X − D` is not connected.
* `Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace`: the same for compact `X` with
  the restriction `Ȟⁿ⁻¹(X; ℤ₂) → Ȟⁿ⁻¹(D; ℤ₂)`.
* `Cech.cohomologyRestriction_eq_zero_of_ne_univ`: for compact connected `X` and closed `A ≠ X`,
  the restriction `Ȟⁿ(X; M) → Ȟⁿ(A; M)` is zero (a cell in `X − A` carries `Ȟⁿ(X)`).
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

/-! ### Modules isomorphic to `ℤ₂` -/

section ZModTwo

variable {N N' : Type*} [AddCommGroup N] [Module (ZMod 2) N] [AddCommGroup N']
  [Module (ZMod 2) N']

/-- **Linear maps out of `ℤ₂` with a nonzero kernel vanish**: if `N ≅ ℤ₂` and a linear map `f`
kills some `x ≠ 0`, then `f = 0`. -/
theorem linearMap_eq_zero_of_linearEquiv_zmod_two (e : N ≃ₗ[ZMod 2] ZMod 2) (f : N →ₗ[ZMod 2] N')
    {x : N} (hx : x ≠ 0) (hfx : f x = 0) (a : N) : f a = 0 := by
  have hex : e x = 1 := by
    have h : e x ≠ 0 := fun h => hx (e.map_eq_zero_iff.1 h)
    generalize e x = c at h
    fin_cases c
    · exact absurd rfl h
    · rfl
  have ha : a = e a • x := e.injective (by rw [map_smul, hex, smul_eq_mul, mul_one])
  rw [ha, map_smul, hfx, smul_zero]

end ZModTwo

/-! ### The extension `D⁺ → X⁺` of the inclusion of a closed set -/

section OnePointMap

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- The extension `D⁺ → X⁺` of the inclusion is injective. -/
theorem onePointMap_val_injective (D : Set X) :
    Function.Injective (OnePoint.map (Subtype.val : D → X)) := by
  intro a b h
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty _)
    | coe b =>
      have h' : ((a : X) : OnePoint X) = (b : X) := h
      rw [Subtype.ext (OnePoint.coe_injective h')]

omit [TopologicalSpace X] in
/-- The extension `D⁺ → X⁺` of the inclusion pulls `∞` back to `∞`. -/
theorem onePointMap_val_preimage_infty (D : Set X) :
    OnePoint.map (Subtype.val : D → X) ⁻¹' {∞} = {∞} := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | coe a =>
    exact ⟨fun h => absurd h (OnePoint.coe_ne_infty _), fun h => absurd h (OnePoint.coe_ne_infty _)⟩

omit [TopologicalSpace X] in
/-- The image of `D⁺ → X⁺` is `X⁺ − (X − D) = D ∪ {∞}`. -/
theorem range_onePointMap_val (D : Set X) :
    range (OnePoint.map (Subtype.val : D → X)) = onePointCompl Dᶜ := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => infty_mem_onePointCompl _, fun _ => ⟨∞, rfl⟩⟩
  | coe x =>
    rw [coe_mem_onePointCompl, mem_compl_iff, not_not]
    refine ⟨fun ⟨w, hw⟩ => ?_, fun hx => ⟨((⟨x, hx⟩ : D) : OnePoint D), rfl⟩⟩
    induction w using OnePoint.rec with
    | infty => exact absurd hw (OnePoint.infty_ne_coe _)
    | coe w =>
      have hw' : ((w : X) : OnePoint X) = x := hw
      rw [← OnePoint.coe_injective hw']
      exact w.2

/-- The extension `D⁺ → X⁺` of the inclusion of a closed set is continuous. -/
theorem continuous_onePointMap_val {D : Set X} (hD : IsClosed D) :
    Continuous (OnePoint.map (Subtype.val : D → X)) :=
  continuous_onePointMap_of_isProperMap hD.isClosedEmbedding_subtypeVal.isProperMap

/-- **The extension `D⁺ → X⁺` of the inclusion of a closed set is a closed embedding**, for a
locally compact Hausdorff space `X`. -/
theorem isClosedEmbedding_onePointMap_val [T2Space X] [LocallyCompactSpace X] {D : Set X}
    (hD : IsClosed D) : IsClosedEmbedding (OnePoint.map (Subtype.val : D → X)) :=
  (continuous_onePointMap_val hD).isClosedEmbedding (onePointMap_val_injective D)

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The restriction `Ȟⁱ(X⁺, ∞; M) → Ȟⁱ(D⁺, ∞; M)`** to a closed set `D`, the map of the
extension `D⁺ → X⁺` of the inclusion. -/
abbrev onePointRestriction {D : Set X} (hD : IsClosed D) :
    cohomology PUnit.{1} (OnePoint X) {∞} M i ⟶ cohomology PUnit.{1} (OnePoint D) {∞} M i :=
  cohomologyMap .rel M i (continuous_onePointMap_val hD) (punit_equivariant _)
    (onePointMap_val_preimage_infty D).ge

end OnePointMap

/-! ### Disconnected complements -/

section Components

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {k : ℕ}

/-- **Classes of `Ȟⁿ⁻¹(D⁺, ∞)` not coming from `X⁺` disconnect `X − D`** (Bredon, *Introduction to
Compact Transformation Groups*, the proofs of Theorems IV.2.6 (p. 179) and IV.3.12 (p. 186)): let
`X` be a connected Hausdorff, second countable space that is locally Euclidean of dimension
`n = k + 1`, and `D ⊆ X` closed. If the restriction `Ȟᵏ(X⁺, ∞; ℤ₂) → Ȟᵏ(D⁺, ∞; ℤ₂)` is not onto,
then `X − D` is not connected. -/
theorem not_isPreconnected_compl_of_not_surjective [PreconnectedSpace X]
    (hX : IsLocallyEuclidean (k + 1) X) {D : Set X} (hD : IsClosed D)
    (h : ¬Function.Surjective
      (onePointRestriction (Smith.fieldCoeff.{0, u} (ZMod 2)) k hD).hom) :
    ¬IsPreconnected Dᶜ := by
  have := hX.locallyCompactSpace
  set M := Smith.fieldCoeff.{0, u} (ZMod 2)
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, (onePointRestriction M k hD).hom x ≠ z := by
    simpa [Function.Surjective] using h
  set g := OnePoint.map (Subtype.val : D → X)
  have hg := isClosedEmbedding_onePointMap_val hD
  have hgA : ∀ y, g y ∈ onePointCompl Dᶜ := fun y => by
    rw [← range_onePointMap_val D]
    exact mem_range_self y
  have hBA : ({∞} : Set (OnePoint X)) ⊆ onePointCompl Dᶜ :=
    singleton_infty_subset_onePointCompl _
  have hbij := bijective_cohomologyInMap_of_isClosedEmbedding M k hg (range_onePointMap_val D)
    hBA (onePointMap_val_preimage_infty D)
  set ι := cohomologyInMap (G := PUnit.{1}) .rel M k hg.continuous (punit_equivariant _)
    (subset_univ ({∞} : Set (OnePoint D))) hBA
    (fun y _ => hgA y) (onePointMap_val_preimage_infty D).ge
  have hD₀ := isIso_cohomologyToIn_univ PUnit.{1} .rel M k ({∞} : Set (OnePoint D))
  set toD := cohomologyToIn PUnit.{1} .rel (subset_univ ({∞} : Set (OnePoint D))) M k
  have htoD : Function.Injective toD.hom :=
    ((ConcreteCategory.isIso_iff_bijective toD).1 hD₀).1
  obtain ⟨y, hy⟩ := hbij.2 (toD.hom z)
  set δ := cohomologyInConnecting PUnit.{1} .rel hBA M k
  -- `δ y ≠ 0`, since `y` is not the image of a class of `Ȟᵏ(X⁺, ∞)`
  have hδ : δ.hom y ≠ 0 := by
    intro h0
    obtain ⟨x, rfl⟩ := (exact_cohomologyToIn_connecting PUnit.{1} .rel hBA M k y).1 h0
    have hc := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := k)
      hg.continuous (punit_equivariant g) (hBA := subset_univ ({∞} : Set (OnePoint D)))
      (hBA' := hBA) (fun y _ => hgA y) (onePointMap_val_preimage_infty D).ge
    have hx := congrArg (fun φ => φ.hom x) hc
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    rw [hy] at hx
    exact hz x (htoD hx)
  -- `δ y` restricts to `0` on `Ȟᵏ⁺¹(X⁺, ∞)`
  set r := restrictMap M (k + 1) hBA
  have hrδ : r.hom (δ.hom y) = 0 :=
    (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA M k (δ.hom y)).2 ⟨y, rfl⟩
  intro hconn
  -- `X − D` is nonempty
  obtain ⟨x₀, hx₀⟩ : Dᶜ.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hA : onePointCompl Dᶜ = univ := by
      rw [hne, onePointCompl_empty]
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) hA .rel M (k + 1)
    exact hδ (Subsingleton.elim _ _)
  have : Nonempty X := ⟨x₀⟩
  -- `Ȟᵏ⁺¹(X⁺, X⁺ − (X − D)) ≅ Ȟᵏ⁺¹((X − D)⁺, ∞) ≅ ℤ₂`
  have : PreconnectedSpace (Dᶜ : Set X) := Subtype.preconnectedSpace hconn
  have : Nonempty (Dᶜ : Set X) := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_zmod_two (hX.subtype hD.isOpen_compl)
  let E := (collapseEquiv M (k + 1) hD.isOpen_compl).symm.trans e
  have hr0 := linearMap_eq_zero_of_linearEquiv_zmod_two E r.hom hδ hrδ
  -- but `r` is onto the nonzero group `Ȟᵏ⁺¹(X⁺, ∞; ℤ₂)`
  obtain ⟨U, L, hU, -, -, hUL, hLD⟩ :=
    hX.exists_isOpenCell_subset (hD.isOpen_compl.mem_nhds hx₀)
  obtain ⟨eX⟩ := nonempty_linearEquiv_zmod_two hX
  obtain ⟨w, hw⟩ := (surjective_toInftyMap M hX hU) (eX.symm 1)
  have h1 : eX.symm 1 = 0 := by
    rw [← hw, ← toInftyMap_extendMap_apply M (k + 1) (hUL.trans hLD)]
    exact hr0 _
  exact one_ne_zero (eX.symm.map_eq_zero_iff.1 h1)

/-- **Classes of `Ȟⁿ⁻¹(D)` not coming from `X` disconnect `X − D`**, for compact `X` (Bredon,
*Introduction to Compact Transformation Groups*, the proof of Theorem IV.2.6, p. 179): let `X` be
a compact connected Hausdorff, second countable space that is locally Euclidean of dimension
`n = k + 1`, and `D ⊆ X` closed. If the restriction `Ȟᵏ(X; ℤ₂) → Ȟᵏ(D; ℤ₂)` is not onto, then
`X − D` is not connected. -/
theorem not_isPreconnected_compl_of_not_surjective_of_compactSpace [CompactSpace X]
    [PreconnectedSpace X] (hX : IsLocallyEuclidean (k + 1) X) {D : Set X} (hD : IsClosed D)
    (h : ¬Function.Surjective
      (cohomologyRestriction D (Smith.fieldCoeff.{0, u} (ZMod 2)) k).hom) :
    ¬IsPreconnected Dᶜ := by
  set M := Smith.fieldCoeff.{0, u} (ZMod 2)
  refine not_isPreconnected_compl_of_not_surjective hX hD fun hs => h fun z => ?_
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨z', hz'⟩ := (bijective_cohomologyMap_coe_onePoint (X := D) M k).2 z
  obtain ⟨x', hx'⟩ := hs z'
  rw [← hz', ← hx']
  refine ⟨(cohomologyMap .rel M k OnePoint.continuous_coe (punit_equivariant _)
    (empty_subset _ : (∅ : Set X) ⊆ (↑) ⁻¹' ({∞} : Set (OnePoint X)))).hom x', ?_⟩
  have hc : Continuous fun d : D => ((d : X) : OnePoint X) :=
    OnePoint.continuous_coe.comp continuous_subtype_val
  rw [cohomologyRestriction, cohomologyMap_cohomologyMap_apply M k continuous_subtype_val
      OnePoint.continuous_coe hc (fun _ => rfl) (empty_subset _) (empty_subset _)
      (empty_subset _),
    cohomologyMap_cohomologyMap_apply M k OnePoint.continuous_coe (continuous_onePointMap_val hD)
      hc (fun _ => rfl) (empty_subset _) (onePointMap_val_preimage_infty D).ge (empty_subset _)]

end Components

/-! ### Vanishing of the top degree on proper closed subsets -/

section Vanishing

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **Restriction to proper closed subsets vanishes in the top degree** (Bredon, *Introduction to
Compact Transformation Groups*, the proof of Theorem IV.2.6, p. 179): for a compact connected
Hausdorff, second countable space `X` that is locally Euclidean of dimension `n` and a closed set
`A ≠ X`, the restriction `Ȟⁿ(X; M) → Ȟⁿ(A; M)` is zero. Every class comes from
`Ȟⁿ(X⁺, X⁺ − U; M)` for an open `n`-cell `U` missing `A`, and `A ⊆ X⁺ − U`. -/
theorem cohomologyRestriction_eq_zero_of_ne_univ [CompactSpace X] [PreconnectedSpace X]
    (hX : IsLocallyEuclidean n X) {A : Set X} (hA : IsClosed A) (hAu : A ≠ univ) :
    cohomologyRestriction A M n = 0 := by
  have := hX.locallyCompactSpace
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ A := by
    by_contra h
    push Not at h
    exact hAu (eq_univ_of_forall h)
  obtain ⟨U, L, hU, -, -, hUL, hLA⟩ :=
    hX.exists_isOpenCell_subset (hA.isOpen_compl.mem_nhds hx₀)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x', rfl⟩ := (bijective_cohomologyMap_coe_onePoint (X := X) M n).2 x
  obtain ⟨y, rfl⟩ := surjective_toInftyMap M hX hU x'
  have hc : Continuous fun a : A => ((a : X) : OnePoint X) :=
    OnePoint.continuous_coe.comp continuous_subtype_val
  have hAU : (univ : Set A) ⊆ (fun a : A => ((a : X) : OnePoint X)) ⁻¹' onePointCompl U := by
    intro a _
    rw [mem_preimage, coe_mem_onePointCompl]
    exact fun h => hLA (hUL h) a.2
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (rfl : (univ : Set A) = univ)
    .rel M n
  rw [cohomologyRestriction, cohomologyMap_cohomologyMap_apply M n continuous_subtype_val
      OnePoint.continuous_coe hc (fun _ => rfl) (empty_subset _) (empty_subset _)
      (empty_subset _),
    toInftyMap, cohomologyMap_restrictMap_apply M n hc _ (empty_subset _) (empty_subset _),
    ← restrictMap_cohomologyMap_apply M n hc (empty_subset _) hAU (empty_subset _),
    Subsingleton.elim ((cohomologyMap .rel M n hc
      (punit_equivariant fun a : A => ((a : X) : OnePoint X)) hAU).hom y) 0,
    map_zero]
  rfl

end Vanishing

end TopComb.Cech
