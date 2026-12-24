module

public import TopComb.EulerCharacteristic.CompactRetract
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-!
# The Euler characteristic of the complement of a closed set

For a compact Hausdorff space `X` and a closed subset `A` the Euler characteristic `χ(X, A)` in Čech
cohomology depends only on the locally compact space `X ∖ A`: it is the Euler characteristic
`χ((X ∖ A)⁺, ∞)` of the one-point compactification relative to the point at infinity
(`Cech.eulerChar_compactification`), that is, the Euler characteristic of `X ∖ A` with compact
support.
-/

noncomputable section

open Set Topology CategoryTheory

universe u

namespace TopComb

variable {X : Type u} [TopologicalSpace X]

open scoped Classical in
/-- The map `X → (X ∖ A)⁺` that is the identity on `X ∖ A` and sends `A` to the point at
infinity. -/
def collapseToOnePoint (A : Set X) (x : X) : OnePoint ↥Aᶜ :=
  if h : x ∈ Aᶜ then ((⟨x, h⟩ : ↥Aᶜ) : OnePoint ↥Aᶜ) else OnePoint.infty

omit [TopologicalSpace X] in
/-- On the complement of `A` the collapse is the inclusion in the one-point compactification. -/
theorem collapseToOnePoint_of_notMem {A : Set X} {x : X} (h : x ∉ A) :
    collapseToOnePoint A x = ((⟨x, h⟩ : ↥Aᶜ) : OnePoint ↥Aᶜ) := dite_eq_left h

omit [TopologicalSpace X] in
/-- The collapse sends `A` to the point at infinity. -/
theorem collapseToOnePoint_of_mem {A : Set X} {x : X} (h : x ∈ A) :
    collapseToOnePoint A x = OnePoint.infty := dite_eq_right (not_not.2 h)

omit [TopologicalSpace X] in
/-- The preimage of the point at infinity under the collapse is `A`. -/
theorem collapseToOnePoint_preimage_infty (A : Set X) :
    collapseToOnePoint A ⁻¹' {OnePoint.infty} = A := by
  ext x
  by_cases h : x ∈ A
  · simp [collapseToOnePoint_of_mem h, h]
  · simp [collapseToOnePoint_of_notMem h, h]

/-- **The collapse `X → (X ∖ A)⁺` is continuous** for a closed subset `A` of a Hausdorff space. -/
theorem continuous_collapseToOnePoint [T2Space X] {A : Set X} (hA : IsClosed A) :
    Continuous (collapseToOnePoint A) := by
  refine continuous_def.2 fun s hs => ?_
  obtain ⟨h₁, h₂⟩ := OnePoint.isOpen_def.1 hs
  by_cases hi : OnePoint.infty ∈ s
  · have hK := (h₁ hi).image continuous_subtype_val
    have : collapseToOnePoint A ⁻¹' s =
        (Subtype.val '' ((fun x : ↥Aᶜ => (x : OnePoint ↥Aᶜ)) ⁻¹' s)ᶜ)ᶜ := by
      ext x
      by_cases h : x ∈ A
      · simp [collapseToOnePoint_of_mem h, h, hi]
      · simp [collapseToOnePoint_of_notMem h, h]
    rw [this]
    exact hK.isClosed.isOpen_compl
  · have : collapseToOnePoint A ⁻¹' s =
        Subtype.val '' ((fun x : ↥Aᶜ => (x : OnePoint ↥Aᶜ)) ⁻¹' s) := by
      ext x
      by_cases h : x ∈ A
      · simp [collapseToOnePoint_of_mem h, h, hi]
      · simp [collapseToOnePoint_of_notMem h, h]
    rw [this]
    exact hA.isOpen_compl.isOpenMap_subtype_val _ h₂

namespace Cech

variable [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] [TopologicalSpace X] in
/-- The collapse `X → (X ∖ A)⁺` is a relative homeomorphism. -/
theorem collapseToOnePoint_isRelHomeomorph (A : Set X) :
    range (collapseToOnePoint A) ∪ {OnePoint.infty} = univ ∧
      InjOn (collapseToOnePoint A) (collapseToOnePoint A ⁻¹' {OnePoint.infty})ᶜ := by
  refine ⟨eq_univ_of_forall fun q => ?_, ?_⟩
  · induction q using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x => exact Or.inl ⟨x, collapseToOnePoint_of_notMem x.2⟩
  · rw [collapseToOnePoint_preimage_infty]
    intro a ha b hb hab
    rw [collapseToOnePoint_of_notMem ha, collapseToOnePoint_of_notMem hb, OnePoint.coe_eq_coe]
      at hab
    exact congrArg Subtype.val hab

/-- **The Euler characteristic of a pair and the one-point compactification**: for a closed subset
`A` of a compact Hausdorff space `X`, `χ(X, A) = χ((X ∖ A)⁺, ∞)`. -/
theorem eulerChar_compactification {A : Set X} (hA : IsClosed A) :
    eulerChar X A = eulerChar (OnePoint ↥Aᶜ) {OnePoint.infty} := by
  have : LocallyCompactSpace ↥Aᶜ := hA.isOpen_compl.locallyCompactSpace
  obtain ⟨h₁, h₂⟩ := collapseToOnePoint_isRelHomeomorph A
  rw [← eulerChar_eq_of_relHomeomorph (continuous_collapseToOnePoint hA) isClosed_singleton h₁ h₂,
    collapseToOnePoint_preimage_infty]

/-- The pair `((X ∖ A)⁺, ∞)` is of finite type if and only if `(X, A)` is. -/
theorem cohomologyFG_compactification_iff {A : Set X} (hA : IsClosed A) :
    CohomologyFG (OnePoint ↥Aᶜ) {OnePoint.infty} intCoeff.{u} ↔
      CohomologyFG X A intCoeff.{u} := by
  have : LocallyCompactSpace ↥Aᶜ := hA.isOpen_compl.locallyCompactSpace
  obtain ⟨h₁, h₂⟩ := collapseToOnePoint_isRelHomeomorph A
  rw [← cohomologyFG_iff_of_relHomeomorph (continuous_collapseToOnePoint hA) isClosed_singleton
    h₁ h₂, collapseToOnePoint_preimage_infty]

end Cech

end TopComb
