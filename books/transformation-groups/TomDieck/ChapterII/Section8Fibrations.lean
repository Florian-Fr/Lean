module

public import TopComb.EulerCharacteristicFibrations.CellPairs

/-!
# Chapter II, (8.13), Exercise 4: fibrations

T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 4, p. 160: let `F : (X, A) → (Y, B)` be a
map between compact ENRs with `F(X ∖ A) = Y ∖ B`, such that `F : X ∖ A → Y ∖ B` is a fibration whose
typical fibre `Z` is a compact ENR. Then `χ(X, A) = χ(Z) χ(Y, B)`, and `χ_c(X ∖ A)` exists and is
equal to `χ(X, A)`.

This file treats the pairs `(Y, B)` for which `Y` is obtained from the closed set `B` by adding
finitely many open cells (`TopComb.IsCellExtension`), for instance finite relative CW-complexes.
There is no hypothesis on a structure group: `F` is any Hurewicz fibration over `Y ∖ B` with fibres
homotopy equivalent to `Z`, or any fibre bundle over `Y ∖ B` with fibre `Z`. The spaces `X`, `Y` are
compact Hausdorff spaces, and no hypothesis on `X`, `A` and `B` is needed besides `A = F⁻¹(B)`,
which follows from `F(A) ⊆ B` and `F(X ∖ A) = Y ∖ B`.

`χ` is the Euler characteristic `TopComb.Cech.eulerChar` in Čech cohomology, `χ_c(X ∖ A)` that of
the one-point compactification of `X ∖ A` relative to the point at infinity.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb TauCeti

universe u

namespace TomDieck

variable {X Y Z : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z]

/-- **Exercise 4** of II (8.13) (p. 160), the product formula, for fibrations. Let `F : X → Y` be a
map of compact Hausdorff spaces and `A = F⁻¹(B)` for a closed set `B ⊆ Y`, where `Y` is obtained
from `B` by adding finitely many open cells. Suppose that `F : X ∖ A → Y ∖ B` is a fibration whose
fibres are homotopy equivalent to the compact ENR `Z`. Then `Ȟ*(X, A)` and `Ȟ*(Y, B)` are finitely
generated and `χ(X, A) = χ(Z) χ(Y, B)`. -/
theorem exercise_II_8_13_4_fibration (hZ : IsENR Z) (F : C(X, Y)) {A : Set X} {B : Set Y}
    (hB : IsClosed B) (hA : A = F ⁻¹' B) (hF : IsHurewiczFibration.{u} (Bᶜ.restrictPreimage F))
    (hFZ : ∀ y ∉ B, Nonempty (ContinuousMap.HomotopyEquiv {x // F x = y} Z))
    (hY : IsCellExtension B univ) :
    Cech.CohomologyFG X A Cech.intCoeff.{u} ∧ Cech.CohomologyFG Y B Cech.intCoeff.{u} ∧
      Cech.eulerChar X A = Cech.eulerChar Z ∅ * Cech.eulerChar Y B := by
  subst hA
  exact Cech.eulerChar_of_isHurewiczFibration hZ F hB hF hFZ hY

/-- **Exercise 4** of II (8.13) (p. 160), the product formula, for fibre bundles without a
hypothesis on the structure group: `F : X ∖ A → Y ∖ B` is locally trivial with typical fibre the
compact ENR `Z`, and `Y` is a compact metrizable space obtained from the closed set `B` by adding
finitely many open cells. Then `χ(X, A) = χ(Z) χ(Y, B)`. -/
theorem exercise_II_8_13_4_bundle [TopologicalSpace.MetrizableSpace Y] (hZ : IsENR Z)
    (F : C(X, Y)) {A : Set X} {B : Set Y} (hB : IsClosed B) (hA : A = F ⁻¹' B)
    (hF : ∀ y : ↥Bᶜ, ∃ e : Bundle.Trivialization Z (Bᶜ.restrictPreimage F), y ∈ e.baseSet)
    (hY : IsCellExtension B univ) :
    Cech.CohomologyFG X A Cech.intCoeff.{u} ∧ Cech.CohomologyFG Y B Cech.intCoeff.{u} ∧
      Cech.eulerChar X A = Cech.eulerChar Z ∅ * Cech.eulerChar Y B := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  refine exercise_II_8_13_4_fibration hZ F hB hA (isHurewiczFibration_restrictPreimage_compl hF)
    (fun y hy ↦ ?_) hY
  obtain ⟨e, he⟩ := hF ⟨y, hy⟩
  let a : {x // F x = y} ≃ₜ (Bᶜ.restrictPreimage F ⁻¹' {⟨y, hy⟩}) :=
    { toFun := fun x ↦ ⟨⟨x.1, by rw [mem_preimage, x.2]; exact hy⟩, Subtype.ext x.2⟩
      invFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(a.trans (e.preimageSingletonHomeomorph he)).toHomotopyEquiv⟩

/-- **Exercise 4** of II (8.13) (p. 160), the Euler characteristic with compact support, for the
fibrations of `exercise_II_8_13_4_fibration`: the cohomology of `X ∖ A` with compact support is
finitely generated, `χ(X, A) = χ_c(X ∖ A) = χ(Z) χ_c(Y ∖ B)`, and `χ_c(X ∖ A)` can be computed with
coefficients in the field `𝔽_p`. -/
theorem exercise_II_8_13_4_fibration_compactSupport (hZ : IsENR Z) (F : C(X, Y)) {A : Set X}
    {B : Set Y} (hB : IsClosed B) (hA : A = F ⁻¹' B)
    (hF : IsHurewiczFibration.{u} (Bᶜ.restrictPreimage F))
    (hFZ : ∀ y ∉ B, Nonempty (ContinuousMap.HomotopyEquiv {x // F x = y} Z))
    (hY : IsCellExtension B univ) :
    Cech.CohomologyFG (OnePoint ↥Aᶜ) {OnePoint.infty} Cech.intCoeff.{u} ∧
      Cech.eulerChar X A = Cech.eulerChar (OnePoint ↥Aᶜ) {OnePoint.infty} ∧
      Cech.eulerChar (OnePoint ↥Aᶜ) {OnePoint.infty} =
        Cech.eulerChar Z ∅ * Cech.eulerChar (OnePoint ↥Bᶜ) {OnePoint.infty} ∧
      ∀ (p : ℕ) [Fact p.Prime], Cech.eulerChar X A = gradedEulerChar (ZMod p) (fun j ↦
        (Cech.cohomology PUnit.{1} (OnePoint ↥Aᶜ) {OnePoint.infty}
          (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have hAc : IsClosed A := hA ▸ hB.preimage F.continuous
  obtain ⟨h₁, -, h₃⟩ := exercise_II_8_13_4_fibration hZ F hB hA hF hFZ hY
  have h := (Cech.cohomologyFG_compactification_iff hAc).2 h₁
  have h' := Cech.eulerChar_compactification hAc
  exact ⟨h, h', by rw [← h', h₃, Cech.eulerChar_compactification hB],
    fun p _ ↦ h'.trans (Cech.eulerChar_eq_mod p h)⟩

/-- The base pairs of `exercise_II_8_13_4_fibration` include the finite relative CW-complexes
`(Y, B)`. -/
theorem exercise_II_8_13_4_relCWComplex {Y : Type u} [TopologicalSpace Y] [T2Space Y] {B : Set Y}
    [Topology.RelCWComplex (univ : Set Y) B] [Topology.RelCWComplex.Finite (univ : Set Y)] :
    IsCellExtension B (univ : Set Y) :=
  .of_relCWComplex _

end TomDieck
