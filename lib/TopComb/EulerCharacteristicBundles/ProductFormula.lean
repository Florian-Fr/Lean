module

public import TopComb.EulerCharacteristicBundles.UniverseChange
public import TopComb.EulerCharacteristic.SingularComparison

@[expose] public section

/-!
# The product formula for Euler characteristics in every universe

`χ(X × Y) = χ(X) χ(Y)` for compact Euclidean neighbourhood retracts is proved in
`TopComb.EulerCharacteristic.SingularComparison` for spaces in the lowest universe, by comparison
with singular cohomology. A Euclidean neighbourhood retract is homeomorphic to a subspace of some
`ℝᴺ`, and Čech cohomology does not depend on the universe (`Cech.cohomologyEquivOfHomeomorph`), so
the formula holds for spaces in all universes (`IsENR.eulerChar_prod_univ`). The version for
pairs is `IsENR.eulerChar_prod_pair`: `χ(X × Y, A × Y) = χ(X, A) χ(Y)`.
-/

noncomputable section

open Set Topology CategoryTheory

universe u v w

namespace TopComb

namespace Cech

section Universes

variable {X : Type u} {X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] (e : X' ≃ₜ X)
  {R : Type v} [CommRing R] {A : Set X} {B : Set X'} (h : e ⁻¹' A = B)

/-- **Čech cohomology of homeomorphic pairs**, for spaces in any two universes. -/
def cohomologyEquivOfHomeomorph {M : ModuleCat.{max u v} R} {M' : ModuleCat.{max w v} R}
    (τ : M ≃ₗ[R] M') (n : ℕ) :
    cohomology PUnit.{1} X' B M' n ≃ₗ[R] cohomology PUnit.{1} X A M n :=
  let N : ModuleCat.{max (max u w) v} R := ModuleCat.of R (ULift.{max u w v} M)
  let σ : M ≃ₗ[R] N := ULift.moduleEquiv.symm
  let e₁ : ULift.{max u w} X ≃ₜ X := Homeomorph.ulift
  let e₂ : ULift.{max u w} X ≃ₜ X' := e₁.trans e.symm
  have h₂ : e₂ ⁻¹' B = e₁ ⁻¹' A := by
    subst h
    exact congrArg (fun f : ULift.{max u w} X → X => f ⁻¹' A)
      (funext fun x => e.apply_symm_apply (e₁ x))
  (cohomologyEquivOfUniv.{w, v, u} e₂ h₂ (τ.symm.trans σ) n).symm.trans
    (cohomologyEquivOfUniv.{u, v, w} e₁ rfl σ n)

include e h in
/-- **The Euler characteristic does not depend on the universe**: homeomorphic pairs have the same
Euler characteristic. -/
theorem eulerChar_eq_of_homeomorph_univ : eulerChar X' B = eulerChar X A :=
  finsum_congr fun i => by
    rw [(cohomologyEquivOfHomeomorph e h (M := intCoeff.{u}) (M' := intCoeff.{w})
      (ULift.moduleEquiv.trans ULift.moduleEquiv.symm) i).finrank_eq]

include e h in
/-- Homeomorphic pairs in any two universes are of finite type together. -/
theorem cohomologyFG_of_homeomorph_univ (hX : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG X' B intCoeff.{w} := by
  have E := cohomologyEquivOfHomeomorph e h (M := intCoeff.{u}) (M' := intCoeff.{w})
      (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)
  obtain ⟨h₁, d, hd⟩ := hX
  refine ⟨fun i => ?_, d, fun i hi => ?_⟩
  · have := h₁ i
    exact Module.Finite.equiv (E i).symm
  · have := hd i hi
    exact (E i).toEquiv.subsingleton

end Universes

end Cech

open Cech

namespace IsENR

/-- A Euclidean neighbourhood retract is homeomorphic to one in the lowest universe. -/
theorem exists_homeomorph_type {X : Type u} [TopologicalSpace X] (h : IsENR X) :
    ∃ (Z : Type) (_ : TopologicalSpace Z), IsENR Z ∧ Nonempty (X ≃ₜ Z) := by
  have key : ∃ (Z : Type) (_ : TopologicalSpace Z), Nonempty (X ≃ₜ Z) := by
    rcases h with h | ⟨N, e, U, r, he, -⟩
    · exact ⟨Empty, inferInstance, ⟨Homeomorph.empty⟩⟩
    · exact ⟨range e, inferInstance, ⟨he.toHomeomorph⟩⟩
  obtain ⟨Z, _, ⟨e⟩⟩ := key
  exact ⟨Z, _, h.of_homeomorph e, ⟨e⟩⟩

variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The product formula for Euler characteristics**: `χ(X × Y) = χ(X) χ(Y)` for compact Euclidean
neighbourhood retracts in any universes. -/
theorem eulerChar_prod_univ [CompactSpace X] [CompactSpace Y] (hX : IsENR X) (hY : IsENR Y) :
    eulerChar (X × Y) ∅ = eulerChar X ∅ * eulerChar Y ∅ := by
  obtain ⟨X₀, _, hX₀, ⟨e⟩⟩ := hX.exists_homeomorph_type
  obtain ⟨Y₀, _, hY₀, ⟨f⟩⟩ := hY.exists_homeomorph_type
  have := e.compactSpace
  have := f.compactSpace
  rw [eulerChar_eq_of_homeomorph_univ e (A := ∅) preimage_empty,
    eulerChar_eq_of_homeomorph_univ f (A := ∅) preimage_empty,
    eulerChar_eq_of_homeomorph_univ (e.prodCongr f) (A := ∅) preimage_empty,
    hX₀.eulerChar_prod hY₀]

/-- The product `A × Y` as a subspace of `X × Y`. -/
def _root_.TopComb.prodUnivHomeomorph (A : Set X) (Y : Type w) [TopologicalSpace Y] :
    ↥(A ×ˢ (univ : Set Y)) ≃ₜ ↥A × Y :=
  (Homeomorph.Set.prod A univ).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Y))

/-- **The product formula for pairs**: `(X × Y, A × Y)` is of finite type and
`χ(X × Y, A × Y) = χ(X, A) χ(Y)` for compact Euclidean neighbourhood retracts `X`, `Y` and a closed
subspace `A` which is one as well. -/
theorem eulerChar_prod_pair [CompactSpace X] [CompactSpace Y] (hX : IsENR X) (hY : IsENR Y)
    {A : Set X} (hAc : IsClosed A) (hA : IsENR ↥A) :
    CohomologyFG (X × Y) (A ×ˢ univ) intCoeff ∧
      eulerChar (X × Y) (A ×ˢ univ) = eulerChar X A * eulerChar Y ∅ := by
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hAc.isCompact
  have h₁ : IsENR ↥(A ×ˢ (univ : Set Y)) :=
    (hA.prod hY).of_homeomorph (prodUnivHomeomorph A Y).symm
  refine ⟨(hX.prod hY).cohomologyFG_pair (hAc.prod isClosed_univ) h₁, ?_⟩
  rw [(hX.prod hY).eulerChar_pair (hAc.prod isClosed_univ) h₁, hX.eulerChar_pair hAc hA,
    eulerChar_eq_of_homeomorph (prodUnivHomeomorph A Y) (B := ∅) preimage_empty,
    hX.eulerChar_prod_univ hY, hA.eulerChar_prod_univ hY, sub_mul]

end IsENR

end TopComb
