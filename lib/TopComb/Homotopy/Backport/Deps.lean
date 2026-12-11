/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair.Quotient
public import TauCeti.Topology.Homotopy.Cube.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere

/-!
# Backport: two lemmas of Tau Ceti HEAD missing at the pin

Copied verbatim from Tau Ceti `a76c352b` (2026-12-09), Apache-2.0, for the backport of the sphere
suspension (`TopComb.Homotopy.Backport.SphereReducedSuspension`):

* `TopPair.compactSpace_ofSubset_fst`, from `TauCeti/Topology/Category/TopPair.lean`;
* `TopPair.compactSpace_ordinaryPairQuotient`, `TopPair.ordinaryPairQuotientDesc_bijective`,
  `TopPair.ordinaryPairQuotientHomeomorph` and its two `simp` lemmas, from
  `TauCeti/Topology/Category/TopPair/Quotient.lean` (section `Homeomorph`);
* `Cube.snoc_mem_boundary_iff`, from `TauCeti/Topology/Homotopy/Cube/Basic.lean`;
* `TauCeti.sphereGenLoopClass` and `TauCeti.sphereGenLoopClass_def`, from
  `TauCeti/AlgebraicTopology/Sphere/CubeQuotient.lean`;
* `TauCeti.orderOf_sphereGenLoopClass`, from
  `TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Sphere.lean`.

One adaptation to the pin's Mathlib, in `SphereSuspension`: `Homeomorph.toContinuousMap` and
`Homeomorph.coe_toContinuousMap` (HEAD) are written as the coercion `(e : C(_, _))` and
`ContinuousMap.coe_ofClass`.

A Tau Ceti version that has these lemmas makes this file unnecessary.

## The backport as a whole

The directory `lib/TopComb/Homotopy/Backport/` holds Tau Ceti HEAD's reduced suspension, suspension
homomorphism, sphere suspension and stable stems, copied from Tau Ceti `a76c352b` (Apache-2.0) so
that the library's code is written against Tau Ceti's names and conventions, and a later version
bump is definitional. Declarations keep their Tau Ceti names and namespaces for that reason.
Adaptations, all forced by the older Mathlib/Tau Ceti of the pin:

* imports of the backported modules point to `TopComb.Homotopy.Backport.*`;
* `SphereReducedSuspension` and `StableStem` additionally import this file;
* in `SphereSuspension`, `Homeomorph.toContinuousMap` and `Homeomorph.coe_toContinuousMap` are
  replaced by the coercion `(e : C(_, _))` and `ContinuousMap.coe_ofClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

universe u v

namespace TopPair

/-- The ambient space of the pair `(T, B)` is `T`, so it is compact when `T` is. It is stated
for `TopCat.of T`, so that instance search finds it for a concrete space `T`. -/
instance compactSpace_ofSubset_fst {T : Type u} [TopologicalSpace T] [CompactSpace T]
    (A : Set (TopCat.of T)) : CompactSpace (ofSubset A).fst :=
  ‹CompactSpace T›

section Homeomorph

variable (P : TopPair.{u})

/-- The pointed quotient of a pair with compact ambient space is compact. -/
instance compactSpace_ordinaryPairQuotient [CompactSpace P.fst] :
    CompactSpace P.ordinaryPairQuotient :=
  P.isQuotientMap_ordinaryPairQuotient.surjective.compactSpace
    P.isQuotientMap_ordinaryPairQuotient.continuous

variable {Y : TopCat.{u}} (f : P.fst ⟶ Y) (y : Y)

/-- **A map recognizing the pointed quotient is bijective.** If `f` sends exactly the subspace to
`y`, is injective off the subspace and reaches every point other than `y`, then the map it induces
from the pointed quotient, sending the basepoint to `y`, is bijective. When the subspace is empty,
`y` is the point that `f` misses. -/
theorem ordinaryPairQuotientDesc_bijective (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) :
    Function.Bijective (P.ordinaryPairQuotientDesc f y fun b ↦ (hy _).2 ⟨b, rfl⟩) := by
  set g := P.ordinaryPairQuotientDesc f y fun b ↦ (hy _).2 ⟨b, rfl⟩
  have hgπ (x : P.fst) : g (P.ordinaryPairQuotientπ x) = f x :=
    ordinaryPairQuotientπ_desc_apply _ _ _ _ x
  have hgb : g P.ordinaryPairQuotientBasepoint = y := ordinaryPairQuotientDesc_basepoint _ _ _ _
  -- Every point of the quotient is the image of a point off the subspace, or the basepoint.
  have key (z : P.ordinaryPairQuotient) :
      (∃ x ∉ Set.range P.map, P.ordinaryPairQuotientπ x = z) ∨
        z = P.ordinaryPairQuotientBasepoint := by
    rcases P.exists_ordinaryPairQuotientπ_or_eq_basepoint z with ⟨x, rfl⟩ | h
    · by_cases hx : x ∈ Set.range P.map
      · exact Or.inr ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).2 hx)
      · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr h
  refine ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
  · rcases key z with ⟨x, hx, rfl⟩ | rfl <;> rcases key w with ⟨x', hx', rfl⟩ | rfl
    · rw [hgπ, hgπ] at h
      rw [hinj x x' hx h]
    · rw [hgπ, hgb] at h
      exact absurd ((hy x).1 h) hx
    · rw [hgπ, hgb] at h
      exact absurd ((hy x').1 h.symm) hx'
    · rfl
  · by_cases hz : z = y
    · exact ⟨_, hgb.trans hz.symm⟩
    · obtain ⟨x, rfl⟩ := hsurj z hz
      exact ⟨_, hgπ x⟩

variable [CompactSpace P.fst] [T2Space Y]

/-- **Recognizing a pointed quotient.** Let `(X, B)` be a pair with `X` compact and let
`f : X → Y` be a continuous map to a Hausdorff space which sends exactly `B` to `y`, is injective
off `B`, and reaches every point other than `y`. Then `f` induces a homeomorphism from the
pointed quotient `X / B` onto `Y`, sending the basepoint to `y`
(`TopPair.ordinaryPairQuotientHomeomorph_π`,
`TopPair.ordinaryPairQuotientHomeomorph_basepoint`). When `B` is empty, `Y` is `X` with the
added point `y`. -/
def ordinaryPairQuotientHomeomorph (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) :
    P.ordinaryPairQuotient ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (P.ordinaryPairQuotientDesc_bijective f y hy hinj hsurj))
    (P.ordinaryPairQuotientDesc f y fun b ↦ (hy _).2 ⟨b, rfl⟩).hom.continuous

variable {f y}

/-- The homeomorphism recognizing the pointed quotient is `f` on the image of the ambient space. -/
@[simp]
lemma ordinaryPairQuotientHomeomorph_π (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) (x : P.fst) :
    P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj (P.ordinaryPairQuotientπ x) = f x :=
  ordinaryPairQuotientπ_desc_apply _ _ _ _ x

/-- The homeomorphism recognizing the pointed quotient sends the basepoint to `y`. -/
@[simp]
lemma ordinaryPairQuotientHomeomorph_basepoint (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) :
    P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj P.ordinaryPairQuotientBasepoint = y :=
  ordinaryPairQuotientDesc_basepoint _ _ _ _

end Homeomorph

end TopPair

open scoped Topology unitInterval in
/-- **Appending a last coordinate to a point of the cube.** The point `Fin.snoc y t` of
`I^(Fin (n + 1))` lies on its boundary exactly when `y` lies on the boundary of `I^(Fin n)` or `t`
is `0` or `1`. -/
theorem Cube.snoc_mem_boundary_iff {n : ℕ} {y : I^(Fin n)} {t : I} :
    (Fin.snoc y t : I^(Fin (n + 1))) ∈ Cube.boundary (Fin (n + 1)) ↔
      y ∈ Cube.boundary (Fin n) ∨ t = 0 ∨ t = 1 := by
  simp only [Cube.boundary, Set.mem_ofPred_eq, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last]

namespace TauCeti

open Metric

variable (n : ℕ)

/-- **The class `[ι] ∈ πₙ(Sⁿ)` of the tautological loop** `TauCeti.sphereGenLoop n`, the collapse
`Iⁿ → Sⁿ` of the boundary of the cube to the north pole. -/
def sphereGenLoopClass :
    HomotopyGroup (Fin n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) :=
  ⟦sphereGenLoop n⟧

theorem sphereGenLoopClass_def : sphereGenLoopClass n = ⟦sphereGenLoop n⟧ :=
  (rfl)

open CategoryTheory AlgebraicTopology in
/-- **The class `ιₙ₊₁` of the tautological loop has infinite order in `πₙ₊₁(Sⁿ⁺¹)`**: its
integral Hurewicz class is the image of `1` under an isomorphism `ℤ ≅ Hₙ₊₁(Sⁿ⁺¹; ℤ)`, so no
positive power of it is trivial. -/
theorem orderOf_sphereGenLoopClass : orderOf (sphereGenLoopClass (n + 1)) = 0 := by
  refine orderOf_eq_zero_iff'.2 fun m hm h ↦ hm.ne' ?_
  -- The Hurewicz class of `ιᵐ` is `m` times that of `ι`, which is injective on `ℤ`.
  have h' := congrArg (HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) n) h
  rw [HomotopyGroup.hurewicz_pow, HomotopyGroup.hurewicz_one, sphereGenLoopClass_def,
    HomotopyGroup.hurewicz_mk] at h'
  have h'' := congrArg (fun f ↦ f.hom (1 : ℤ)) h'
  simp only [ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    ← map_nsmul] at h''
  have hinj := ((ConcreteCategory.isIso_iff_bijective
    (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1)))).1 inferInstance).1
  simpa using hinj (a₁ := (m • 1 : ℤ)) (a₂ := 0) (h''.trans (map_zero _).symm)

end TauCeti

end
