module

public import CombinatorialAlgebraicTopology.Chapter6.Section4Retracts
public import TauCeti.Topology.Homotopy.Extension.DeformationRetract
public import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel
public import TauCeti.Topology.Homotopy.Extension.NDRPair

/-!
# Chapter 7, Section 4: homotopy equivalences relative to a subspace

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 7.4, pp. 107–110: Definition 7.13, Theorem
7.14 and Corollary 7.15.

A common subspace of `X` and `Y` is given by a subspace `A` of `X`, a subspace `B` of `Y` and a
homeomorphism `e` from `A` to `B`; it takes the place of the identity of the common subspace.
-/

@[expose] public section

open Set Topology TauCeti
open scoped ContinuousMap unitInterval

universe u v

namespace CombinatorialAlgebraicTopology

/-- **Definition 7.13** (p. 107). Let the subspaces `A` of `X` and `B` of `Y` be identified by the
homeomorphism `e`. A continuous map `f : X → Y` that restricts to `e` on `A` is a homotopy
equivalence relative to `A` if there is a continuous map `g : Y → X` such that `g` restricts to the
inverse of `e` on `B`, the identity of `X` is homotopic to `g ∘ f` relative to `A`, and the identity
of `Y` is homotopic to `f ∘ g` relative to `B`. -/
def IsHomotopyEquivalenceRel {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) (f : C(X, Y)) : Prop :=
  (∀ a : A, f a = e a) ∧ ∃ g : C(Y, X), (∀ b : B, g b = e.symm b) ∧
    (ContinuousMap.id X).HomotopicRel (g.comp f) A ∧
    (ContinuousMap.id Y).HomotopicRel (f.comp g) B

/-- A homotopy from the identity of `Z` to `φ` relative to `S`, as a map of `Z × I`. -/
private theorem homotopicRel_id_iff {Z : Type u} [TopologicalSpace Z] (S : Set Z) (φ : C(Z, Z)) :
    (ContinuousMap.id Z).HomotopicRel φ S ↔ ∃ H : C(Z × I, Z), (∀ z, H (z, 0) = z) ∧
      (∀ z, H (z, 1) = φ z) ∧ ∀ s ∈ S, ∀ t, H (s, t) = s :=
  ⟨fun ⟨F⟩ => ⟨F.toContinuousMap.comp ContinuousMap.prodSwap, F.apply_zero, F.apply_one,
    fun _ hs t => F.eq_fst t hs⟩, fun ⟨H, h₀, h₁, h⟩ =>
    ⟨⟨⟨H.comp ContinuousMap.prodSwap, h₀, h₁⟩, fun t s hs => h s hs t⟩⟩⟩

/-- **Definition 7.13** (p. 107), with the homotopies written as maps of `X × I` and `Y × I`: they
keep all points of the common subspace fixed. -/
theorem definition_7_13 {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) (f : C(X, Y)) (hf : ∀ a : A, f a = e a) :
    IsHomotopyEquivalenceRel e f ↔ ∃ g : C(Y, X), (∀ b : B, g b = e.symm b) ∧
      (∃ H : C(X × I, X), (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = g (f x)) ∧
        ∀ a ∈ A, ∀ t, H (a, t) = a) ∧
      ∃ H : C(Y × I, Y), (∀ y, H (y, 0) = y) ∧ (∀ y, H (y, 1) = f (g y)) ∧
        ∀ b ∈ B, ∀ t, H (b, t) = b := by
  exact (and_iff_right hf).trans (exists_congr fun g =>
    and_congr_right fun _ =>
    and_congr (homotopicRel_id_iff A (g.comp f)) (homotopicRel_id_iff B (f.comp g)))

/-- **Theorem 7.14** (p. 107). Let `(X, A)` and `(Y, A)` be NDR-pairs, and let `f : X → Y` be a
continuous map that is a homotopy equivalence and that restricts to the identity on `A`. Then `f` is
a homotopy equivalence relative to `A`. -/
theorem theorem_7_14 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (N : NDRPair A) (M : NDRPair B) (e : A ≃ₜ B) (f : C(X, Y))
    (hf : ∃ h : X ≃ₕ Y, h.toFun = f) (hfe : ∀ a : A, f a = e a) :
    IsHomotopyEquivalenceRel e f := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨g, hg, h₁, h₂⟩ := N.hasHomotopyExtensionProperty.exists_inverse_homotopicRel
    M.hasHomotopyExtensionProperty h e hfe
  exact ⟨hfe, g, hg, h₁.symm, h₂.symm⟩

/-- **Corollary 7.15** (p. 110), subspace retraction. If `(X, A)` is an NDR-pair, then the inclusion
of `A` in `X` is a homotopy equivalence if and only if `A` is a strong deformation retract of
`X`. -/
theorem corollary_7_15 {X : Type u} [TopologicalSpace X] {A : Set X} (N : NDRPair A) :
    (∃ e : A ≃ₕ X, e.toFun = ContinuousMap.subtypeVal A) ↔
      ∃ r : C(X, A), IsStrongDeformationRetraction r := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨r, -, h⟩ := N.hasHomotopyExtensionProperty.exists_strong_deformation_retraction e.invFun
      (he ▸ e.left_inv) (he ▸ e.right_inv)
    exact ⟨r, h.symm⟩
  · rintro ⟨r, hr⟩
    obtain ⟨e, -, he⟩ := (definition_6_12 r).2.2.2 ((definition_6_12 r).2.2.1 hr)
    exact ⟨e.symm, he⟩

end CombinatorialAlgebraicTopology
