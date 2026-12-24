module

public import CombinatorialAlgebraicTopology.Chapter6.Section4Retracts
public import TauCeti.Topology.Homotopy.Extension.Collapse
public import TauCeti.Topology.Homotopy.Extension.CWComplex
public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Homotopy.Extension.Pushout
public import TopComb.Homotopy.Cofibration

/-!
# Chapter 7, Section 3: collapsing a contractible subspace, and CW pairs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 7.3, pp. 105–107: Propositions 7.8, 7.10
and 7.11.

A CW pair `(X, A)` is a Hausdorff space `X` with a structure `CWComplex (Set.univ : Set X)` of
Mathlib together with a subcomplex `A`. The space `X ∪_f Y` is given by a pushout square of
topological spaces. Homotopies have the time as first coordinate.
-/

@[expose] public section

open CategoryTheory Set Topology Topology.RelCWComplex TauCeti TopComb
open scoped ContinuousMap unitInterval

universe u v

namespace CombinatorialAlgebraicTopology

/-- **Proposition 7.8** (p. 105). If `(X, A)` is an NDR-pair and `A` is contractible, then the
quotient map `q : X → X/A` is a homotopy equivalence. The quotient `X/A` is given by a quotient map
`q` that identifies two different points if and only if they both lie in `A`. -/
theorem proposition_7_8 {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    {A : Set X} (N : NDRPair A) [ContractibleSpace A] {q : C(X, Z)} (hq : IsQuotientMap q)
    (hqA : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A) : ∃ e : X ≃ₕ Z, ∀ x, e x = q x :=
  ⟨N.hasHomotopyExtensionProperty.collapseHomotopyEquiv hq hqA,
    HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply _ hq hqA⟩

section CWPairs

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

private theorem hasHomotopyExtensionProperty_subcomplex (A : Subcomplex (univ : Set X)) :
    HasHomotopyExtensionProperty (A : Set X) := by
  have h := A.hasHomotopyExtensionProperty.image (Homeomorph.Set.univ X)
  have h' : Homeomorph.Set.univ X '' (Subtype.val ⁻¹' (A : Set X)) = A := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, mem_univ x⟩, hx, rfl⟩⟩
  rwa [h'] at h

/-- **Proposition 7.10** (p. 106). Let `(X, A)` be a CW pair. Then there is a strong deformation
retraction of the cylinder of `X` onto its subspace `X × {0} ∪ A × I`, and the inclusion of `A` in
`X` is a cofibration. -/
theorem proposition_7_10 (A : Subcomplex (univ : Set X)) :
    (∃ r : C(I × X, {p : I × X | p.1 = 0 ∨ p.2 ∈ (A : Set X)}), IsStrongDeformationRetraction r) ∧
      IsCofibration (ContinuousMap.subtypeVal (A : Set X)) := by
  have h := hasHomotopyExtensionProperty_subcomplex A
  refine ⟨?_, isCofibration_subtypeVal_iff.2 h⟩
  obtain ⟨N⟩ := nonempty_ndrPair_iff.2 ⟨A.closed, h⟩
  have hs : {p : I × X | p.1 = 0 ∨ p.2 ∈ (A : Set X)} = cylinderExtensionDomain (A : Set X) :=
    Set.ext fun _ => mem_cylinderExtensionDomain_iff.symm
  rw [hs]
  exact ⟨N.cylinderRetraction, ⟨N.cylinderHomotopyRel.symm⟩⟩

/-- **Proposition 7.11** (p. 106). Let `(X, A)` be a CW pair, and let `f, g : A → Y` be homotopic
continuous maps to a space `Y`. Then the spaces `X ∪_f Y` and `X ∪_g Y` are homotopy equivalent. The
homotopy equivalence is the identity on `Y`. -/
theorem proposition_7_11 (A : Subcomplex (univ : Set X)) {Y P Q : TopCat.{u}}
    {f g : TopCat.of (A : Set X) ⟶ Y} {j : TopCat.of X ⟶ P} {k : Y ⟶ P} {j' : TopCat.of X ⟶ Q}
    {k' : Y ⟶ Q}
    (hf : IsPushout (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set X))) f j k)
    (hg : IsPushout (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set X))) g j' k')
    (hfg : f.hom.Homotopic g.hom) : ∃ e : P ≃ₕ Q, ∀ y, e (k y) = k' y := by
  obtain ⟨H⟩ := hfg
  have hA : range (ContinuousMap.subtypeVal (A : Set X)) = (A : Set X) := Subtype.range_coe
  obtain ⟨φ, ψ, h₁, -, h₂, h₃⟩ := hf.exists_homotopicRel_id_of_homotopy hg IsEmbedding.subtypeVal
    (by
      change HasHomotopyExtensionProperty (range (ContinuousMap.subtypeVal (A : Set X)))
      rw [hA]
      exact hasHomotopyExtensionProperty_subcomplex A) H
  exact ⟨⟨φ.hom, ψ.hom, h₂.homotopic, h₃.homotopic⟩, fun y => ConcreteCategory.congr_hom h₁ y⟩

end CWPairs

end CombinatorialAlgebraicTopology
