module

public import TauCeti.Topology.Homotopy.Extension.Collapse
public import TopComb.Homotopy.CofibrationGluing
public import TopComb.Homotopy.RelativeExtension
public import TopComb.Nerve.Polyhedron

/-!
# Contractible subcomplexes

* `TopComb.HomotopyLemmas.exists_homotopyEquiv_quotient_subcomplex` and
  `TopComb.HomotopyLemmas.exists_homotopyEquiv_quotient_poly`: the quotient map that collapses a
  contractible subcomplex of a CW complex, or of a simplicial complex, to a point is a homotopy
  equivalence.
* `TopComb.HomotopyLemmas.exists_homotopyEquiv_inclusion_sup`: if `A` and `A ∩ B` are contractible
  simplicial complexes, then the inclusion of `B` into `A ∪ B` is a homotopy equivalence.

The quotient space is given by a quotient map `q` that identifies two different points if and only
if both lie in the subcomplex. The complexes may be infinite. The underlying statement for a
subspace with the homotopy extension property is
`TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv`.

## References

* R. Brown, *Elements of Modern Topology*, McGraw-Hill, 1968.
* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Lemmas 10.2 and
  10.3.
-/

public section

open Set Topology Topology.RelCWComplex TauCeti AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.HomotopyLemmas

/-- **Collapsing a contractible subcomplex of a CW complex.** Let `A` be a contractible subcomplex
of the CW complex `X`, and let `q : X → Z` be the quotient map that identifies all points of `A`.
Then `q` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_quotient_subcomplex {X Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Z] {D : Set X} [RelCWComplex (univ : Set X) D]
    (A : Subcomplex (univ : Set X)) [ContractibleSpace (A : Set X)] {q : C(X, Z)}
    (hq : IsQuotientMap q) (hqA : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A) :
    ∃ e : X ≃ₕ Z, e.toFun = q :=
  ⟨(hasHomotopyExtensionProperty_subcomplex A).collapseHomotopyEquiv hq hqA,
    ContinuousMap.ext fun x =>
      (hasHomotopyExtensionProperty_subcomplex A).collapseHomotopyEquiv_apply hq hqA x⟩

variable {V : Type*}

/-- The polyhedron of a subcomplex of a simplicial complex has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_poly (K : AbstractSimplicialComplex V)
    (M : PreAbstractSimplicialComplex V) : HasHomotopyExtensionProperty (poly K M) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := V))
  let := realizationCWComplex K
  have h := hasHomotopyExtensionProperty_subcomplex (HomotopyExtension.supportSubcomplex K M)
  rwa [HomotopyExtension.coe_supportSubcomplex] at h

/-- **The contractible subcomplex lemma** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Lemma 10.2). Let `M` be a contractible subcomplex of the simplicial complex
`K`, and let `q` be the quotient map of `|K|` that identifies all points of `|M|`. Then `q` is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_quotient_poly {Z : Type*} [TopologicalSpace Z]
    (K : AbstractSimplicialComplex V) (M : PreAbstractSimplicialComplex V)
    [ContractibleSpace (poly K M)] {q : C(K.Realization, Z)} (hq : IsQuotientMap q)
    (hqM : ∀ x y, q x = q y ↔ x = y ∨ x ∈ poly K M ∧ y ∈ poly K M) :
    ∃ e : K.Realization ≃ₕ Z, e.toFun = q :=
  ⟨(hasHomotopyExtensionProperty_poly K M).collapseHomotopyEquiv hq hqM,
    ContinuousMap.ext fun x =>
      (hasHomotopyExtensionProperty_poly K M).collapseHomotopyEquiv_apply hq hqM x⟩

/-- **Attaching a contractible piece along a contractible intersection** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Lemma 10.3 (i)). Let `A` and `B` be simplicial complexes
on the same vertex set such that `A` and `A ∩ B` are contractible. Then the inclusion of `B` into
`A ∪ B` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_inclusion_sup (A B : PreAbstractSimplicialComplex V)
    [hA : ContractibleSpace (Nerve.Poly A)] [hAB : ContractibleSpace (Nerve.Poly (A ⊓ B))] :
    ∃ e : Nerve.Poly B ≃ₕ Nerve.Poly (A ⊔ B),
      ∀ x, (e x : (⊤ : AbstractSimplicialComplex V).Realization) = x := by
  have h := IsHomotopyEquivOn.union
    (f := ContinuousMap.id (⊤ : AbstractSimplicialComplex V).Realization)
    (A := poly ⊤ (A ⊓ B)) (B := poly ⊤ B) (C := poly ⊤ A) (D := poly ⊤ B)
    (Nerve.isClosed_poly_top _) (Nerve.isClosed_poly_top _) (Nerve.isClosed_poly_top _)
    (Nerve.isClosed_poly_top _) (Nerve.hasHomotopyExtensionProperty_support_mem B (A ⊓ B))
    (Nerve.hasHomotopyExtensionProperty_support_mem B A)
    (isHomotopyEquivOn_of_contractibleSpace _ (poly_mono _ inf_le_left))
    ⟨.refl _, fun _ => rfl⟩ (by
      rw [← poly_inf, ← poly_inf, inf_assoc, inf_idem]
      exact ⟨.refl _, fun _ => rfl⟩)
  rwa [← poly_sup, ← poly_sup, sup_eq_right.2 (inf_le_right : A ⊓ B ≤ B)] at h

end TopComb.HomotopyLemmas
