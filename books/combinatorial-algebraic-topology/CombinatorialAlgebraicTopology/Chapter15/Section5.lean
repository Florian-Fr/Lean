module

public import TopComb.Nerve.OpenGluing
public import TopComb.Nerve.UpperFiber

/-!
# Chapter 15, Section 5: gluing spaces

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 15.5, pp. 271–273: the gluing lemma for
subcomplexes, for cofibrations and for coverings by finitely many spaces, and the Quillen lemma.

For a map `f : X → Y` and subsets `S ⊆ X`, `T ⊆ Y`, the statement `IsHomotopyEquivOn f S T` says
that `f` restricts to a homotopy equivalence `S → T`; in particular `f` maps `S` into `T`. That the
inclusion of a subset `S` of `X` is a cofibration is `TauCeti.HasHomotopyExtensionProperty S`; for
subsets `A` and `B` of `X`, the subset `A ∩ B` of the space `A` is `Subtype.val ⁻¹' B : Set A`.
-/

@[expose] public section

open AbstractSimplicialComplex Set TopComb Topology TauCeti TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u v

/-! ### The gluing lemma -/

section Gluing

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {f : C(X, Y)}

/-- **Remark 15.26** (p. 271), the first statement: the gluing lemma for CW complexes `X = A ∪ B`
and `Y = C ∪ D` and subcomplexes `A`, `B`, `C`, `D`. If the map `f : X → Y` restricts to homotopy
equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then `f` is a homotopy equivalence. -/
theorem remark_15_26 [T2Space X] [CWComplex (univ : Set X)] [T2Space Y] [CWComplex (univ : Set Y)]
    {A B : RelCWComplex.Subcomplex (univ : Set X)} {C D : RelCWComplex.Subcomplex (univ : Set Y)}
    (hX : (A : Set X) ∪ B = univ) (hY : (C : Set Y) ∪ D = univ) (hA : IsHomotopyEquivOn f A C)
    (hB : IsHomotopyEquivOn f B D) (hAB : IsHomotopyEquivOn f (A ∩ B : Set X) (C ∩ D : Set Y)) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_two_subcomplexes hX hY hA hB hAB

/-- **Remark 15.26** (p. 271), the second statement: the gluing lemma for cofibrations. Let `A` and
`B` be closed in `X = A ∪ B`, let `C` and `D` be closed in `Y = C ∪ D`, and let the inclusions
`A ∩ B → A` and `C ∩ D → C` be cofibrations. If the map `f : X → Y` restricts to homotopy
equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then `f` is a homotopy equivalence. -/
theorem remark_15_26_cofibrations {A B : Set X} {C D : Set Y} (hX : A ∪ B = univ)
    (hY : C ∪ D = univ) (hAc : IsClosed A) (hBc : IsClosed B) (hCc : IsClosed C) (hDc : IsClosed D)
    (hABcof : HasHomotopyExtensionProperty (Subtype.val ⁻¹' B : Set A))
    (hCDcof : HasHomotopyExtensionProperty (Subtype.val ⁻¹' D : Set C))
    (hA : IsHomotopyEquivOn f A C) (hB : IsHomotopyEquivOn f B D)
    (hAB : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_union_eq_univ hX hY hAc hBc hCc hDc hABcof hCDcof hA hB hAB

variable {ι : Type*} [Finite ι]

/-- **Remark 15.27** (p. 271): the gluing lemma for finite open coverings of normal spaces. If the
map `f : X → Y` restricts to a homotopy equivalence `⋂ i ∈ J, A i → ⋂ i ∈ J, C i` for every nonempty
set `J` of indices, then `f` is a homotopy equivalence. -/
theorem remark_15_27 [NormalSpace X] [NormalSpace Y] {A : ι → Set X} {C : ι → Set Y}
    (hA : ∀ i, IsOpen (A i)) (hC : ∀ i, IsOpen (C i)) (hX : ⋃ i, A i = univ) (hY : ⋃ i, C i = univ)
    (hf : ∀ J : Finset ι, J.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ J, A i) (⋂ i ∈ J, C i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  Nerve.exists_homotopyEquiv_of_isOpen_cover hA hC hX hY hf

/-- **Remark 15.27** (p. 271) for the coverings of Remark 15.26: the gluing lemma for CW complexes
that are covered by finitely many subcomplexes. -/
theorem remark_15_27_subcomplexes [T2Space X] [CWComplex (univ : Set X)] [T2Space Y]
    [CWComplex (univ : Set Y)] {A : ι → RelCWComplex.Subcomplex (univ : Set X)}
    {C : ι → RelCWComplex.Subcomplex (univ : Set Y)} (hX : ⋃ i, (A i : Set X) = univ)
    (hY : ⋃ i, (C i : Set Y) = univ)
    (hf : ∀ J : Finset ι, J.Nonempty →
      IsHomotopyEquivOn f (⋂ i ∈ J, (A i : Set X)) (⋂ i ∈ J, (C i : Set Y))) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_subcomplexes hX hY hf

/-- **Remark 15.27** (p. 271) for the coverings of Remark 15.26: the gluing lemma for finite closed
coverings such that the inclusions of all finite intersections of at least one member are
cofibrations. -/
theorem remark_15_27_cofibrations {A : ι → Set X} {C : ι → Set Y} (hX : ⋃ i, A i = univ)
    (hY : ⋃ i, C i = univ) (hAc : ∀ i, IsClosed (A i)) (hCc : ∀ i, IsClosed (C i))
    (hA : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i))
    (hC : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, C i))
    (hf : ∀ J : Finset ι, J.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ J, A i) (⋂ i ∈ J, C i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_iUnion_eq_univ hX hY hAc hCc hA hC hf

end Gluing

/-- The formula in **Remark 15.27** (p. 271):
`Aₙ ∩ (A₁ ∪ ⋯ ∪ Aₙ₋₁) = (Aₙ ∩ A₁) ∪ ⋯ ∪ (Aₙ ∩ Aₙ₋₁)`. -/
theorem remark_15_27_formula {X : Type*} {n : ℕ} (A : Fin (n + 1) → Set X) :
    A (Fin.last n) ∩ ⋃ i : Fin n, A i.castSucc = ⋃ i : Fin n, A (Fin.last n) ∩ A i.castSucc :=
  inter_iUnion _ _

/-! ### The Quillen lemma -/

/-- **Theorem 15.28** (Quillen lemma, p. 272). Let `φ : P → Q` be an order-preserving map to a
finite poset `Q` such that the complex `Δ(φ⁻¹(Q_{≥x}))` is contractible for every `x ∈ Q`. Then the
induced map `Δ(φ) : Δ(P) → Δ(Q)` is a homotopy equivalence. The poset `P` may be infinite. -/
theorem theorem_15_28 {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite Q] [DecidableEq P]
    [DecidableEq Q] (φ : P →o Q)
    (h : ∀ x : Q, ContractibleSpace (orderComplex {p : P // x ≤ φ p}).Realization) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex Q).Realization,
      e.toFun = (orderComplexMap φ).realizationMap :=
  Nerve.exists_homotopyEquiv_orderComplexMap_of_ge φ h

end CombinatorialAlgebraicTopology
