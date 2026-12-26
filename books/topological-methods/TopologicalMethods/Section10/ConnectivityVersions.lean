module

public import TopComb.ConnectedMaps.NerveTheorem
public import TopComb.Connectivity.NerveConn
public import TopComb.Index.Conn

/-!
# Section 10: the connectivity versions of the homotopy theorems

A. Björner, *Topological methods*, Lemma 10.3 (ii), Theorems 10.5 (ii), 10.6 (ii) and 10.10 and the
remarks on them, pp. 1848–1851.

A simplicial map from a simplicial complex `Δ` to a poset `P` is a simplicial map from `Δ` to the
order complex of `P`. The fiber `f⁻¹(P_{≥ x})` is the subcomplex of `Δ` that is induced on the
vertices `v` with `x ≤ f v`. The property `ConnGE X k` is `k`-connectedness for an integer `k`: a
space is `(-1)`-connected if it is nonempty, and there is no condition for `k ≤ -2`. Complexes,
posets and families of subcomplexes may be infinite. The maps on homotopy groups are the maps
`HomotopyGroup.map`; for `j ≥ 1` they are homomorphisms of groups.
-/

public section

open Set TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb
open TauCeti.AbstractSimplicialComplex TopComb.Nerve TopComb.ConnectedMaps
open Topology TopComb.CW

namespace TopologicalMethods

/-! ### Unions of two complexes -/

/-- **Lemma 10.3 (ii)** (gluing lemma, p. 1848), for all integers `k`: if `Δ₁` and `Δ₂` are
`k`-connected and `Δ₁ ∩ Δ₂` is `(k - 1)`-connected, then `Δ₁ ∪ Δ₂` is `k`-connected. -/
theorem lemma_10_3_ii_integers {V : Type*} (Δ₁ Δ₂ : PreAbstractSimplicialComplex V) {k : ℤ}
    (h₁ : ConnGE (Poly Δ₁) k) (h₂ : ConnGE (Poly Δ₂) k) (h : ConnGE (Poly (Δ₁ ⊓ Δ₂)) (k - 1)) :
    ConnGE (Poly (Δ₁ ⊔ Δ₂)) k := by
  rintro (_ | m) hm
  · obtain ⟨x⟩ := (h₁ 0 hm).1
    exact (isConnBelow_zero _).2 ⟨⟨x.1, Or.inl x.2⟩⟩
  · exact isConnBelow_poly_sup ⊤ (h₁ _ hm) (h₂ _ hm) (h m (by push_cast at hm; omega))

/-! ### The fiber theorem -/

/-- **Theorem 10.5 (ii)** (fiber theorem, p. 1849): let `f : Δ → P` be a simplicial map from a
simplicial complex to a poset such that all fibers `f⁻¹(P_{≥ x})` are `k`-connected. Then `Δ` is
`k`-connected if and only if `P` is `k`-connected. -/
theorem theorem_10_5_ii {V P : Type*} [PartialOrder P] [DecidableEq P]
    {Δ : AbstractSimplicialComplex V} (f : SimplicialMap Δ.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) {k : ℤ}
    (hf : ∀ x, ConnGE (Poly (fullSub Δ.toPreAbstractSimplicialComplex (f ⁻¹' Ici x))) k) :
    ConnGE Δ.Realization k ↔ ConnGE (orderComplex P).Realization k :=
  forall₂_congr fun m hm => isConnBelow_iff_of_isNConnected
    (isNConnected_realizationMap_of_isConnBelow_Ici f fun x => hf x m hm) le_rfl

/-- **Theorem 10.5 (ii) for order-preserving maps** (p. 1849): let `f : Q → P` be an
order-preserving map of posets such that all fibers `f⁻¹(P_{≥ x})` are `k`-connected. Then `Q` is
`k`-connected if and only if `P` is `k`-connected. -/
theorem theorem_10_5_ii_order_preserving {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : Q →o P) {k : ℤ} (hf : ∀ x, ConnGE (orderComplex {y : Q // x ≤ f y}).Realization k) :
    ConnGE (orderComplex Q).Realization k ↔ ConnGE (orderComplex P).Realization k := by
  classical
  exact forall₂_congr fun m hm => isConnBelow_iff_of_isNConnected
    (isNConnected_orderComplexMap_of_isConnBelow_Ici f fun x => hf x m hm) le_rfl

/-- **The remark after Theorem 10.6 on Theorem 10.5** (p. 1850): let `f : Δ → P` be a simplicial map
from a simplicial complex to a poset such that all fibers `f⁻¹(P_{≥ x})` are `k`-connected. Then `f`
induces isomorphisms of the homotopy groups `π_j` for `j ≤ k`, at all base points. -/
theorem section_10_fiber_homotopy_groups {V P : Type*} [PartialOrder P] [DecidableEq P]
    {Δ : AbstractSimplicialComplex V} (f : SimplicialMap Δ.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) {k : ℕ}
    (hf : ∀ x, ConnGE (Poly (fullSub Δ.toPreAbstractSimplicialComplex (f ⁻¹' Ici x))) k)
    (x : Δ.Realization) :
    (∀ j ≤ k, Function.Bijective
      (HomotopyGroup.map (N := Fin j) f.realizationMap (rfl : _ = f.realizationMap x))) ∧
    ∀ j, j + 1 ≤ k → ∃ φ : HomotopyGroup (Fin (j + 1)) Δ.Realization x ≃*
      HomotopyGroup (Fin (j + 1)) (orderComplex P).Realization (f.realizationMap x),
        ⇑φ = HomotopyGroup.map f.realizationMap rfl := by
  have h : f.realizationMap.IsNConnected (k + 1) :=
    isNConnected_realizationMap_of_isConnBelow_Ici f fun x => hf x _ (by push_cast; rfl)
  exact ⟨fun j hj => bijective_map_of_isNConnected h (by omega) x,
    fun j hj => ⟨homotopyGroupMulEquiv h (by omega) x, rfl⟩⟩

/-! ### The nerve theorem -/

/-- **Theorem 10.6 (ii)** (nerve theorem, p. 1850): let a simplicial complex `Δ` be the union of a
family of nonempty subcomplexes `Δᵢ` such that every nonempty intersection of `t` of them is
`(k - t + 1)`-connected. Then `Δ` is `k`-connected if and only if the nerve of the family is
`k`-connected. -/
theorem theorem_10_6_ii {V I : Type*} {Δ : AbstractSimplicialComplex V}
    (A : I → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ Δ.toPreAbstractSimplicialComplex)
    (hne : ∀ i, (A i).faces.Nonempty) (hcover : ∀ σ ∈ Δ, ∃ i, σ ∈ A i) {k : ℤ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, (A i).faces).Nonempty →
      ConnGE (Poly (⨅ i ∈ J, A i)) (k - J.card + 1)) :
    ConnGE Δ.Realization k ↔ ConnGE (nerve (fun i => (A i).faces) hne).Realization k := by
  refine forall₂_congr fun m hm => ?_
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_cover Δ A hA hne hcover (n := m)
    fun J hJ ⟨σ, hσ⟩ => by
      rcases le_or_gt J.card (m + 1) with hle | hlt
      · exact hconn J hJ ⟨σ, hσ⟩ _ (by push_cast [Nat.cast_sub hle]; omega)
      · rw [show m + 1 - J.card = 0 by omega, isConnBelow_zero]
        exact NerveConn.nonempty_poly_of_mem (Nerve.mem_iInf_finset.2
          ⟨((A _).isRelLowerSet_faces (mem_iInter₂.1 hσ _ hJ.choose_spec)).1,
            fun i hi => mem_iInter₂.1 hσ i hi⟩)
  exact isConnBelow_iff_of_isNConnected hf le_rfl

/-- **Theorem 10.6 (ii) for regular cell complexes** (nerve theorem, p. 1850): let a regular cell
complex `X` be the union of a family of nonempty subcomplexes `Aᵢ` such that every nonempty
intersection of `t` of them is `(k - t + 1)`-connected. Then `X` is `k`-connected if and only if the
nerve of the family is `k`-connected. -/
theorem theorem_10_6_ii_cell_complexes {X I : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [IsRegularCW (univ : Set X)]
    (A : I → CWComplex.Subcomplex (univ : Set X)) (hne : ∀ i, (A i : Set X).Nonempty)
    (hcover : ⋃ i, (A i : Set X) = univ) {k : ℤ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      ConnGE ↥(⋂ i ∈ J, (A i : Set X)) (k - J.card + 1)) :
    ConnGE X k ↔ ConnGE (nerve (fun i => (A i : Set X)) hne).Realization k := by
  refine forall₂_congr fun m hm => ?_
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_subcomplexes A hne hcover (n := m)
    fun J hJ hJ' => by
      rcases le_or_gt J.card (m + 1) with hle | hlt
      · exact hconn J hJ hJ' _ (by push_cast [Nat.cast_sub hle]; omega)
      · rw [show m + 1 - J.card = 0 by omega, isConnBelow_zero]
        exact hJ'.to_subtype
  exact isConnBelow_iff_of_isNConnected hf le_rfl

/-- **The remark after Theorem 10.6** (p. 1850): let a simplicial complex `Δ` be the union of a
family of nonempty subcomplexes `Δᵢ` such that every nonempty intersection of finitely many of them
is `k`-connected; it is enough that every nonempty intersection of `t` of them is
`(k - t + 1)`-connected. Then there is a map from `Δ` to the nerve of the family that induces
isomorphisms of the homotopy groups `π_j` for `j ≤ k`, at all base points. -/
theorem section_10_nerve_homotopy_groups {V I : Type*} {Δ : AbstractSimplicialComplex V}
    (A : I → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ Δ.toPreAbstractSimplicialComplex)
    (hne : ∀ i, (A i).faces.Nonempty) (hcover : ∀ σ ∈ Δ, ∃ i, σ ∈ A i) {k : ℕ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, (A i).faces).Nonempty →
      ConnGE (Poly (⨅ i ∈ J, A i)) (k - J.card + 1)) :
    ∃ f : C(Δ.Realization, (nerve (fun i => (A i).faces) hne).Realization), ∀ x,
      (∀ j ≤ k, Function.Bijective (HomotopyGroup.map (N := Fin j) f (rfl : f x = f x))) ∧
      ∀ j, j + 1 ≤ k → ∃ φ : HomotopyGroup (Fin (j + 1)) Δ.Realization x ≃*
        HomotopyGroup (Fin (j + 1)) (nerve (fun i => (A i).faces) hne).Realization (f x),
          ⇑φ = HomotopyGroup.map f rfl := by
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_cover Δ A hA hne hcover (n := k + 1)
    fun J hJ ⟨σ, hσ⟩ => by
      rcases le_or_gt J.card (k + 1 + 1) with hle | hlt
      · exact hconn J hJ ⟨σ, hσ⟩ _ (by push_cast [Nat.cast_sub hle]; omega)
      · rw [show k + 1 + 1 - J.card = 0 by omega, isConnBelow_zero]
        exact NerveConn.nonempty_poly_of_mem (Nerve.mem_iInf_finset.2
          ⟨((A _).isRelLowerSet_faces (mem_iInter₂.1 hσ _ hJ.choose_spec)).1,
            fun i hi => mem_iInter₂.1 hσ i hi⟩)
  exact ⟨f, fun x => ⟨fun j hj => bijective_map_of_isNConnected hf (by omega) x,
    fun j hj => ⟨homotopyGroupMulEquiv hf (by omega) x, rfl⟩⟩⟩

/-- **The remark after Theorem 10.6 for regular cell complexes** (p. 1850): let a regular cell
complex `X` be the union of a family of nonempty subcomplexes `Aᵢ` such that every nonempty
intersection of finitely many of them is `k`-connected; it is enough that every nonempty
intersection of `t` of them is `(k - t + 1)`-connected. Then there is a map from `X` to the nerve of
the family that induces isomorphisms of the homotopy groups `π_j` for `j ≤ k`, at all base
points. -/
theorem section_10_nerve_homotopy_groups_cell_complexes {X I : Type*} [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] [IsRegularCW (univ : Set X)]
    (A : I → CWComplex.Subcomplex (univ : Set X)) (hne : ∀ i, (A i : Set X).Nonempty)
    (hcover : ⋃ i, (A i : Set X) = univ) {k : ℕ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      ConnGE ↥(⋂ i ∈ J, (A i : Set X)) (k - J.card + 1)) :
    ∃ f : C(X, (nerve (fun i => (A i : Set X)) hne).Realization), ∀ x,
      (∀ j ≤ k, Function.Bijective (HomotopyGroup.map (N := Fin j) f (rfl : f x = f x))) ∧
      ∀ j, j + 1 ≤ k → ∃ φ : HomotopyGroup (Fin (j + 1)) X x ≃*
        HomotopyGroup (Fin (j + 1)) (nerve (fun i => (A i : Set X)) hne).Realization (f x),
          ⇑φ = HomotopyGroup.map f rfl := by
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_subcomplexes A hne hcover (n := k + 1)
    fun J hJ hJ' => by
      rcases le_or_gt J.card (k + 1 + 1) with hle | hlt
      · exact hconn J hJ hJ' _ (by push_cast [Nat.cast_sub hle]; omega)
      · rw [show k + 1 + 1 - J.card = 0 by omega, isConnBelow_zero]
        exact hJ'.to_subtype
  exact ⟨f, fun x => ⟨fun j hj => bijective_map_of_isNConnected hf (by omega) x,
    fun j hj => ⟨homotopyGroupMulEquiv hf (by omega) x, rfl⟩⟩⟩

/-! ### The ideal relation theorem -/

/-- **The connectivity version of Theorem 10.10** (ideal relation theorem, p. 1851): let `R` be a
relation between two posets `P` and `Q` that is an order ideal of the product poset. If the sets
`{y | R x y}` for `x ∈ P` and `{x | R x y}` for `y ∈ Q` are `k`-connected, then `P` is `k`-connected
if and only if `Q` is `k`-connected. -/
theorem theorem_10_10_connectivity {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (R : P → Q → Prop) (hR : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → R x' y' → R x y) {k : ℤ}
    (hP : ∀ x, ConnGE (orderComplex {y // R x y}).Realization k)
    (hQ : ∀ y, ConnGE (orderComplex {x // R x y}).Realization k) :
    ConnGE (orderComplex P).Realization k ↔ ConnGE (orderComplex Q).Realization k :=
  forall₂_congr fun m hm => isConnBelow_iff_of_relation hR (fun x => hP x m hm)
    (fun y => hQ y m hm) le_rfl

end TopologicalMethods
