module

public import TopComb.Nerve.Models
public import TauCeti.AlgebraicTopology.Sphere.Contractible
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# A finite space covered by contractible open sets that is not equivalent to the nerve

The nerve lemma for open covers needs a condition on the space, for instance that it is paracompact
and Hausdorff, or that the cover is finite and the space is normal
(`TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_isOpen_cover`). This file records an example with
six points.

* `TopComb.Nerve.exists_openCover_isEmpty_homotopyEquiv_nerve`: there are a finite topological space
  `X` and a cover of `X` by three open sets, all of whose nonempty intersections are contractible,
  such that `X` is not homotopy equivalent to the nerve of the cover.

The points of `X` are the proper nonempty subsets of a set with three elements, and the open sets
are those closed under passing to larger subsets. The three open sets consist of the subsets that
contain a given element. The nerve is the boundary of a triangle. Every continuous map from `X` to
a Hausdorff space is constant, so `X` is not homotopy equivalent to a circle; it has the weak
homotopy type of a circle.

* `TopComb.Nerve.contractibleSpace_of_forall_isOpen_eq_univ`: a space with a point whose only open
  neighbourhood is the whole space is contractible.

## References

* M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*, Duke
  Math. J. 33 (1966), 465–474.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set Topology TauCeti.SetLike
open TauCeti
open scoped ContinuousMap

namespace TopComb.Nerve

/-- A space with a point whose only open neighbourhood is the whole space is contractible. -/
theorem contractibleSpace_of_forall_isOpen_eq_univ {X : Type*} [TopologicalSpace X] (a : X)
    (h : ∀ O : Set X, IsOpen O → a ∈ O → O = univ) : ContractibleSpace X := by
  classical
  refine (contractible_iff_id_nullhomotopic _).2 ⟨a, ⟨{
    toFun := fun p => if p.1 = 1 then a else p.2
    continuous_toFun := ⟨fun O hO => ?_⟩
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩⟩
  by_cases ha : a ∈ O
  · rw [h O hO ha]; exact isOpen_univ
  · convert (isOpen_compl_singleton (x := (1 : unitInterval))).prod hO using 1
    ext p
    by_cases hp : p.1 = 1 <;> simp [hp, ha]

/-- A continuous map from a poset, with the up-closed sets as open sets, to a `T₁` space takes the
same value at comparable points. -/
theorem eq_of_le_of_continuous_withUpperSet {X Y : Type*} [Preorder X] [TopologicalSpace Y]
    [T1Space Y] {f : WithUpperSet X → Y} (hf : Continuous f) {x y : WithUpperSet X} (h : x ≤ y) :
    f x = f y := by
  by_contra hne
  have ho : IsOpen (f ⁻¹' {f y}ᶜ) := isOpen_compl_singleton.preimage hf
  exact (IsUpperSet.isOpen_iff_isUpperSet.1 ho) h hne rfl

/-- **An open cover for which the nerve lemma needs a condition on the space.** There are a finite
topological space `X` and a cover of `X` by three open sets, all of whose nonempty intersections are
contractible, such that `X` is not homotopy equivalent to the nerve of the cover. -/
theorem exists_openCover_isEmpty_homotopyEquiv_nerve :
    ∃ (X : Type) (_ : TopologicalSpace X) (U : Fin 3 → Set X) (hU : ∀ i, (U i).Nonempty),
      Finite X ∧ (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧
        (∀ J : Finset (Fin 3), J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ J, U i)) ∧
        IsEmpty (X ≃ₕ (nerve U hU).Realization) := by
  let P : PreAbstractSimplicialComplex (Fin 3) := simplexBoundary Finset.univ
  have hP : ∀ σ : Finset (Fin 3), σ ∈ P ↔ σ.Nonempty ∧ σ ≠ Finset.univ := by
    intro σ
    rw [mem_simplexBoundary, Finset.ssubset_univ_iff]
  let X := WithUpperSet (Face P)
  let U : Fin 3 → Set X := fun i => {σ | i ∈ (WithUpperSet.ofUpperSet σ).1}
  have h1 : ∀ i, ({i} : Finset (Fin 3)) ∈ P := fun i => (hP _).2 (by revert i; decide)
  have hU : ∀ i, (U i).Nonempty := fun i =>
    ⟨WithUpperSet.toUpperSet ⟨{i}, h1 i⟩, Finset.mem_singleton_self i⟩
  have hJ : ∀ J : Finset (Fin 3), J.Nonempty → ∀ σ ∈ ⋂ i ∈ J, U i, J ∈ P := fun J hJ σ hσ =>
    (P.isRelLowerSet_faces σ.2).2 (fun i hi => mem_iInter₂.1 hσ i hi) hJ
  have hN : (nerve U hU).toPreAbstractSimplicialComplex = P := by
    ext J
    constructor
    · rintro ⟨hne, σ, hσ⟩
      exact hJ J hne σ hσ
    · intro h
      exact ⟨((hP J).1 h).1, WithUpperSet.toUpperSet ⟨J, h⟩, mem_iInter₂.2 fun i hi => hi⟩
  refine ⟨X, inferInstance, U, hU, ?_, fun i => ?_, ?_, fun J hne ⟨σ, hσ⟩ => ?_, ⟨fun e => ?_⟩⟩
  · exact inferInstanceAs (Finite (Face P))
  · exact IsUpperSet.isOpen_iff_isUpperSet.2 fun σ τ h hi => h hi
  · refine eq_univ_of_forall fun σ => ?_
    obtain ⟨i, hi⟩ := ((hP _).1 σ.2).1
    exact mem_iUnion.2 ⟨i, hi⟩
  · -- the least element of the intersection is `J`
    refine contractibleSpace_of_forall_isOpen_eq_univ
      ⟨WithUpperSet.toUpperSet ⟨J, hJ J hne σ hσ⟩, mem_iInter₂.2 fun i hi => hi⟩ ?_
    rintro _ ⟨O, hO, rfl⟩ ha
    refine eq_univ_of_forall fun τ => IsUpperSet.isOpen_iff_isUpperSet.1 hO ?_ ha
    exact fun i hi => mem_iInter₂.1 τ.2 i hi
  · -- every map from `X` to the nerve is constant
    have hc : ∀ σ τ : X, e σ = e τ := by
      have key : ∀ {σ τ : X}, σ ≤ τ → e σ = e τ := fun h =>
        eq_of_le_of_continuous_withUpperSet e.toFun.continuous h
      have hpt : ∀ i j : Fin 3, e (WithUpperSet.toUpperSet ⟨{i}, h1 i⟩) =
          e (WithUpperSet.toUpperSet ⟨{j}, h1 j⟩) := fun i j => by
        have hij : ({i, j} : Finset (Fin 3)) ∈ P := (hP _).2 (by revert i j; decide)
        exact (key (τ := WithUpperSet.toUpperSet ⟨{i, j}, hij⟩)
          fun k hk => Finset.mem_insert.2 (.inl (Finset.mem_singleton.1 hk))).trans
            (key fun k hk => Finset.mem_insert_of_mem hk).symm
      intro σ τ
      obtain ⟨i, hi⟩ := ((hP _).1 σ.2).1
      obtain ⟨j, hj⟩ := ((hP _).1 τ.2).1
      exact ((key (σ := WithUpperSet.toUpperSet ⟨{i}, h1 i⟩)
        fun k hk => Finset.mem_singleton.1 hk ▸ hi).symm.trans (hpt i j)).trans
          (key fun k hk => Finset.mem_singleton.1 hk ▸ hj)
    let x₀ : X := WithUpperSet.toUpperSet ⟨{0}, h1 0⟩
    have hcontr : ContractibleSpace (nerve U hU).Realization := by
      refine (contractible_iff_id_nullhomotopic _).2 ⟨e x₀, ?_⟩
      have h := e.right_inv.symm
      have h2 : e.toFun.comp e.invFun = .const _ (e x₀) := ContinuousMap.ext fun t => hc _ _
      rwa [h2] at h
    obtain ⟨s⟩ := (isCombinatorialSphere_simplexBoundary
      (V := (Finset.univ : Finset (Fin 3))) (n := 1) rfl).nonempty_homeomorph_sphere (le_top _)
    have h3 : ContractibleSpace (Examples.Sphere 1) :=
      ((realizationHomeomorph (nerve U hU)).trans
        ((congrHomeomorph hN).trans s)).symm.contractibleSpace
    exact not_contractibleSpace_sphere h3

end TopComb.Nerve
