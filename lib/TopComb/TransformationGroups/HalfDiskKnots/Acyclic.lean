module

public import TopComb.TransformationGroups.KnotManifoldTheorem
public import TopComb.TransformationGroups.ToralAcyclic
public import TopComb.Cech.InfiniteSphere
public import TopComb.Cech.PuncturedManifold

/-!
# Spaces of Gram matrices with acyclic fixed sets

Let `S` be a family of Gram matrices over a compact space `X` with the strata `A ⊆ B ⊆ X`, where
`X` and `B` are contractible and `A`, `B` closed. If `A` is mod 2 acyclic, then so is the
`O(n)`-space `W(S)` (`TopComb.GramSpace.isModCohomologyDisk`); if `n` is even and `A` is acyclic
over the integers, then so is `W(S)` (`TopComb.GramSpace.isAcyclic`). Here `(X, B)` and `(B, A)` are
pairs with vanishing cohomology, so the same holds for the pair of the part of `W(S)` over `B`,
which consists of pairs of parallel vectors, and the fixed set `A`.

These facts are used for the `O(n)`-manifolds over the half disk of Section VI.7 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 336–337.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Matrix

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

namespace Cech

universe u v

section Triple

variable {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] {A B : Set Y}

/-- **`(Y, A)` is acyclic** if `(Y, B)` and `(A, B)` are, `B ⊆ A`. -/
theorem IsAcyclicPair.of_triple (hBA : B ⊆ A) (hA : IsClosed A) (h₁ : IsAcyclicPair M Y B)
    (h₂ : IsAcyclicPair M A (Subtype.val ⁻¹' B)) : IsAcyclicPair M Y A := fun i =>
  have := h₁ i
  (bijective_restrictMap hBA hA h₂ i).1.subsingleton

/-- **The cohomology of the members of an acyclic pair**: `Ȟⁱ(Y; M) ≅ Ȟⁱ(A; M)`. -/
def IsAcyclicPair.restrictEquiv (h : IsAcyclicPair M Y A) (hA : IsClosed A) (i : ℕ) :
    cohomology PUnit.{1} Y ∅ M i ≃ₗ[R] cohomology PUnit.{1} A ∅ M i :=
  restrictEquivOfSubsingleton (empty_subset A) hA i (h i) (h (i + 1))

/-- **Two subspaces that are acyclic relative to a common point**: let `A ⊆ B ⊆ Y` with `B` and `A`
closed, and `a ∈ A`. If `(Y, a)`, `(B, a)` and `(A, a)` are acyclic, then so are `(Y, B)` and
`(B, A)`. -/
theorem isAcyclicPair_of_points (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ B) (a : A)
    (hY : IsAcyclicPair M Y {(a : Y)}) (hBa : IsAcyclicPair M B {⟨a, hAB a.2⟩})
    (hAa : IsAcyclicPair M A {a}) :
    IsAcyclicPair M Y B ∧ IsAcyclicPair M B (Subtype.val ⁻¹' A) := by
  let e : A ≃ₜ (Subtype.val ⁻¹' A : Set B) :=
    { toFun := fun x => ⟨⟨x, hAB x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor
  · refine hY.of_triple (singleton_subset_iff.2 (hAB a.2)) hB ?_
    convert hBa using 1
    ext y
    exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
  · refine hBa.of_triple (singleton_subset_iff.2 a.2) (hA.preimage continuous_subtype_val)
      (hAa.of_homeomorph e ?_)
    ext y
    exact ⟨fun hy => Subtype.ext (congrArg (fun z : B => (z : Y)) hy),
      fun hy => congrArg (fun z : A => (⟨z, hAB z.2⟩ : B)) hy⟩

end Triple

section Point

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- A mod `p` acyclic Hausdorff space and one of its points form an acyclic pair. -/
theorem IsModCohomologyDisk.isAcyclicPair {p : ℕ} [Fact p.Prime] (h : IsModCohomologyDisk p Y ∅ 0)
    (y : Y) : IsAcyclicPair (Smith.fieldCoeff.{0, u} (ZMod p)) Y {y} := fun i => by
  have := h.connectedSpace
  by_cases hi : i = 0
  · subst hi
    exact subsingleton_cohomology_zero_of_preconnected (singleton_nonempty y) _
  · have := Smith.subsingleton_of_rankENat_eq_zero (by rw [h i, ite_eq_right hi]; rfl)
    exact (pointedCohomologyEquiv _ y hi).toEquiv.subsingleton

/-- An acyclic Hausdorff space and one of its points form an acyclic pair. -/
theorem IsAcyclic.isAcyclicPair (h : IsAcyclic Y) (y : Y) :
    IsAcyclicPair intCoeff.{u} Y {y} := fun i => by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := (h.isModCohomologyDisk 2).connectedSpace
  rcases i with _ | i
  · exact subsingleton_cohomology_zero_of_preconnected (singleton_nonempty y) _
  · have := h.subsingleton i
    exact (pointedCohomologyEquiv _ y i.succ_ne_zero).toEquiv.subsingleton

/-- If `(Y, A)` is an acyclic pair mod `p` and `A` is mod `p` acyclic, then so is `Y`. -/
theorem IsAcyclicPair.isModCohomologyDisk {p : ℕ} [Fact p.Prime] {A : Set Y} (hA : IsClosed A)
    (h : IsAcyclicPair (Smith.fieldCoeff.{0, u} (ZMod p)) Y A) (hAc : IsModCohomologyDisk p A ∅ 0) :
    IsModCohomologyDisk p Y ∅ 0 := fun i =>
  (rankENat_congr (h.restrictEquiv hA i)).trans (hAc i)

/-- If `(Y, A)` is an acyclic pair over the integers and `A` is acyclic, then so is `Y`. -/
theorem IsAcyclicPair.isAcyclic {A : Set Y} (hA : IsClosed A)
    (h : IsAcyclicPair intCoeff.{u} Y A) (hAc : IsAcyclic A) : IsAcyclic Y := by
  refine isAcyclic_iff_isIntCohomologyDisk.2 fun i => ?_
  obtain ⟨f⟩ := isAcyclic_iff_isIntCohomologyDisk.1 hAc i
  exact ⟨(h.restrictEquiv hA i).trans f⟩

end Point

end Cech

open Cech

namespace GramSpace

universe v

variable {n : ℕ} {hn : 2 ≤ n} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {S : C(X, gramCone)} {A B : Set X}

/-- **The fixed set of `W(S)`**: the pair of `W(S)` and the zeros of `r` is acyclic if the pairs
`(X, B)` and `(B, A)` are, under a condition on the pairs of parallel vectors of `ℝⁿ`. -/
theorem isAcyclicPair_strata {R : Type v} [CommRing R] {M : ModuleCat.{v} R}
    (hB : IsClosed B) (h : IsGramFamily B A S)
    (h₁ : IsAcyclicPair M X B ∧ IsAcyclicPair M B (Subtype.val ⁻¹' A))
    (hpar : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (w : C(Z, ℂ)),
      IsAcyclicPair M Z {z | w z = 0} →
        IsAcyclicPair M _ (ParallelPairs.zeros w (EuclideanSpace ℝ (Fin n)))) :
    IsAcyclicPair M (GramSpace hn S) {p | (S (Pullback.fst _ p)).1.1 = 0} := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  refine isAcyclicPair_zeros hB h.boundary h.interior h₁.1 (hpar _ _ ?_)
  convert h₁.2 using 1
  ext z
  change (S z).1.2 = 0 ↔ (z : X) ∈ A
  rw [← norm_eq_zero, h.boundary _ z.2]
  exact ⟨fun h₀ => by_contra fun hz => (h.pos _ hz).ne' h₀, h.zero _⟩

omit [CompactSpace X] [T2Space X] in
/-- The zeros of `r` in `W(S)` are the stratum `A`. -/
theorem nonempty_zeros_homeomorph (h : IsGramFamily B A S) :
    Nonempty (A ≃ₜ ({p | (S (Pullback.fst _ p)).1.1 = 0} : Set (GramSpace hn S))) := by
  have hA : A = {y | (S y).1.1 = 0} := by
    ext y
    exact ⟨h.zero y, fun h₀ => by_contra fun hy => (h.pos y hy).ne' h₀⟩
  exact ⟨(Homeomorph.setCongr hA).trans zerosHomeomorph⟩

variable [ContractibleSpace X] [ContractibleSpace B]

/-- **Mod 2 acyclic spaces of Gram matrices**: let `X` be compact and contractible, `B ⊆ X` closed
and contractible, and `A ⊆ B` closed. If `A` is mod 2 acyclic, then so is `W(S)`. -/
theorem isModCohomologyDisk (hB : IsClosed B) (hA : IsClosed A) (hAB : A ⊆ B)
    (h : IsGramFamily B A S) (hAc : IsModCohomologyDisk 2 A ∅ 0) :
    IsModCohomologyDisk 2 (GramSpace hn S) ∅ 0 := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨a⟩ := nonempty_of_isModCohomologyDisk hAc
  have h₃ := isAcyclicPair_strata (hn := hn) hB h (isAcyclicPair_of_points hA hB hAB a
    ((isAcyclic_of_contractibleSpace.isModCohomologyDisk 2).isAcyclicPair _)
    ((isAcyclic_of_contractibleSpace.isModCohomologyDisk 2).isAcyclicPair _)
    (hAc.isAcyclicPair a)) fun Z _ _ _ w =>
      ParallelPairs.isAcyclicPair_euclideanSpace_mod_two (by omega)
  obtain ⟨φ⟩ := nonempty_zeros_homeomorph (hn := hn) h
  exact h₃.isModCohomologyDisk (isClosed_eq (by fun_prop) continuous_const)
    (hAc.of_homeomorph φ preimage_empty)

/-- **Acyclic spaces of Gram matrices** for even `n`: let `X` be compact and contractible, `B ⊆ X`
closed and contractible, and `A ⊆ B` closed. If `A` is acyclic over the integers, then so is
`W(S)`. -/
theorem isAcyclic (hB : IsClosed B) (hA : IsClosed A) (hAB : A ⊆ B) (he : Even n)
    (h : IsGramFamily B A S) (hAc : Cech.IsAcyclic A) : Cech.IsAcyclic (GramSpace hn S) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨a⟩ := hAc.1
  have h₃ := isAcyclicPair_strata (hn := hn) hB h (isAcyclicPair_of_points hA hB hAB a
    (isAcyclic_of_contractibleSpace.isAcyclicPair _)
    (isAcyclic_of_contractibleSpace.isAcyclicPair _) (hAc.isAcyclicPair a)) fun Z _ _ _ w =>
      ParallelPairs.isAcyclicPair_euclideanSpace_of_even (by omega) he
  obtain ⟨φ⟩ := nonempty_zeros_homeomorph (hn := hn) h
  exact h₃.isAcyclic (isClosed_eq (by fun_prop) continuous_const) (hAc.of_homeomorph φ)

end GramSpace

end TopComb
