module

public import TopComb.Cech.Excision
public import TopComb.Cech.Spheres
public import TopComb.Smith.HomologyRank

/-!
# Finite disjoint unions of closed sets in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.10.12 (p. 165):
the fixed set `(Σ/S)^{Tᵏ/S}` "consists of disjoint sets, each of the form `Σ^H/S`", and the
ranks of its rational cohomology are the sums of those of the pieces.

For a paracompact Hausdorff space `Y` covered by finitely many pairwise disjoint closed sets
`F_j` and a closed set `A ⊆ Y`, the restrictions `Ȟⁿ(Y, A; M) → Ȟⁿ(F_j, A ∩ F_j; M)` identify
`Ȟⁿ(Y, A; M)` with the product of the `Ȟⁿ(F_j, A ∩ F_j; M)`. Over a field the ranks add
(`TopComb.Cech.rankENat_cohomology_eq_sum`); the proof is an induction on the number of pieces
with the two-piece case `TopComb.Cech.disjointUnionEquiv`.
-/

@[expose] public section

noncomputable section

open Set

universe u v w

namespace TopComb.Cech

section Subspace

variable {Y : Type u} [TopologicalSpace Y]

/-- **A subset of a subspace**: for `F ⊆ C ⊆ Y`, the subset `F` of the subspace `C` is
homeomorphic to the subspace `F` of `Y`. -/
def preimageValHomeomorphOfSubset {C F : Set Y} (h : F ⊆ C) :
    ↥(Subtype.val ⁻¹' F : Set ↥C) ≃ₜ ↥F where
  toFun y := ⟨y.1.1, y.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Subspace

variable {K : Type v} [Field K]

/-- **Ranks of Čech cohomology of a finite disjoint union of closed sets**: if finitely many
pairwise disjoint closed sets `F_j`, `j ∈ s`, cover the paracompact Hausdorff space `Y` and
`A ⊆ Y` is closed, then over a field `rk Ȟⁿ(Y, A; M) = ∑_j rk Ȟⁿ(F_j, A ∩ F_j; M)`. -/
theorem rankENat_cohomology_eq_sum {ι : Type w} (s : Finset ι) :
    ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
      (M : ModuleCat.{max u v} K) (F : ι → Set Y) {A : Set Y}, IsClosed A →
      (∀ j ∈ s, IsClosed (F j)) → (s : Set ι).PairwiseDisjoint F → (⋃ j ∈ s, F j) = univ →
      ∀ n : ℕ, rankENat K (cohomology PUnit.{1} Y A M n) =
        ∑ j ∈ s, rankENat K (cohomology PUnit.{1} ↥(F j) (Subtype.val ⁻¹' A) M n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ _ _ M F A _ _ _ hcov n
    have : IsEmpty Y := ⟨fun y => by simpa using (hcov.symm ▸ mem_univ y : y ∈ ⋃ j ∈ (∅ :
      Finset ι), F j)⟩
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) A .rel M n
    rw [Finset.sum_empty]
    exact rankENat_eq_zero
  | insert a s ha ih =>
    intro Y _ _ _ M F A hA hF hdisj hcov n
    set C : Set Y := ⋃ j ∈ s, F j with hCdef
    have hFa : IsClosed (F a) := hF a (Finset.mem_insert_self a s)
    have hC : IsClosed C :=
      isClosed_biUnion_finset fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hcov' : F a ∪ C = univ := by
      rw [← hcov, Finset.set_biUnion_insert]
    have hdisj' : F a ∩ C = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hya, hyC⟩ => ?_
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyC
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) hne).le_bot
        ⟨hya, hyj⟩
    have hsplit := rankENat_congr
      (disjointUnionEquiv hA hFa hC hcov' M hdisj' n)
    rw [rankENat_prod] at hsplit
    have : ParacompactSpace ↥C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
    have hrec := ih (Y := ↥C) M (fun j => Subtype.val ⁻¹' F j)
      (hA.preimage continuous_subtype_val)
      (fun j hj => (hF j (Finset.mem_insert_of_mem hj)).preimage continuous_subtype_val)
      (fun i hi j hj hij => ((hdisj (Finset.mem_insert_of_mem hi)
        (Finset.mem_insert_of_mem hj) hij).preimage _))
      (by
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 y.2
        exact mem_iUnion₂.2 ⟨j, hj, hy⟩) n
    rw [hsplit, hrec, Finset.sum_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjC : F j ⊆ C := subset_biUnion_of_mem (u := F) hj
    have hAB : (preimageValHomeomorphOfSubset hjC) ⁻¹' (Subtype.val ⁻¹' A : Set ↥(F j)) =
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C) : Set ↥(Subtype.val ⁻¹' F j : Set ↥C)) :=
      rfl
    exact (rankENat_congr (cohomologyIsoOfHomeomorph .rel M n
      (preimageValHomeomorphOfSubset hjC) hAB).toLinearEquiv).symm

end TopComb.Cech
