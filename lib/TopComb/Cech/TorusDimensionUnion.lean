module

public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.FiniteDisjointUnion

/-!
# Relative Čech cohomology of finitely many closed pieces

When the intersections of distinct pieces lie in the relative subspace, the
Mayer–Vietoris intersection terms vanish. This is the version of additivity
needed for the fixed pieces in Borel's formula in the presence of stationary
points. The empty family, whose union with the relative subspace is that
subspace itself, is allowed.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open Set

universe u v

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
  {K : Type v} [Field K] (M : ModuleCat.{max u v} K) {A P Q : Set Y}

/-- The relative rank of a subspace, relative to its intersection with `A`. -/
abbrev pieceRank (A P : Set Y) (n : ℕ) : ℕ∞ :=
  rankENat K (cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' A) M n)

/-- Relative Mayer–Vietoris splitting when the overlap is contained in `A`. -/
theorem rank_union (hA : IsClosed A) (hP : IsClosed P) (hQ : IsClosed Q)
    (h : P ∩ Q ⊆ A) (n : ℕ) :
    pieceRank M A (P ∪ Q) n = pieceRank M A P n + pieceRank M A Q n := by
  have he : (Subtype.val ⁻¹' A : Set ↥(P ∩ Q)) = univ := eq_univ_of_forall fun x => h x.2
  have hz (j : ℕ) := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) he .rel M j
  have hb : Function.Bijective (unionToProd A M n P Q) := by
    constructor
    · cases n with
      | zero => exact injective_unionToProd_zero hA hP hQ M
      | succ i =>
        apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        obtain ⟨y, rfl⟩ := (exact_unionConnecting_unionToProd hA hP hQ M i x).mp hx
        have := hz i
        rw [Subsingleton.elim y 0, map_zero]
    · intro x
      have := hz n
      exact (exact_unionToProd_prodToInter hA hP hQ M n x).mp (Subsingleton.elim _ _)
  exact (rankENat_congr (LinearEquiv.ofBijective _ hb)).trans rankENat_prod

/-- Additivity over a finite family of closed sets meeting only in the
relative subspace, without any assumption that the pieces are disjoint. -/
theorem rank_union_finset {ι : Type*} (s : Finset ι) (P : ι → Set Y)
    (hA : IsClosed A) (hc : ∀ i ∈ s, IsClosed (P i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ∩ P j ⊆ A) (n : ℕ) :
    pieceRank M A (A ∪ ⋃ i ∈ s, P i) n = ∑ i ∈ s, pieceRank M A (P i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, Finset.sum_empty]
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
      (show (Subtype.val ⁻¹' A : Set A) = univ from eq_univ_of_forall fun a => a.2) .rel M n
    exact rankENat_eq_zero
  | insert i s hi ih =>
    have hc' : ∀ j ∈ s, IsClosed (P j) := fun j hj => hc _ (Finset.mem_insert_of_mem hj)
    have hd' : P i ∩ (A ∪ ⋃ j ∈ s, P j) ⊆ A := by
      rintro x ⟨hx, hxa | hxp⟩
      · exact hxa
      obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp hxp
      exact hd i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj)) ⟨hx, hy⟩
    rw [Finset.set_biUnion_insert, union_left_comm, Finset.sum_insert hi,
      rank_union M hA (hc i (Finset.mem_insert_self i s))
        (hA.union (isClosed_biUnion_finset hc')) hd', ih hc']
    exact fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)

end TopComb.Cech.TorusDimension
