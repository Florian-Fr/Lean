module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Greedy bases modulo a subspace

Let `v` be a finite family of vectors in a vector space `M` that is indexed by a linearly ordered
type, and let `N` be a subspace of `M`. The *greedy index set* consists of the indices `i` such that
`v i` is not in the sum of `N` and the span of the vectors with smaller indices.

* `TopComb.AlgebraicShifting.greedySet v N`: this index set.
* `TopComb.AlgebraicShifting.linearIndependent_greedySet`: its vectors are linearly independent
  modulo `N`.
* `TopComb.AlgebraicShifting.sup_span_greedySet`: together with `N` they have the same span as all
  vectors; this also holds for each initial segment of the index set.
* `TopComb.AlgebraicShifting.finrank_map_mkQ_span_eq_ncard`: the number of greedy indices in an
  initial segment is the dimension modulo `N` of the span of its vectors.
-/

@[expose] public section

open Submodule Module

namespace TopComb.AlgebraicShifting

variable {ι L M : Type*} [LinearOrder ι] [Field L] [AddCommGroup M] [Module L M]
  (v : ι → M) (N : Submodule L M)

/-- The indices whose vector is not in the sum of `N` and the span of the vectors with smaller
indices. -/
def greedySet : Set ι := {i | v i ∉ N ⊔ span L (v '' {j | j < i})}

variable {v N}

theorem mem_greedySet {i : ι} : i ∈ greedySet v N ↔ v i ∉ N ⊔ span L (v '' {j | j < i}) := Iff.rfl

theorem linearIndependent_greedySet : LinearIndependent L fun i : greedySet v N => N.mkQ (v i) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  have hne : (s.filter fun i => c i ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨m, hm, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_maximal hne
  obtain ⟨hms, hcm⟩ := Finset.mem_filter.mp hm
  refine m.2 ?_
  have h1 : c m • v m + ∑ i ∈ s.erase m, c i • v i ∈ N := by
    rw [Finset.add_sum_erase s (fun i => c i • v i) hms, ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using hc
  have h2 : ∑ i ∈ s.erase m, c i • v i ∈ span L (v '' {j | j < (m : ι)}) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.mp hj
    by_cases hcj : c j = 0
    · rw [hcj, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (subset_span ⟨j, ?_, rfl⟩)
      have hj' : j ∈ s.filter fun i => c i ≠ 0 := Finset.mem_filter.mpr ⟨hjs, hcj⟩
      rcases lt_or_ge (j : ι) m with h | h
      · exact h
      · exact absurd (le_antisymm (hmax hj' h) h) hjm
  have h3 : c m • v m ∈ N ⊔ span L (v '' {j | j < (m : ι)}) := by
    rw [← add_sub_cancel_right (c m • v m) (∑ i ∈ s.erase m, c i • v i)]
    exact sub_mem (mem_sup_left h1) (mem_sup_right h2)
  rwa [Submodule.smul_mem_iff _ hcm] at h3

/-- The greedy vectors in an initial segment have, together with `N`, the same span as all vectors
in the initial segment. -/
theorem sup_span_greedySet [WellFoundedLT ι] {J : Set ι} (hJ : IsLowerSet J) :
    N ⊔ span L (v '' (greedySet v N ∩ J)) = N ⊔ span L (v '' J) := by
  refine le_antisymm (sup_le_sup_left (span_mono (Set.image_mono Set.inter_subset_right)) _)
    (sup_le le_sup_left (span_le.mpr ?_))
  rintro _ ⟨i, hi, rfl⟩
  induction i using WellFoundedLT.induction with | _ i ih => ?_
  by_cases h : i ∈ greedySet v N
  · exact mem_sup_right (subset_span ⟨i, ⟨h, hi⟩, rfl⟩)
  · rw [mem_greedySet, not_not] at h
    have h1 : N ⊔ span L (v '' {j | j < i}) ≤ N ⊔ span L (v '' (greedySet v N ∩ J)) := by
      refine sup_le le_sup_left (span_le.mpr ?_)
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj (hJ hj.le hi)
    exact h1 h

/-- **The number of greedy vectors** in an initial segment is the dimension modulo `N` of the span
of the vectors in the initial segment. -/
theorem finrank_map_mkQ_span_eq_ncard [Finite ι] {J : Set ι} (hJ : IsLowerSet J) :
    finrank L ((span L (v '' J)).map N.mkQ) = (greedySet v N ∩ J).ncard := by
  have := Fintype.ofFinite ι
  classical
  have h1 : (span L (v '' J)).map N.mkQ = (span L (v '' (greedySet v N ∩ J))).map N.mkQ := by
    have h := congrArg (Submodule.map N.mkQ) (sup_span_greedySet (v := v) (N := N) hJ)
    rwa [Submodule.map_sup, Submodule.map_sup, N.mkQ_map_self, bot_sup_eq, bot_sup_eq, eq_comm] at h
  rw [h1, Submodule.map_span, ← Set.image_comp]
  have h2 : LinearIndependent L fun i : (greedySet v N ∩ J : Set ι) => N.mkQ (v i) :=
    linearIndependent_greedySet.comp (fun i : (greedySet v N ∩ J : Set ι) =>
      (⟨i, i.2.1⟩ : greedySet v N)) fun i j h => by
        have h' : (⟨i, i.2.1⟩ : greedySet v N) = ⟨j, j.2.1⟩ := h
        exact Subtype.ext (congrArg (fun x : greedySet v N => (x : ι)) h')
  have h3 := finrank_span_eq_card h2
  rw [Set.image_eq_range, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← h3]
  rfl

end TopComb.AlgebraicShifting
