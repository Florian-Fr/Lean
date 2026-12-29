module

public import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Independent sets and fundamental circuits in a matroid

Let `B` be a base and `H` an independent set of a finitary matroid. Then there is an injection
`f : H → B` such that `f h` belongs to the smallest subset of `B` that spans `h`, for all `h ∈ H`.
This subset is `{h}` for `h ∈ B` and `C \ {h}` for `h ∉ B`, where `C` is the fundamental circuit of
`h`; in both cases it is the intersection of `B` with Mathlib's `Matroid.fundCircuit`.

The proof applies Hall's theorem to these finite sets: the union of the sets of finitely many
elements `h` spans these elements, which are independent.

## Main results

* `TopComb.exists_injective_mem_fundCircuit`.

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
-/

@[expose] public section

namespace TopComb

open Set

variable {α : Type*} {M : Matroid α} {B H : Set α}

/-- **Fundamental circuits of an independent set.** For a base `B` and an independent set `H` of a
finitary matroid there is an injection `f` from `H` to `B` such that `f h` belongs to the
fundamental circuit of `h` for all `h ∈ H`. This is Fact 1.5 of arXiv:2301.10312, which is stated
for matroids of finite rank. -/
theorem exists_injective_mem_fundCircuit [M.Finitary] (hB : M.IsBase B) (hH : M.Indep H) :
    ∃ f : H → α, Function.Injective f ∧ ∀ h : H, f h ∈ M.fundCircuit h B ∩ B := by
  classical
  have hfin : ∀ h : H, (M.fundCircuit h B ∩ B).Finite := by
    intro h
    refine Finite.subset ?_ inter_subset_left
    by_cases hhB : (h : α) ∈ B
    · simp [M.fundCircuit_eq_of_mem hhB]
    · exact (hB.fundCircuit_isCircuit (hH.subset_ground h.2) hhB).finite
  have hcl : ∀ h : H, (h : α) ∈ M.closure (M.fundCircuit h B ∩ B) := by
    intro h
    by_cases hhB : (h : α) ∈ B
    · exact M.mem_closure_of_mem ⟨M.mem_fundCircuit h B, hhB⟩
        (inter_subset_right.trans hB.subset_ground)
    · rw [← M.fundCircuit_sdiff_eq_inter hhB]
      exact (hB.fundCircuit_isCircuit (hH.subset_ground h.2) hhB).mem_closure_sdiff_singleton_of_mem
        (M.mem_fundCircuit h B)
  suffices h : ∀ T : Finset H, T.card ≤ (T.biUnion fun h ↦ (hfin h).toFinset).card by
    obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 h
    exact ⟨f, hf, fun h ↦ (hfin h).mem_toFinset.1 (hf' h)⟩
  intro T
  let U : Finset α := T.biUnion fun h ↦ (hfin h).toFinset
  have hTU : Subtype.val '' (T : Set H) ⊆ M.closure U := by
    rintro _ ⟨h, hT, rfl⟩
    refine M.closure_subset_closure (fun x hx ↦ ?_) (hcl h)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨h, hT, (hfin h).mem_toFinset.2 hx⟩)
  have hT : M.Indep (Subtype.val '' (T : Set H)) := hH.subset (by simp)
  have h1 := (hT.encard_le_eRk_of_subset hTU).trans
    ((M.eRk_closure_eq U).le.trans (M.eRk_le_encard U))
  rw [Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard,
    encard_coe_eq_coe_finsetCard] at h1
  exact_mod_cast h1

end TopComb
