module

public import TopComb.Necklace.JoinModel
public import TopComb.Volovikov.Ozaydin

/-!
# Necklace splitting into a prime power of classes

The prime-power case of Theorem 2.2 of arXiv:1806.02484 follows from the deleted-join test map
and the Özaydin–Volovikov equivariant obstruction.
-/

@[expose] public section

noncomputable section
open Set Finset

namespace TopComb.Necklace

/-- Theorem 2.2 of arXiv:1806.02484 for a prime power of classes, using the
Özaydin–Volovikov obstruction `TopComb.not_exists_srMap_of_isPrimePow`. -/
theorem splits_of_isPrimePow {r : ℕ} (hr : IsPrimePow r) : Splits r := by
  intro m f hf
  cases m with
  | zero =>
    refine ⟨![0, 1], ?_, fun _ ↦ ⟨0, hr.one_lt.le⟩, fun k ↦ k.elim0⟩
    refine ⟨?_, rfl, rfl⟩
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    norm_num
  | succ d =>
    have hz : ∃ z ∈ J r ((r - 1) * (d + 1)), pr (joinTestMap f z) = 0 := by
      by_contra h
      push Not at h
      apply (not_exists_srMap_of_isPrimePow r d hr)
      apply exists_srMap_SW_iff.mpr
      refine ⟨fun z ↦ pr (joinTestMap f z), ?_, ?_, ?_⟩
      · exact continuous_pr.comp_continuousOn (continuousOn_joinTestMap hf)
      · intro z hz
        exact ⟨pr_mem_W _, h z hz⟩
      · intro π z _
        change pr (joinTestMap f (tupAct π z)) = tupAct π (pr (joinTestMap f z))
        rw [joinTestMap_tupAct, pr_tupAct]
    obtain ⟨z, hz, hzero⟩ := hz
    refine ⟨joinCuts z, joinCuts_isCutSeq hz, joinLabel hr.one_lt.le z, ?_⟩
    intro k i i'
    rw [classIncr_join_eq hr.one_lt.le hz, classIncr_join_eq hr.one_lt.le hz]
    exact congrFun (pr_eq_zero_iff.mp hzero i i') k

end TopComb.Necklace
