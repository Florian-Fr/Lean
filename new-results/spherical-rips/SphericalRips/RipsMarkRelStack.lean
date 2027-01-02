import SphericalRips.RipsMarkRelGeom
import SphericalRips.RipsS2TypesFirst
import SphericalRips.RipsKatzProofFlower

/-!
# Lifts at `u₉` contain no pair-covering set of seven points

Manuscript, proof of Theorem `thm:marked` for `p = 9`: the marked lift of a circle configuration
of diameter at most `u₉` lies in `B'_{N+1}(r₉)`, i.e. its support contains no pair-covering set of
`7` points. By Lemma `lem:firstoccur` such a set would be a congruent copy of the stack `Σ`
(`firstoccur_seven`, with Katz's tiling lemma `katzTiling`); it would contain the apex, which is
tight (inner product `-a₉`) to all other points of the lift, while no point of `Σ` is tight to all
the others (`stack_not_allTight`, Lemma `lem:stack`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.MarkRel

open SphericalRips.Law SphericalRips.Attach SphericalRips.MarkLift

/-- **No point of the stack `Σ` is tight to all the others.** -/
theorem stack_not_allTight (s₀ : StackIdx) : ∃ s, s ≠ s₀ ∧ ⟪stack s₀, stack s⟫ ≠ -aP 9 := by
  have hH := stackH_pos
  have ha := a9_bounds
  rcases s₀ with i | i | u
  · refine ⟨.inr (.inr ()), by simp, ?_⟩
    simp only [stack, inner_stackPt_zN]
    linarith
  · refine ⟨.inr (.inl (i + 1)), by simp, ?_⟩
    simp only [stack, inner_stackPt, show i ≠ i + 1 by fin_cases i <;> decide, ite_false]
    intro h
    have hv := stackRv_sq
    nlinarith
  · refine ⟨.inl 0, by simp, ?_⟩
    simp only [stack, inner_zN_stackPt]
    linarith

/-- **Lifts of circle configurations of diameter at most `u₉` contain no pair-covering set of
seven points** (the condition of `B'_{N+1}(r₉)`). -/
theorem noPairCov_seven_liftSet {S : Finset (Eu 2)} (hunit : ∀ y ∈ S, ‖y‖ = 1)
    (hpair : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → -cos (π / 9) ≤ ⟪y, y'⟫) :
    NoPairCov 7 (liftSet (aP 9) S) := by
  intro U hU hc hpc
  have ha0 : 0 < aP 9 := aP_pos (by norm_num)
  have ha1 : aP 9 < 1 := by linarith [aP_lt_half (p := 9) (by norm_num)]
  have hcos : 0 < cos (π / 9) := cos_pi_div_pos (by norm_num)
  have hcos1 : cos (π / 9) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [pi_pos])
      (by positivity)
  have hring : cos (π / 9) * (1 - aP 9) ≤ aP 9 := by
    have := aP_rel (p := 9) (by norm_num)
    nlinarith
  have hN : NoSmall (id : Eu 2 → Eu 2) S :=
    noSmall_of_pairBound (fun y hy => hunit y hy) hcos.le (by push_cast; linarith)
      fun y hy y' hy' h => hpair y hy y' hy' h
  obtain ⟨hapex, -, -⟩ := pairCovering_ring ha0 ha1 hN hU (by omega) hpc
  have hunitL := norm_of_mem_liftSet ha0.le ha1 hunit
  have hpairL := pair_liftSet hring ha0.le ha1 hpair
  have hcopy : IsCopyOf stack U := (firstoccur_seven katzTiling hc (fun v hv => hunitL v (hU hv))
    hpc (rP_pos (by norm_num)).le (rP_lt_pi (by norm_num)).le fun v hv u hu h => by
      rw [cos_rP (by norm_num)]; exact hpairL v (hU hv) u (hU hu) h).2 rfl
  obtain ⟨e, L, hL⟩ := hcopy
  set s₀ := e.symm ⟨apexPt, hapex⟩
  obtain ⟨s, hs, hne⟩ := stack_not_allTight s₀
  refine hne ?_
  have he0 : (e s₀ : Eu 3) = apexPt := by simp [s₀]
  have hes : (e s : Eu 3) ≠ apexPt := by
    intro h
    exact hs (e.injective (Subtype.ext (h.trans he0.symm)))
  rw [← LinearIsometryEquiv.inner_map_map L, hL, hL, he0]
  rcases mem_liftSet.mp (hU (e s).2) with h | ⟨y, -, hy⟩
  · exact absurd h hes
  · rw [← hy, inner_apexPt_ringPt]

end SphericalRips.MarkRel
