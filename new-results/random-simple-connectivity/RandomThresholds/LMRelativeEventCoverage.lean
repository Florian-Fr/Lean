import RandomThresholds.LMRelativeFamilyCoverage
import RandomThresholds.LMRelativeEvents
namespace RandomThresholds
open Finset PlanarEnumeration Pruning LocalGlobal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} {κ : Type}
variable (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
theorem lmSmallCodeExcluded_of_event (M B L cap : ℕ) (ρ : ℝ)
    (hB : 1≤B) (hcover : LMSparseCovered Y P F C L)
    (hcap : M≤cap) (hML : M*L≤cap)
    (hcut : ∀ q j:ℕ, B*(j+1)<q→smallBoundaryCut ρ (Real.log (n:ℝ)) q j)
    (habs : Y∉lmSmallRelativeBad L (M+1) (M+1) (2*cap^3+10) ρ F C) :
    LMSmallBoundaryCodeExcluded Y P M B := by
  have hpow : (M*L)^3≤cap^3 := Nat.pow_le_pow_left hML _
  have hc : cap≤cap^3 := by
    cases cap with
    | zero=>simp
    | succ k=>exact le_self_pow₀ (by omega) (by decide)
  apply lmSmallCodeExcluded_of_grid Y F C P M B L (M+1) (M+1) (2*cap^3+10) ρ hB hcover
    (by omega) (by omega) (by omega) hcut
  intro q hq j hj H hH x hx ht
  exact habs (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_range.mpr hq,
    Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_range.mpr hj,
    Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨mem_range.mpr hH,
    Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,ht⟩⟩⟩⟩⟩⟩⟩⟩)
theorem lmNearCodeExcluded_of_event (M q0 R L cap : ℕ) (δ B : ℝ)
    (hcover : LMSparseCovered Y P F C L)
    (hML : M*L≤cap)
    (hcut : ∀ q : ℕ,q0<q→B*Real.log (n:ℝ)≤q)
    (habs : Y∉lmNearRelativeBad L R (M+1) (2*cap^3+10) δ B F C) :
    LMNearSurfaceCodeExcluded Y P M q0 R (δ/Real.log (n:ℝ)) := by
  have hpow : (M*L)^3≤cap^3 := Nat.pow_le_pow_left hML _
  apply lmNearCodeExcluded_of_grid Y F C P M q0 R L (M+1) (2*cap^3+10) δ B hcover
    (by omega) (by omega) hcut
  intro q hq H hH x hx ht
  exact habs (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_range.mpr hq,
    Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨mem_range.mpr hH,
    Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,ht⟩⟩⟩⟩⟩⟩)
#print axioms lmSmallCodeExcluded_of_event
#print axioms lmNearCodeExcluded_of_event
end
end RandomThresholds
