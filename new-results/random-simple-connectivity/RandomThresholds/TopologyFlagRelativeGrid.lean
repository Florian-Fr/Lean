import RandomThresholds.TopologyFlagRelativeBins
import RandomThresholds.RelativeGoodBins

/-! The actual flag local certificate sits inside the common relative
grid used by the global probability union bound. -/
namespace RandomThresholds
open Finset
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
variable {n q D L b : ℕ} {κ : Type}
variable (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))

theorem flag_relative_good_to_valid (r : ℕ) (x : FlagRelativeCodeTuple n q D L b κ)
    (hx : x∈flagRelativeGood F C r) :
    let A : Finset (RelativeMarkedAtlas q D L b) := @Finset.univ _ (Fintype.ofFinite _)
    RelativeValid q r Sym2.toFinset {e : Sym2 (Fin n) | ¬e.IsDiag}
      (firstRoleCandidates F C) A (firstRoleCandidate C) (flagRelativeTopTests C) x := by
  have h := (mem_flagRelativeGood F C r x).mp hx
  letI : Fintype (RelativeMarkedAtlas q D L b) := Fintype.ofFinite _
  exact ⟨mem_univ _,h.1,h.2.1,h.2.2.1,
    fun t ht=>(h.2.2.2.2.1 t ht).2,
    fun i t ht=>h.2.2.2.1 i t ht,
    fun t ht=>(h.2.2.2.2.1 t ht).1,h.2.2.2.2.2.ge⟩

theorem flag_relative_good_tests_eq (x : FlagRelativeCodeTuple n q D L b κ) :
    relativeGoodTests (firstRoleCandidate C) (flagRelativeTopTests C) x=flagRelativeCodeTests C x := rfl

end
end RandomThresholds
