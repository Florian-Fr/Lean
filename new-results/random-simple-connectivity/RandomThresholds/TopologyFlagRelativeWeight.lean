import RandomThresholds.TopologyFlagRelativeGood
import RandomThresholds.LocalGlobalSharpBinConnectors

/-! Exact weighted expectation for concrete flag relative-code bins. -/
namespace RandomThresholds
open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
variable {n q D L b : ℕ} {κ : Type*}
variable (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))

theorem flag_relative_good_no_diag (r : ℕ) (x : FlagRelativeCodeTuple n q D L b κ)
    (hx : x∈flagRelativeGood F C r) : ∀ t∈flagRelativeCodeTests C x,¬t.IsDiag := by
  have H := (mem_flagRelativeGood F C r x).mp hx
  intro t ht
  unfold flagRelativeCodeTests mergeCandidate at ht
  rcases mem_union.mp ht with h|h
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact H.2.2.2.1 i t hi
  · exact (H.2.2.2.2.1 t h).1

theorem flag_relative_good_weighted_sum (p : unitInterval) (r : ℕ) {ν ν' R : ℝ}
    (hν : 0<ν) (hν' : ν≤ν') (hR : 0≤R)
    (hTop : (Nat.card (RelativeMarkedAtlas q D L b):ℝ)≤ν^q*R)
    (hchild : (∑ y∈firstRoleCandidates F C,(p:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    (∑ x∈flagRelativeGood (q:=q) (D:=D) (L:=L) (b:=b) F C r,
      (p:ℝ)^(flagRelativeCodeTests C x).card)≤(n:ℝ)^q*ν'^q*R*(p:ℝ)^r := by
  letI : Fintype (RelativeMarkedAtlas q D L b) := Fintype.ofFinite _
  let B : Finset (RelativeMarkedAtlas q D L b) := univ
  let good := flagRelativeGood (q:=q) (D:=D) (L:=L) (b:=b) F C r
  let u : Set (Sym2 (Fin n)) := {t | ¬t.IsDiag}
  have hTop' : (B.card:ℝ)≤ν^q*R := by
    rw [show B.card=Nat.card (RelativeMarkedAtlas q D L b) by rw [show B=univ from rfl,card_univ,← Nat.card_eq_fintype_card]]
    exact hTop
  have HV (x : FlagRelativeCodeTuple n q D L b κ) (hx : x∈good) := (mem_flagRelativeGood F C r x).1 hx
  exact sharp_merged_family_weighted_count Sym2.toFinset u (fun t _=>sym2_support_nonempty t)
    p (firstRoleCandidates F C) B (firstRoleCandidate C) (flagRelativeTopTests C)
    good r n hν hν' hR hTop' hchild
    (fun x hx=>⟨mem_univ _,(HV x hx).1⟩)
    (fun x hx=>(HV x hx).2.1) (fun x hx=>(HV x hx).2.2.1)
    (fun x hx t ht=>(HV x hx).2.2.2.2.1 t ht |>.2)
    (fun x hx i t ht=>(HV x hx).2.2.2.1 i t ht)
    (fun x hx t ht=>(HV x hx).2.2.2.2.1 t ht |>.1)
    (fun x hx=>(HV x hx).2.2.2.2.2.ge)

end
end RandomThresholds
