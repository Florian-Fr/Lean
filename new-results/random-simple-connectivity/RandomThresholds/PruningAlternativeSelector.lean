import RandomThresholds.PruningFreezeUnion

/-! Select an actual phase from componentwise near-surface supply.
Small closed groups can all be frozen at once; the genuine all-free
round removes at least one face per three free edges; disjoint clean
leaf cap phases remove at least two faces per good leaf. The total
componentwise margin yields one of these actual alternatives with
loss only an explicit factor nine. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F I : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable [Fintype E] [Fintype F] [Nonempty E]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M)

/-- Actual geometric cap data, if a nonempty global family of good
leaves is available. Distinct components can supply different leaves
in this single disjoint family. -/
structure GoodLeafFamily (L : ℕ) where
  C : CapSwap A.state (X.faceChain (K := ℚ))
  Geo : CapSwapGeometry X A.state (X.faceChain (K := ℚ)) C
  Dual : CleanDiskDualData X C
  nonemptyF : Nonempty (OldFace A.state)
  active : C.activeDisks X A.frozen
  diskSize : ∀ i ∈ C.P, (diskSet X C i).card ≤ L
  diskThree : ∀ i ∈ C.P, 3 ≤ (C.D i).card

def GoodLeafFamily.count {L : ℕ} (C : Option (GoodLeafFamily X A L)) : ℕ :=
  match C with
  | none => 0
  | some C => C.C.P.card

/-- The local near-surface output has actual component mass, genuine
small freeze groups, actual free-edge supply and a genuine global
clean-leaf family. No phase outcome is assumed here. -/
structure ComponentSupply (L r : ℕ) where
  index : Finset I
  mass : I → ℕ
  freezeCount : I → ℕ
  freeCount : I → ℕ
  leafCount : I → ℕ
  massTotal : A.active X ≤ ∑ i ∈ index, mass i
  localMargin : ∀ i ∈ index, mass i ≤ r*(freezeCount i + freeCount i + leafCount i)
  frozenGroups : FreezeGroups (I := I) X A.frozen M
  freezeTotal : ∑ i ∈ index, freezeCount i ≤
    ∑ j ∈ frozenGroups.groups, (frozenGroups.faces j).card
  freeSets : I → Finset E
  freeDisjoint : (index : Set I).PairwiseDisjoint freeSets
  freeContained : ∀ i ∈ index, freeSets i ⊆ freeEdges A.state
  freeLocal : ∀ i ∈ index, freeCount i ≤ (freeSets i).card
  leaves : Option (GoodLeafFamily X A L)
  leafTotal : ∑ i ∈ index, leafCount i ≤ GoodLeafFamily.count X A leaves

theorem three_way_margin (a b c mass r : ℕ)
    (hm : mass ≤ 3*r*(a+b+c)) :
    mass ≤ (9*r)*a ∨ mass ≤ (9*r)*b ∨ mass ≤ (9*r)*c := by
  by_contra hn
  push Not at hn
  have H : 9*r*a+9*r*b+9*r*c = 3*(3*r*(a+b+c)) := by ring
  omega

variable {L r : ℕ} (P : ComponentSupply (I := I) X A L r)

theorem ComponentSupply.freeTotalBound :
    (∑ i ∈ P.index, P.freeCount i) ≤ (freeEdges A.state).card := by
  classical
  calc
    _ ≤ ∑ i ∈ P.index, (P.freeSets i).card := Finset.sum_le_sum P.freeLocal
    _ = (P.index.biUnion P.freeSets).card := (Finset.card_biUnion P.freeDisjoint).symm
    _ ≤ _ := Finset.card_le_card (by
      intro e he
      obtain ⟨i,hi,hei⟩ := Finset.mem_biUnion.mp he
      exact P.freeContained i hi hei)

theorem actual_free_gain :
    (freeEdges A.state).card ≤ 3*(allFreeStep A.state).remove.card := by
  classical
  let : DecidableRel X.incident := fun _ _ => Classical.propDecidable _
  have h := freeEdges_card_le A.state
    (fun f hf => ((actualTriangleGeometry X).incident_card A.state f hf).le)
  rw [allFreeStep_remove]
  exact h

theorem ComponentSupply.massBound :
    A.active X ≤ 3*r*((P.frozenGroups.frozen.faces.card-A.frozen.faces.card)+
      (allFreeStep A.state).remove.card+2*(GoodLeafFamily.count X A P.leaves)) := by
  classical
  have hlocal := Finset.sum_le_sum (s := P.index) P.localMargin
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hlocal
  rw [P.frozenGroups.gain]
  have hf := P.freeTotalBound X A
  have hfree := actual_free_gain X A
  have hg := P.freezeTotal
  have hc := P.leafTotal
  have hmass := P.massTotal
  have hsum : (∑ i ∈ P.index, P.freezeCount i) +
      (∑ i ∈ P.index, P.freeCount i) + (∑ i ∈ P.index, P.leafCount i) ≤
      3*((∑ j ∈ P.frozenGroups.groups,(P.frozenGroups.faces j).card)+
        (allFreeStep A.state).remove.card+2*GoodLeafFamily.count X A P.leaves) := by omega
  calc
    _ ≤ r*(3*((∑ j ∈ P.frozenGroups.groups,(P.frozenGroups.faces j).card)+
        (allFreeStep A.state).remove.card+2*GoodLeafFamily.count X A P.leaves)) :=
      hmass.trans (hlocal.trans (Nat.mul_le_mul_left r hsum))
    _ = _ := by ring

include P in
/-- Given actual component supply, choose one genuine phase with
margin K=9r. No abstract shrink/metric hypotheses are left. -/
theorem ComponentSupply.select (hpos : 0 < A.active X) :
    Nonempty (PhaseAlternative X A L (9*r)) := by
  classical
  have H := three_way_margin _ _ _ _ r (P.massBound X A)
  rcases H with h|h|h
  · exact ⟨.freeze P.frozenGroups.frozen P.frozenGroups.sub
      (P.frozenGroups.bounded A.small) (P.frozenGroups.isolated A.isolated) h⟩
  · exact ⟨.free (allFreeStep A.state) h⟩
  · cases he : P.leaves with
    | none =>
      simp [GoodLeafFamily.count,he] at h
      exact False.elim ((Nat.ne_of_gt hpos) h)
    | some C =>
      have h' : A.active X ≤ (9*r)*(2*C.C.P.card) := by simpa [GoodLeafFamily.count,he] using h
      exact ⟨.cap C.C C.Geo C.Dual inferInstance C.nonemptyF C.active C.diskSize C.diskThree h'⟩

#print axioms ComponentSupply.massBound
#print axioms ComponentSupply.select
end RandomThresholds.Pruning
