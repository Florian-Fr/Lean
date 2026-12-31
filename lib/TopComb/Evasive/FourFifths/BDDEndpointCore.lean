module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
open TopComb.Evasive.FourFifths.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem allNormalization : AllRange (fun i => normalizedOK ones zeros equationsA[i]! (eqData i)) 0 22 :=
  checkRange_sound normCheck_sound (s:=0) (n:=22) (by rfl)
theorem allRoots : AllRange (fun i => rootOK eqData nodeAt i (rootAt i)) 0 22 :=
  checkRange_sound rootCheck_sound (s:=0) (n:=22) (by rfl)

theorem equations_size : equationsA.size=22 := by rfl

theorem root_true_of_orig (w : Base) (ho : ∀ i∈ones,w i=true)
    (hz : ∀ i∈zeros,w i=false)
    (he : ∀ e∈equations,eqValue w e=0) (k : Nat) (hk : k<22) :
    augmented w eqData nodeAt (rootAt k)=true := by
  have hn := allNormalization k hk
  have hr := allRoots k hk
  simp only [Nat.zero_add] at hn hr
  have hk' : k<equationsA.size := by rw [equations_size]; exact hk
  have hm : equationsA[k]!∈equations := by
    unfold equations
    rw [getElem!_pos equationsA k hk']
    exact Array.mem_def.mp (Array.getElem_mem hk')
  exact root_sound w eqData nodeAt k _ hr (normalized_sound w ones zeros ho hz _ _ hn (he _ hm))

theorem exists_satisfying_assignment_of_checks
    (hn : AllRange (fun i => nodeOK eqData nodeAt i) 0 8796)
    (hC : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i =
        some (fastDb i)) 0 38048)
    (w : Base)
    (ho : ∀ i∈ones,w i=true) (hz : ∀ i∈zeros,w i=false)
    (ha : ∀ a∈arcs,w a.1=true→w a.2=true)
    (he : ∀ e∈equations,eqValue w e=0)
    (hc : ∀ c∈clauses,(∃ i∈c.1,w i=true) ∨ ∃ i∈c.2,w i=false) :
    ∃ a : Nat→Bool, ∀ i<38048, ClauseSat a (fastDb i) := by
  refine ⟨augmented w eqData nodeAt,?_⟩
  intro i hi
  have hv := hC i hi
  simp only [Nat.zero_add] at hv
  exact originClause_sound w eqData nodeAt 3754 8796 22 prefixAt rootAt originAt
    (fun j _ c h => prefixAt_sound w ho hz ha hc j c h)
    (fun j hj => by simpa only [Nat.zero_add] using hn j hj)
    (root_true_of_orig w ho hz he) i _ hv
#print axioms exists_satisfying_assignment_of_checks
end TopComb.Evasive.FourFifths.BDDSemantics

