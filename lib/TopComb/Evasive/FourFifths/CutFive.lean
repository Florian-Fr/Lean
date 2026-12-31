module

public import TopComb.Evasive.FourFifths.EqualFive

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
open Set Finset TopComb TopComb.EvasiveProperties TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths
namespace Blocks

theorem bool_eq_false_of_le {a b : Bool} (h:a≤b) (hb:b=false) : a=false := by
  rw [hb] at h
  cases a <;> simp_all
  exact False.elim ((by decide : ¬ true ≤ false) h)

theorem bool_eq_true_of_le {a b : Bool} (h:a≤b) (ha:a=true) : b=true := by
  rw [ha] at h
  cases b <;> simp_all
  exact False.elim ((by decide : ¬ true ≤ false) h)

theorem cut_model {A R : Type} [AddCommGroup A] [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R]
    {f : GraphProperty (Vtx A R)} {d : ℕ}
    (obstruction : ∀ v : Value, ¬MarkedAxioms v)
    (hf : DecidesWithin f d) (hd:d<10*(Fintype.card A)^2)
    {p t : ℕ} [Fact p.Prime] (hA:Fintype.card A=p^t)
    (hr:Fintype.card R≤Fintype.card A)
    (small : ∀ T : Set (Vtx A R), T.ncard≤5*Fintype.card A → f.value (Three.clique T)=false)
    (full : f.value (Three.cross (restSet (A:=A) (R:=R)) restSetᶜ)=true)
    (allcut : ∀ j : Fin 5, f.value (Three.cross (blockSet (A:=A) (R:=R) j) (blockSet j)ᶜ)=true) :
    False := by
  classical
  let v := blockValue f (∅ : Set A)
  have hmono : ∀ H H' X X', H⊆H'→X⊆X'→v H X=true→v H' X'=true := by
    intro H H' X X' hH hX ht
    exact bool_eq_true_of_le (f.mono (blockEdges_mono Set.Subset.rfl hH hX)) ht
  have hiso : ∀ H X j,j∉X→neighbors H j=∅→v H X=false := by
    intro H X j hj hn
    apply bool_eq_false_of_le (f.mono (blockEdges_isolated_subset H X j hj hn))
    apply small
    rw [blockSet_compl_ncard]
    omega
  have h0 : ∀ X : Finset (Fin 5), X≠Finset.univ → v ∅ X=false := by
    intro X hX
    have hne : ∃ j : Fin 5,j∉X := by
      by_contra! h
      exact hX (Finset.eq_univ_of_forall h)
    obtain ⟨j,hj⟩:=hne
    exact hiso ∅ X j hj (by simp [neighbors])
  apply obstruction v
  refine {
    invariant := blockValue_invariant f ∅
    mono := hmono
    empty := ?_
    full := ?_
    isolated := hiso
    universal := ?_
    move := ?_
    euler := ?_
    hzero := ?_ }
  · intro H
    exact bool_eq_false_of_le (f.mono (blockEdges_unmarked_subset H))
      (small largeSet (by rw [largeSet_ncard]))
  · intro H
    exact bool_eq_true_of_le (f.mono (blockEdges_fullmarked_contains H)) full
  · intro H X j hj hn
    exact bool_eq_true_of_le (f.mono (blockEdges_universal_contains H X j hj hn)) (allcut j)
  · intro H X j hj ht
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hr
    exact bool_eq_true_of_le (blockValue_move f emb H X j hj) ht
  · intro X _ hX e O hXe hO
    let u := fun H : Finset E => v H X
    have hD := block_modDisk hf hd hA ∅ X (h0 X hX)
    have hi : ∀ H : Finset E, u (H.map (potentialEdgeEquiv e).toEmbedding)=u H := by
      intro H
      have h := blockValue_invariant f ∅ H X e
      rw [hXe] at h
      exact h
    exact markedCyclicEuler u (fun H H' h=>hmono H H' X X h (Finset.Subset.rfl))
      (h0 X hX) hD e O hi hO
  · intro X _ hX k hk
    exact block_hZero hf hd hA ∅ X (h0 X hX) hk


theorem cut_five_of_marked_obstruction (obstruction : ∀ v : Value, ¬MarkedAxioms v)
    {V : Type} [Fintype V] (f : GraphProperty V) {d q : ℕ}
    (hf : DecidesWithin f d) (hq : ∃ p t : ℕ,p.Prime∧0<t∧q=p^t)
    (hn : 5*q≤Fintype.card V) (hn' : Fintype.card V≤6*q) (hd : d<10*q^2)
    (T : Set V) (hT : T.ncard=q) : f.value (Three.cross T Tᶜ)=false := by
  classical
  by_cases heq : Fintype.card V=5*q
  · exact False.elim (equal_five_cards V f d q hf hq heq hd)
  by_contra! hnot
  have htrue : f.value (Three.cross T Tᶜ)=true := by
    cases h:f.value (Three.cross T Tᶜ) <;> simp_all
  let r := Fintype.card V-5*q
  have hn2 : Fintype.card V=5*q+r := by dsimp [r]; omega
  have hr : r≤q := by omega
  obtain ⟨p,t,hp,ht,hqt⟩ := hq
  have hq0 : q≠0 := by rw [hqt]; exact pow_ne_zero _ hp.ne_zero
  let : NeZero q := ⟨hq0⟩
  let : Fact p.Prime := ⟨hp⟩
  let e : Vtx (ZMod q) (Fin r) ≃ V := Fintype.equivOfCardEq (by simp [Vtx,hn2,ZMod.card])
  let g := f.transfer e
  have hg := hf.transfer e
  have hmodelcard : Fintype.card (Vtx (ZMod q) (Fin r))=5*q+r := by simp [Vtx,ZMod.card]
  have hsmall : ∀ S : Set (Vtx (ZMod q) (Fin r)), S.ncard≤5*Fintype.card (ZMod q) →
      g.value (Three.clique S)=false := by
    intro S hS
    exact Three.boundary_small_of_equal equal_five_cards g hg ⟨p,t,hp,ht,hqt⟩
      (by omega) hd S (by simpa [ZMod.card] using hS)
  have hfull : g.value (Three.cross (restSet (A:=ZMod q) (R:=Fin r)) restSetᶜ)=true :=
    Three.boundary_spanning_cut_of_equal equal_five_cards g hg ⟨p,t,hp,ht,hqt⟩
      hmodelcard hr hd restSet (by simp [restSet_ncard])
  have hall : ∀ j : Fin 5, g.value (Three.cross (blockSet (A:=ZMod q) (R:=Fin r) j) (blockSet j)ᶜ)=true := by
    intro j
    change f.value (potentialEdgeEquiv e '' Three.cross (blockSet j) (blockSet j)ᶜ)=true
    rw [Three.cross_image,Three.image_compl_equiv]
    have hc : (e '' (blockSet (A:=ZMod q) (R:=Fin r) j)).ncard=T.ncard := by
      rw [Set.ncard_image_of_injective _ e.injective,blockSet_ncard,ZMod.card,hT]
    rw [Three.cross_same_card f hc,htrue]
  exact cut_model obstruction hg (by simpa [ZMod.card] using hd) (by simpa [ZMod.card] using hqt)
    (by simpa [ZMod.card] using hr) hsmall hfull hall

end Blocks
end TopComb.Evasive.FourFifths

/-- info: 'TopComb.Evasive.FourFifths.Blocks.bool_eq_false_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.bool_eq_false_of_le

/-- info: 'TopComb.Evasive.FourFifths.Blocks.bool_eq_true_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.bool_eq_true_of_le

/-- info: 'TopComb.Evasive.FourFifths.Blocks.cut_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.cut_model

/-- info: 'TopComb.Evasive.FourFifths.Blocks.cut_five_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.cut_five_of_marked_obstruction
