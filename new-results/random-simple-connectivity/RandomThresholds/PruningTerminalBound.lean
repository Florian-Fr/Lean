import RandomThresholds.PruningTerminalClassification

/-! Local group order and vertex-space size bound on the actual terminal
voltage cover, and resulting universal-cover spanning-tree interval bound. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)

theorem terminal_group_card
    (hp : ∀ c : X.normalize.GraphComponent, Nonempty (X.normalize.ComponentF c) →
      ∀ b : X.normalize.ComponentV c, Nonempty ((X.NormComponent c).WordClass b b ≃*
        Multiplicative (ZMod 2))) (i : X.TerminalIndex) :
    Finite (blockGroup X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot i) ∧
      Nat.card (blockGroup X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot i) ≤ 2 := by
  classical
  cases i with
  | inl v =>
    have huniq : ∀ d e : Dart (X.terminalE (toLex (.inl v))),
        (X.terminalBlock (toLex (.inl v))).start d =
        (X.terminalBlock (toLex (.inl v))).start e → d = e := by
      intro d e h
      exact d.1.elim
    let Y := X.terminalBlock (toLex (.inl v))
    let a := X.terminalRoot (toLex (.inl v))
    have : Subsingleton (Y.WordClass a a) := by
      refine ⟨fun u v => ?_⟩
      have h (q : Y.WordClass a a) : q = WordClass.id a := by
        induction q using Quotient.inductionOn with
        | _ q => exact WordClass.sound (Y.singletonGerm_null huniq q.2)
      exact (h u).trans (h v).symm
    change Finite (Y.WordClass a a) ∧ Nat.card (Y.WordClass a a) ≤ 2
    exact ⟨inferInstance,by rw [Nat.card_of_subsingleton (WordClass.id (X := Y) a)]; decide⟩
  | inr c =>
    let b : X.normalize.ComponentV c := X.terminalRoot (toLex (.inr c))
    change Finite ((X.NormComponent c).WordClass b b) ∧
      Nat.card ((X.NormComponent c).WordClass b b) ≤ 2
    by_cases h : Nonempty (X.normalize.ComponentF c)
    · obtain ⟨eq⟩ := hp c h b
      have hf : Finite ((X.NormComponent c).WordClass b b) :=
        Finite.of_equiv _ eq.toEquiv.symm
      refine ⟨hf,?_⟩
      rw [Nat.card_congr eq.toEquiv]
      change Nat.card (ZMod 2) ≤ 2
      rw [Nat.card_eq_fintype_card,ZMod.card]
    · have := X.normGraphOnly_word_subsingleton c (not_nonempty_iff.mp h) b
      exact ⟨inferInstance,by rw [Nat.card_of_subsingleton (WordClass.id (X := X.NormComponent c) b)]; decide⟩

theorem terminal_vertex_card [Finite E] (M : ℕ) (hM : 2 ≤ M)
    (hp : ∀ c : X.normalize.GraphComponent, Nonempty (X.normalize.ComponentF c) →
      Nat.card (X.normalize.ComponentV c) ≤ M) (i : X.TerminalIndex) :
    Finite (X.terminalV i) ∧ Nat.card (X.terminalV i) ≤ M := by
  classical
  cases i with
  | inl v =>
    change Finite PUnit ∧ Nat.card PUnit ≤ M
    exact ⟨inferInstance,by simpa using (show 1 ≤ M by omega)⟩
  | inr c =>
    change Finite (X.normalize.ComponentV c) ∧ Nat.card (X.normalize.ComponentV c) ≤ M
    have : Finite X.NormalVertex := Finite.of_surjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
    refine ⟨inferInstance,?_⟩
    by_cases h : Nonempty (X.normalize.ComponentF c)
    · exact hp c h
    · obtain ⟨eq⟩ := X.normGraphOnly_two_vertices c (not_nonempty_iff.mp h)
      rw [Nat.card_congr eq]
      simpa using hM

variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _

/-- No assumptions about fundamental-group order are left in the metric
bound once the normalized pure components are classified and their size
bounded. Graph-only blocks and singleton connector stars are automatic. -/
theorem terminal_classified_cover_metric [Finite E] (hTree : A.IsTree)
    (M : ℕ) (hM : 2 ≤ M)
    (hp : ∀ c : X.normalize.GraphComponent, Nonempty (X.normalize.ComponentF c) →
      ∀ b : X.normalize.ComponentV c, Nonempty ((X.NormComponent c).WordClass b b ≃*
        Multiplicative (ZMod 2)))
    (hv : ∀ c : X.normalize.GraphComponent, Nonempty (X.normalize.ComponentF c) →
      Nat.card (X.normalize.ComponentV c) ≤ M) :
    ∃ T : SimpleGraph (X.TerminalDeckGroup A hA × V), ∃ hT : T.IsTree,
      T ≤ (X.terminalCover A hA).dartGraph ∧
      CoversIntervals hT id id (X.terminalCover A hA).dartGraph (2*M) := by
  let (i : X.TerminalIndex) : Finite (X.terminalV i) := (X.terminal_vertex_card M hM hv i).1
  let (i : X.TerminalIndex) : Finite
    (blockGroup X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot i) :=
      (X.terminal_group_card hp i).1
  apply X.terminal_cover_metric A hA hTree (2*M)
  intro i
  exact le_trans (Nat.mul_le_mul (X.terminal_group_card hp i).2 (X.terminal_vertex_card M hM hv i).2)
    (Nat.le_succ _)

#print axioms terminal_group_card
#print axioms terminal_vertex_card
#print axioms terminal_classified_cover_metric
end
end RandomThresholds.TriComplex
