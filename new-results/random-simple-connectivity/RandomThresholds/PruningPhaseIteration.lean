import RandomThresholds.PruningFrozenIsolation

/-! Exact quantitative iteration of genuine pruning alternatives:
freeze small closed components, collapse a free-rich family, or prune
many disjoint clean leaves through simultaneous cap exchange. The
geometric margin is stated as active ≤ K times actual gain. Every
selected phase has depth ≤ L and shrinks active mass by 1/K. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F)

structure ActiveConfig (M : ℕ) where
  state : FaceState X.incident
  frozen : FrozenFaces X state
  independent : LinearIndependent ℚ (fun f : OldFace state => X.faceChain (K := ℚ) f.1)
  small : frozen.bounded X M
  isolated : frozen.isolated X

def ActiveConfig.active {M : ℕ} (C : ActiveConfig X M) : ℕ := C.frozen.active X C.state

variable {M : ℕ} (A : ActiveConfig X M)

theorem independent_subset {S T : FaceState X.incident} (h : T.faces ⊆ S.faces)
    (hB : LinearIndependent ℚ (fun f : OldFace S => X.faceChain (K := ℚ) f.1)) :
    LinearIndependent ℚ (fun f : OldFace T => X.faceChain (K := ℚ) f.1) :=
  hB.comp (fun f : OldFace T => (⟨f.1,h f.2⟩ : OldFace S))
    (fun _ _ he => Subtype.ext (congrArg (fun f : OldFace S => f.1) he))

/-- A real gain bound from exact cardinality deletion. -/
theorem geometric_gain (old new gain K : ℕ) (hK : 1 ≤ K)
    (hgain : old ≤ K*gain) (hdrop : new+gain ≤ old) :
    (new:ℝ) ≤ (1-1/(K:ℝ))*(old:ℝ) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h₁ : (old:ℝ) ≤ (K:ℝ)*(gain:ℝ) := by exact_mod_cast hgain
  have h₂ : (new:ℝ)+(gain:ℝ) ≤ (old:ℝ) := by exact_mod_cast hdrop
  have h₃ : (old:ℝ)/(K:ℝ) ≤ gain := (div_le_iff₀ hk).mpr (by nlinarith)
  rw [sub_mul,one_mul,one_div_mul_eq_div]
  linarith

/-- An actual phase result, with concrete finite history and bound on
the number of parallel collapse layers. -/
structure PhaseResult (L K : ℕ) where
  next : ActiveConfig X M
  depth : ℕ
  history : StateHistory X A.state next.state depth
  depthBound : depth ≤ L
  shrink : (next.active X : ℝ) ≤ (1-1/(K:ℝ))*(A.active X:ℝ)

/-- Freeze a genuinely closed union with intrinsic component size bound.
It changes neither cells nor deck metric. -/
noncomputable def freezePhase (K L : ℕ) (hK : 1 ≤ K)
    (P : FrozenFaces X A.state) (hsub : A.frozen.faces ⊆ P.faces)
    (hsmall : P.bounded X M) (hiso : P.isolated X)
    (hgain : A.active X ≤ K*(P.faces.card-A.frozen.faces.card)) :
    PhaseResult X A L K := by
  have h₁ := Finset.card_sdiff_add_card_eq_card hsub
  have h₂ := Finset.card_sdiff_add_card_eq_card P.sub
  have h₃ := Finset.card_sdiff_add_card_eq_card A.frozen.sub
  have h₄ := Finset.card_le_card hsub
  let next : ActiveConfig X M := ⟨A.state,P,A.independent,hsmall,hiso⟩
  have hdrop : next.active X + (P.faces.card-A.frozen.faces.card) ≤ A.active X := by
    change (A.state.faces \ P.faces).card + _ ≤ (A.state.faces \ A.frozen.faces).card
    omega
  exact ⟨next,0,.nil _,Nat.zero_le _,geometric_gain _ _ _ _ hK hgain hdrop⟩

/-- Run one actual free-rich parallel round. -/
noncomputable def freePhase (K L : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (R : FreeStep A.state) (hgain : A.active X ≤ K*R.remove.card) :
    PhaseResult X A L K := by
  let P := A.frozen.afterFree X R
  let next : ActiveConfig X M :=
    ⟨R.reduced,P,independent_subset X Finset.sdiff_subset A.independent,
      A.frozen.bounded_congr X P rfl M A.small,A.frozen.free_isolated X A.isolated R⟩
  have hdrop := A.frozen.free_active_drop X R
  exact ⟨next,1,.free R (.nil _),hL,geometric_gain _ _ _ _ hK hgain hdrop.le⟩

/-- Run the actual simultaneous clean-leaf cap and BFS phase. -/
noncomputable def capPhase (K L : ℕ) (hK : 1 ≤ K)
    (C : CapSwap A.state (X.faceChain (K := ℚ)))
    (Geo : CapSwapGeometry X A.state (X.faceChain (K := ℚ)) C)
    (Dual : CleanDiskDualData X C)
    [Nonempty E] [Nonempty (OldFace A.state)]
    (hact : C.activeDisks X A.frozen)
    (hL : ∀ i ∈ C.P, (diskSet X C i).card ≤ L)
    (hthree : ∀ i ∈ C.P, 3 ≤ (C.D i).card)
    (hgain : A.active X ≤ K*(2*C.P.card)) :
    PhaseResult X A L K := by
  let hprotect := C.activeDisks_protect X A.frozen hact
  let T := capPhaseEnd X C A.independent Dual L
  let P := A.frozen.afterCapPhase X C A.independent Dual hprotect L
  have hsmall : P.bounded X M := A.frozen.bounded_congr X P
    (A.frozen.afterCap X C hprotect |>.afterSchedule_faces X
      (capPhaseParallel X C A.independent Dual) L) M A.small
  have hB : LinearIndependent ℚ (fun f : OldFace T => X.faceChain (K := ℚ) f.1) :=
    independent_subset X Finset.sdiff_subset (C.newState_linearIndependent A.independent)
  let next : ActiveConfig X M := ⟨T,P,hB,hsmall,A.frozen.capPhase_isolated X C A.independent Dual A.isolated hact L⟩
  have hdrop := A.frozen.cap_active_drop X C A.independent Dual hprotect L hL hthree
  exact ⟨next,L,capPhaseHistory X C Geo A.independent Dual L,le_rfl,
    geometric_gain _ _ _ _ hK hgain hdrop⟩

/-- Idle after reaching actual terminal active mass zero. -/
noncomputable def idlePhase (L K : ℕ) (hz : A.active X = 0) :
    PhaseResult X A L K :=
  ⟨A,0,.nil _,Nat.zero_le _,by rw [hz]; simp⟩

/-- The three real geometric alternatives, with each gain quantified
on active faces only. In the application the near-surface margin and
small closed components supply these exact data for every state. -/
inductive PhaseAlternative (L K : ℕ) : Type 1
  | freeze (P : FrozenFaces X A.state) (hsub : A.frozen.faces ⊆ P.faces)
      (hsmall : P.bounded X M) (hiso : P.isolated X)
      (hgain : A.active X ≤ K*(P.faces.card-A.frozen.faces.card))
  | free (R : FreeStep A.state) (hgain : A.active X ≤ K*R.remove.card)
  | cap (C : CapSwap A.state (X.faceChain (K := ℚ)))
      (Geo : CapSwapGeometry X A.state (X.faceChain (K := ℚ)) C)
      (Dual : CleanDiskDualData X C)
      (nonemptyE : Nonempty E) (nonemptyF : Nonempty (OldFace A.state))
      (hact : C.activeDisks X A.frozen)
      (hL : ∀ i ∈ C.P, (diskSet X C i).card ≤ L)
      (hthree : ∀ i ∈ C.P, 3 ≤ (C.D i).card)
      (hgain : A.active X ≤ K*(2*C.P.card))

noncomputable def PhaseAlternative.result {L K : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (H : PhaseAlternative X A L K) : PhaseResult X A L K := by
  cases H with
  | freeze P hsub hs hiso hg => exact freezePhase X A K L hK P hsub hs hiso hg
  | free R hg => exact freePhase X A K L hK hL R hg
  | cap C Geo Dual hE hF hp hdepth hthree hg =>
    let : Nonempty E := hE
    let : Nonempty (OldFace A.state) := hF
    exact capPhase X A K L hK C Geo Dual hp hdepth hthree hg

variable (L K : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L)
variable (alternatives : ∀ A : ActiveConfig X M, 0 < A.active X →
  Nonempty (PhaseAlternative X A L K))

noncomputable def choosePhase (A : ActiveConfig X M) : PhaseResult X A L K := by
  classical
  by_cases h : A.active X = 0
  · exact idlePhase X A L K h
  · exact (Classical.choice (alternatives A (Nat.pos_of_ne_zero h))).result X A hK hL

noncomputable def phaseStates (n : ℕ) : ActiveConfig X M :=
  Nat.rec A (fun _ C => (choosePhase X L K hK hL alternatives C).next) n

theorem phase_history (n : ℕ) :
    ∃ d ≤ L*n, Nonempty (StateHistory X A.state (phaseStates X A L K hK hL alternatives n).state d) := by
  induction n with
  | zero => exact ⟨0,by simp,⟨.nil _⟩⟩
  | succ n ih =>
    obtain ⟨d,hd,⟨H⟩⟩ := ih
    let P := choosePhase X L K hK hL alternatives (phaseStates X A L K hK hL alternatives n)
    refine ⟨P.depth+d,?_,⟨H.append X P.history⟩⟩
    have h := P.depthBound
    rw [Nat.mul_succ]
    omega

theorem phase_mass_zero (n : ℕ) (hpos : 0 < A.active X)
    (hn : (K:ℝ)*Real.log (A.active X:ℝ) < (n:ℝ)) :
    (phaseStates X A L K hK hL alternatives n).active X = 0 := by
  let s := fun m => (phaseStates X A L K hK hL alternatives m).active X
  apply phase_zero_of_reciprocal s (by exact_mod_cast hK)
    (fun m => (choosePhase X L K hK hL alternatives (phaseStates X A L K hK hL alternatives m)).shrink)
  · exact hpos
  · exact hn

include hK hL alternatives
/-- After any phase budget exceeding K log(initial faces), all actual
remaining faces are frozen, the normalized terminal blocks have ≤3M
vertices, and the genuine history has at most L times the phase budget
parallel layers. -/
theorem phase_terminal (n : ℕ) (hpos : 0 < A.active X)
    (hn : (K:ℝ)*Real.log (A.active X:ℝ) < (n:ℝ)) :
    ∃ T : ActiveConfig X M, ∃ d ≤ L*n, Nonempty (StateHistory X A.state T.state d) ∧
      T.active X = 0 ∧
      (∀ c : (stateComplex X T.state).normalize.GraphComponent,
        Nonempty ((stateComplex X T.state).normalize.ComponentF c) →
        Nat.card ((stateComplex X T.state).normalize.ComponentV c) ≤ 3*M) := by
  let T := phaseStates X A L K hK hL alternatives n
  obtain ⟨d,hd,H⟩ := phase_history X A L K hK hL alternatives n
  have hz := phase_mass_zero X A L K hK hL alternatives n hpos hn
  exact ⟨T,d,hd,H,hz,fun c hc => T.frozen.component_vertex_bound X c M T.small hz hc⟩

#print axioms freePhase
#print axioms capPhase
#print axioms phase_terminal
end RandomThresholds.Pruning
