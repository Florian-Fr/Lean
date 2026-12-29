module

public import TopComb.Probability.RandomGraph.DeferredBundlePaths
public import TopComb.Probability.RandomGraph.NewmanOracleProbability

@[expose] public section

/-! # Full conditional ridge-block coupling preserving all actual history -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical NNReal

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A count observation followed by a full path observation, with impossible
count/history combinations immediately stopped. -/
def checkedBlock {A α β : Type} (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ)
    (hcnt : ∀ x,cnt x≤N) (a aux : A) (fallback : β)
    (next : P.Path → AdaptiveCountTree (SimpleGraph V) A β) :
    AdaptiveCountTree (SimpleGraph V) A β :=
  P.observeBlock cnt N hcnt a aux fun j t =>
    if cnt (P.pathResult t)=j.val then next t else .pure fallback

omit [Fintype V] in
theorem checkedBlock_poissonBounded {A α β : Type} (p : I) (rate : ℝ≥0)
    (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ) (hcnt : ∀ x,cnt x≤N)
    (a aux : A) (fallback : β) (E : DeferredEvidence V)
    (next : P.Path → AdaptiveCountTree (SimpleGraph V) A β)
    (hcount : ∀ k≤N, (G(V,p)).real (E.event ∩ {G | k≤cnt (P.eval G)}) ≤
      poissonTail rate k * (G(V,p)).real E.event)
    (hnext : ∀ t, AdaptiveCountTree.PoissonBounded (G(V,p)) rate N
      (BundleProgram.recordTranscript E (P.pathTranscript t)).event (next t)) :
    AdaptiveCountTree.PoissonBounded (G(V,p)) rate N E.event
      (checkedBlock P cnt N hcnt a aux fallback next) := by
  change Monotone (Fin.val : Fin (N+1) → ℕ) ∧ (∀ j : Fin (N+1), j.val≤N) ∧ _ ∧ _
  refine ⟨fun _ _ h => h,fun j => Nat.le_of_lt_succ j.isLt,hcount,?_⟩
  intro j
  change Monotone (fun _ : Fin (P.pathIndex+1) => (0:ℕ)) ∧
    (∀ _ : Fin (P.pathIndex+1), (0:ℕ)≤N) ∧ _ ∧ _
  refine ⟨fun _ _ _ => le_rfl,fun _ => Nat.zero_le _,?_,?_⟩
  · intro k hk
    cases k with
    | zero => simp
    | succ k => simp; exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · intro i
    let t := P.pathEquiv.symm i
    change AdaptiveCountTree.PoissonBounded (G(V,p)) rate N
      ((E.event ∩ {G | P.observeCount cnt N hcnt G=j}) ∩ {G | P.observePath G=i})
      (if cnt (P.pathResult t)=j.val then next t else .pure fallback)
    by_cases hj : cnt (P.pathResult t)=j.val
    · have he := P.observeBlock_event cnt N hcnt E j t hj
      have hi : P.pathEquiv t=i := Equiv.apply_symm_apply _ _
      rw [hi] at he
      rw [ite_eq_left hj]
      change AdaptiveCountTree.PoissonBounded (G(V,p)) rate N
        ((E.event ∩ {G | P.observeCount cnt N hcnt G=j}) ∩ {G | P.observePath G=i}) (next t)
      rw [he]
      exact hnext t
    · rw [ite_eq_right hj]
      trivial

variable {A : Type} [DecidableEq A]

omit [Fintype V] [DecidableEq V] in
theorem checkedBlock_freshAddresses {α β : Type}
    (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ) (hcnt : ∀ x,cnt x≤N)
    (a aux : A) (fallback : β) (next : P.Path → AdaptiveCountTree (SimpleGraph V) A β)
    (S : Finset A) (ha : a∈S) (haux : aux∈S.erase a)
    (hnext : ∀ t, (next t).FreshAddresses ((S.erase a).erase aux)) :
    (checkedBlock P cnt N hcnt a aux fallback next).FreshAddresses S := by
  refine ⟨ha,fun j => ⟨haux,fun i => ?_⟩⟩
  dsimp only [checkedBlock,BundleProgram.observeBlock] at *
  split_ifs
  · exact hnext _
  · trivial

end TopComb.RandomGraph
