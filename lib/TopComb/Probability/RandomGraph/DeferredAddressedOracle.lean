module

public import TopComb.Probability.RandomGraph.DeferredBlockCoupling

@[expose] public section

/-! # Actual adaptive addressed ridge blocks

A policy selects the next ridge and two fresh addresses using only the
revealed history. The primary address is for its arrival count, the auxiliary
address for all detailed graph query answers. A guarded finite decision tree
stops on exhausted fuel/addresses or an invalid request. This realizes the
actual deferred graph law with conditional offspring tails at each node.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical NNReal

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A X : Type} [DecidableEq A]

/-- A completed addressed ridge test records the chosen ridge, primary
address, and number of successful arrivals. -/
structure AddressedRidgeRecord (V A : Type) where
  /-- The tested ridge. -/
  ridge : Finset V
  /-- The address of the count. -/
  address : A
  /-- The number of vertices that arrive at the test. -/
  count : ℕ

/-- History visible to the online address-selection and scheduling policy. -/
structure AddressedRidgeState (V A X : Type) [DecidableEq V] where
  /-- The state of the exploration of the cliques. -/
  oracle : CliqueOracleState V
  /-- The constraints on the graph that are known so far. -/
  evidence : DeferredEvidence V
  /-- The data of the policy. -/
  data : X
  /-- The records of the completed tests. -/
  log : List (AddressedRidgeRecord V A)

/-- A policy cannot inspect unobserved graph edges. Its update sees only the
old history, tested ridge, and newly revealed oracle state. -/
structure AddressedRidgePolicy (V A X : Type) [DecidableEq V] where
  /-- The next ridge to test, with the addresses for its count and for its auxiliary observation. -/
  choose : AddressedRidgeState V A X → Option (Finset V × A × A)
  /-- The new data after a test, from the old and the new state of the exploration. -/
  update : X → CliqueOracleState V → Finset V → CliqueOracleState V → X

/-- The number of vertices that arrive between two states of the exploration. -/
def ridgeResultCount (old new : CliqueOracleState V) : ℕ :=
  new.breadth.arrived.card - old.breadth.arrived.card

theorem ridgeResultCount_le (old new : CliqueOracleState V) :
    ridgeResultCount old new ≤ Fintype.card V :=
  (Nat.sub_le _ _).trans (card_le_univ _)

theorem ridgeResultCount_eval_test (G : SimpleGraph V) (state : CliqueOracleState V)
    (S : Finset V) :
    ridgeResultCount state ((state.test S).eval G) = (ridgeArrivals G state.breadth.arrived S).card := by
  simp only [ridgeResultCount,CliqueOracleState.test,BundleProgram.eval_bind,eval_candidateBatch_outside,
    BundleProgram.eval]
  rw [card_union_of_disjoint (ridgeArrivals_disjoint G state.breadth.arrived S)]
  omega

/-- Conditions checked before making the next graph request. In particular
all positive evidence lies among previously arrived vertices. -/
def AddressedRidgeState.valid (d : ℕ) (state : AddressedRidgeState V A X)
    (S : Finset V) : Prop :=
  S.card=d ∧ S ⊆ state.oracle.breadth.arrived ∧
    state.evidence.loopless ∧ state.evidence.present ⊆ rootEdgeSet state.oracle.breadth.arrived

/-- The state after the test of the ridge `S` at the address `a`, for a given sequence of answers. -/
def AddressedRidgeState.after (P : AddressedRidgePolicy V A X)
    (state : AddressedRidgeState V A X) (S : Finset V) (a : A)
    (t : (state.oracle.test S).Path) : AddressedRidgeState V A X :=
  let test := state.oracle.test S
  let new := test.pathResult t
  ⟨new,BundleProgram.recordTranscript state.evidence (test.pathTranscript t),
    P.update state.data state.oracle S new,
    state.log ++ [⟨S,a,ridgeResultCount state.oracle new⟩]⟩

/-- Build the actual finite address-indexed count tree. -/
def runAddressedRidgeTree (P : AddressedRidgePolicy V A X) (d : ℕ) :
    ℕ → Finset A → AddressedRidgeState V A X →
      AdaptiveCountTree (SimpleGraph V) A (AddressedRidgeState V A X)
  | 0,_,state => .pure state
  | fuel+1,avail,state =>
    match P.choose state with
    | none => .pure state
    | some (S,a,aux) =>
      if state.valid d S ∧ a∈avail ∧ aux∈avail.erase a then
        checkedBlock (state.oracle.test S) (ridgeResultCount state.oracle) (Fintype.card V)
          (ridgeResultCount_le state.oracle) a aux state
          (fun t => runAddressedRidgeTree P d fuel ((avail.erase a).erase aux)
            (state.after P S a t))
      else .pure state

/-- Freshness is unconditional, even on impossible paths. -/
theorem runAddressedRidgeTree_fresh (P : AddressedRidgePolicy V A X) (d fuel : ℕ)
    (avail : Finset A) (state : AddressedRidgeState V A X) :
    (runAddressedRidgeTree P d fuel avail state).FreshAddresses avail := by
  induction fuel generalizing avail state with
  | zero => trivial
  | succ fuel ih =>
    unfold runAddressedRidgeTree
    cases hc : P.choose state with
    | none => trivial
    | some opt =>
      obtain ⟨S,a,aux⟩ := opt
      by_cases h : state.valid d S ∧ a∈avail ∧ aux∈avail.erase a
      · simp only [ite_eq_left h]
        exact checkedBlock_freshAddresses _ _ _ _ a aux state _ avail h.2.1 h.2.2
          (fun t => ih _ _)
      · simp only [ite_eq_right h]; trivial

/-- Genuine conditional Poisson upper-tail bound throughout the actual
addressed query tree. The only scalar inputs are the Bernoulli-to-Poisson
rate comparison and the global rate bound. -/
theorem runAddressedRidgeTree_poissonBounded (P : AddressedRidgePolicy V A X)
    (p q : I) (a rate : ℝ≥0) (d fuel : ℕ) (avail : Finset A)
    (state : AddressedRidgeState V A X)
    (hq : (p:ℝ)^d≤q) (ha : (q:ℝ)≤1-Real.exp (-(a:ℝ)))
    (hrate : Fintype.card V • a ≤ rate) :
    AdaptiveCountTree.PoissonBounded (G(V,p)) rate (Fintype.card V) state.evidence.event
      (runAddressedRidgeTree P d fuel avail state) := by
  induction fuel generalizing avail state with
  | zero => trivial
  | succ fuel ih =>
    unfold runAddressedRidgeTree
    cases hc : P.choose state with
    | none => trivial
    | some opt =>
      obtain ⟨S,addr,aux⟩ := opt
      by_cases h : state.valid d S ∧ addr∈avail ∧ aux∈avail.erase addr
      · simp only [ite_eq_left h]
        apply checkedBlock_poissonBounded p rate
        · intro k hk
          simp_rw [ridgeResultCount_eval_test]
          obtain ⟨hcard,hS,hloop,hknown⟩ := h.1
          have hb := real_ridgeArrivals_le_poisson p q state.evidence
            state.oracle.breadth.arrived S a k hloop hS hknown (by simpa [hcard] using hq) ha
          exact hb.trans (mul_le_mul_of_nonneg_right
            (poissonTail_mono_rate ((nsmul_le_nsmul_left (show 0≤a by exact zero_le)
              (card_le_univ (Finset.univ \ state.oracle.breadth.arrived))).trans hrate) k)
            measureReal_nonneg)
        · intro t
          exact ih ((avail.erase addr).erase aux) (state.after P S addr t)
      · simp only [ite_eq_right h]; trivial

/-- Direct graph execution of the same guarded policy. -/
def runAddressedRidgeActual (P : AddressedRidgePolicy V A X) (d : ℕ) (G : SimpleGraph V) :
    ℕ → Finset A → AddressedRidgeState V A X → AddressedRidgeState V A X
  | 0,_,state => state
  | fuel+1,avail,state =>
    match P.choose state with
    | none => state
    | some (S,a,aux) =>
      if state.valid d S ∧ a∈avail ∧ aux∈avail.erase a then
        runAddressedRidgeActual P d G fuel ((avail.erase a).erase aux)
          (state.after P S a ((state.oracle.test S).actualPath G))
      else state

namespace AdaptiveCountTree

/-- The result of the computation at the sample point `x`. -/
def eval {Ω A β : Type} (x : Ω) : AdaptiveCountTree Ω A β → β
  | .pure y => y
  | .ask _ _ obs _ next => eval x (next (obs x))

theorem eval_eq_pathResult {Ω A β : Type} (x : Ω) (P : AdaptiveCountTree Ω A β) :
    P.eval x = P.pathResult (P.actualPath x) := by
  induction P with
  | pure y => rfl
  | ask _ _ obs _ next ih => exact ih (obs x)

end AdaptiveCountTree

/-- Actual execution and the count-tree observation path compute the same
state, including all previously revealed graph evidence. -/
theorem pathResult_runAddressedRidgeTree (P : AddressedRidgePolicy V A X) (d : ℕ)
    (G : SimpleGraph V) (fuel : ℕ) (avail : Finset A) (state : AddressedRidgeState V A X) :
    (runAddressedRidgeTree P d fuel avail state).pathResult
       ((runAddressedRidgeTree P d fuel avail state).actualPath G) =
      runAddressedRidgeActual P d G fuel avail state := by
  rw [← AdaptiveCountTree.eval_eq_pathResult]
  induction fuel generalizing avail state with
  | zero => rfl
  | succ fuel ih =>
    unfold runAddressedRidgeTree runAddressedRidgeActual
    cases hc : P.choose state with
    | none => rfl
    | some opt =>
      obtain ⟨S,a,aux⟩ := opt
      by_cases h : state.valid d S ∧ a∈avail ∧ aux∈avail.erase a
      · simp only [ite_eq_left h,checkedBlock,BundleProgram.observeBlock,
          AdaptiveCountTree.eval,BundleProgram.observePath,
          Equiv.symm_apply_apply,BundleProgram.pathResult_actualPath,BundleProgram.observeCount,
          ite_true]
        exact ih _ _
      · simp only [ite_eq_right h,AdaptiveCountTree.eval]


namespace AdaptiveCountTree

/-- Pointwise domination along the observed path, expressed without a
dependent path argument for recursion through actual graph programs. -/
def evalDominated {Ω A β : Type} (x : Ω) (upper : A → ℕ) :
    AdaptiveCountTree Ω A β → Prop
  | .pure _ => True
  | .ask a _ obs cnt next => cnt (obs x) ≤ upper a ∧ evalDominated x upper (next (obs x))

theorem evalDominated_iff {Ω A β : Type} (x : Ω) (upper : A → ℕ)
    (P : AdaptiveCountTree Ω A β) :
    P.evalDominated x upper ↔ P.PathDominated upper (P.actualPath x) := by
  induction P with
  | pure y => rfl
  | ask _ _ obs _ next ih =>
    simp only [evalDominated,actualPath,PathDominated,ih]

end AdaptiveCountTree

/-- Every completed count record in the actual exploration is dominated at
its own online primary address. This applies to the full path law, not
merely the marginal at an individual ridge. -/
theorem actual_log_count_le_of_dominated (P : AddressedRidgePolicy V A X) (d : ℕ)
    (G : SimpleGraph V) (fuel : ℕ) (avail : Finset A) (state : AddressedRidgeState V A X)
    (upper : A → ℕ)
    (hstart : ∀ r ∈ state.log, r.count ≤ upper r.address)
    (hdom : (runAddressedRidgeTree P d fuel avail state).PathDominated upper
      ((runAddressedRidgeTree P d fuel avail state).actualPath G)) :
    ∀ r ∈ (runAddressedRidgeActual P d G fuel avail state).log, r.count ≤ upper r.address := by
  rw [← AdaptiveCountTree.evalDominated_iff] at hdom
  induction fuel generalizing avail state with
  | zero => exact hstart
  | succ fuel ih =>
    unfold runAddressedRidgeTree at hdom
    unfold runAddressedRidgeActual
    cases hc : P.choose state with
    | none => exact hstart
    | some opt =>
      obtain ⟨S,a,aux⟩ := opt
      rw [hc] at hdom
      by_cases h : state.valid d S ∧ a∈avail ∧ aux∈avail.erase a
      · simp only [ite_eq_left h,checkedBlock,BundleProgram.observeBlock,
          AdaptiveCountTree.evalDominated,BundleProgram.observePath,
          Equiv.symm_apply_apply,BundleProgram.pathResult_actualPath,
          BundleProgram.observeCount,ite_true] at hdom
        simp only [ite_eq_left h]
        apply ih _ _ ?_ hdom.2.2
        intro r hr
        have hr' : r ∈ state.log ++ [⟨S,a,
          ridgeResultCount state.oracle ((state.oracle.test S).eval G)⟩] := by
          simpa [AddressedRidgeState.after,BundleProgram.pathResult_actualPath] using hr
        rcases List.mem_append.1 hr' with hr | hr
        · exact hstart r hr
        · have he := List.mem_singleton.1 hr
          subst r
          exact hdom.1
      · simp only [ite_eq_right h]
        exact hstart

end TopComb.RandomGraph
