module

public import TopComb.Probability.RandomGraph.DeferredReferenceSchedule
public import TopComb.Probability.RandomGraph.DeferredForestAddress
public import TopComb.Probability.RandomGraph.NewmanGraphAssembly
public import TopComb.Probability.RandomGraph.NewmanOracleAsymptotics

@[expose] public section

/-! # Actual addressed exploration probability of a regular downward bush

The offspring bound used by the count-tree observation can be the full
vertex count n. The deterministic virtual regular tree uses the smaller
coface cap D. The genuine iid Poisson law from the coupling makes these
two truncations independent choices.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Set unitInterval
open scoped Classical NNReal

namespace TopComb.RandomGraph

variable {V A X R : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype R]

/-- The actual graph event's probability, when every dominated actual path
forces a fixed-subtree witness in the iid Poisson address array. -/
theorem real_addressed_graph_event_le_regular (scheme : RidgeAddressScheme V A X)
    (p q : I) (a rate : ℝ≥0) (d D t fuel : ℕ) (avail : Finset A)
    (state : RefState V A X)
    (hq : (p:ℝ)^d≤q) (ha : (q:ℝ)≤1-Real.exp (-(a:ℝ)))
    (hrate : Fintype.card V • a ≤ rate)
    (bad : Set (SimpleGraph V)) (hbad : bad ⊆ state.evidence.event)
    (e : R → RegularPoissonAddress D d t ↪ A)
    (hdet : ∀ G ∈ bad, ∀ w : A → ℕ,
      (runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel avail state).PathDominated w
        ((runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel avail state).actualPath G) →
      ∃ r : R, regularPoissonSurvives D d t (fun b => w (e r b))) :
    (G(V,p)).real bad ≤
      (G(V,p)).real state.evidence.event * ((Fintype.card R : ℝ)*peelingProb d (rate:ℝ) t) := by
  let P := runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel avail state
  let W : Set P.Path := {l | ∃ G ∈ bad, P.actualPath G=l}
  let U : Set (A → ℕ) := {w | ∃ r : R, regularPoissonSurvives D d t (fun b => w (e r b))}
  by_cases hzero : (G(V,p)).real state.evidence.event=0
  · rw [hzero,zero_mul]
    exact (measureReal_mono hbad).trans_eq hzero
  have hs : bad ⊆ {G | G ∈ state.evidence.event ∧ P.actualPath G ∈ W} :=
    fun G hG => ⟨hbad hG,⟨G,hG,rfl⟩⟩
  have hW : ∀ leaf ∈ W, ∀ w : A → ℕ, P.PathDominated w leaf → w ∈ U := by
    rintro leaf ⟨G,hG,rfl⟩ w hw
    exact hdet G hG w hw
  have hu : ∀ x y : A → ℕ, x ≤ y → x ∈ U → y ∈ U := by
    rintro x y hxy ⟨r,hr⟩
    exact ⟨r,regularPoissonSurvives_mono D d t (fun b => hxy (e r b)) hr⟩
  have hprob := AdaptiveCountTree.real_event_le_poisson_address (G(V,p)) rate (Fintype.card V)
    state.evidence.event hzero P avail
    (runAddressedRidgeTree_fresh _ d fuel avail state)
    (runAddressedRidgeTree_poissonBounded _ p q a rate d fuel avail state hq ha hrate) W U hW hu
  exact (measureReal_mono hs).trans (hprob.trans
    (mul_le_mul_of_nonneg_left (real_any_regular_survival_le rate D d t e) measureReal_nonneg))

/-- A fixed seed and a word of length < L+1 determine a whole embedded
regular t-subtree inside depth L+t+1, tagged with the primary address. -/
def taggedSubtreeEmbedding (S D d L t : ℕ)
    (r : Fin S × RegularPoissonAddress D d (L+1)) :
    RegularPoissonAddress D d t ↪
      (Fin S × RegularPoissonAddress D d (L+t+1)) × Bool where
  toFun x := ((r.1,regularPrefixEmbedding D d t (L+t+1)
    (regularAddressList D d (L+1) r.2) (by
      have h := regularAddressList_length_lt D d (L+1) r.2
      omega) x),false)
  inj' := by
    intro x y he
    exact (regularPrefixEmbedding D d t (L+t+1)
      (regularAddressList D d (L+1) r.2) (by
        have h := regularAddressList_length_lt D d (L+1) r.2
        omega)).injective (congrArg (fun z => z.1.2) he)

/-- Number of possible subtree roots in the fixed finite regular array. -/
theorem card_seededSubtreeRoots_le (S D d L : ℕ) :
    Fintype.card (Fin S × RegularPoissonAddress D d (L+1)) ≤ S*(D*d+1)^(L+1) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_regularPoissonAddress_le D d (L+1))

end TopComb.RandomGraph
