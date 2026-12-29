module

public import TopComb.Probability.RandomGraph.DeferredFiniteOnlineGood
public import TopComb.Probability.RandomGraph.NewmanFirstPhaseAssembly

@[expose] public section

/-! # The actual fixed-root bush tail from the verified finite online run -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Set unitInterval
open scoped Classical NNReal

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Transport the absence of ordinary bushes across an equality of arrived
vertex sets. -/
theorem ArrivalRanks.noBush_cast {G : SimpleGraph V} {d : ℕ} {root A B : Finset V}
    (h : A=B) (C : ArrivalRanks G d root A) (fallback : DRidge d V) (R : ℕ) :
    (∀ q, ¬ DownwardBush (h ▸ C : ArrivalRanks G d root B).ordinary
      ((h ▸ C : ArrivalRanks G d root B).ordinaryParent fallback)
      ((h ▸ C : ArrivalRanks G d root B).ordinaryCreated fallback) R q) ↔
    (∀ q, ¬ DownwardBush C.ordinary (C.ordinaryParent fallback)
      (C.ordinaryCreated fallback) R q) := by subst B; rfl

/-- Fixed-root bad event implies an actual ordinary bush in the final
certificate of the exact online reference exploration. -/
theorem rootBushBad_has_bush (G : SimpleGraph V) (d D J L R : ℕ) (root : Finset V)
    (hbad : RootBushBad d D J L R root G)
    {A : Finset V} (C : ArrivalRanks G d root A)
    (hA : A=(runCliqueBreadth G d root L).arrived)
    (hC : C.extraTotal=(runCliqueOracle d root L).hits G) :
    ∃ h : root ∈ allCliqueFaces G ∧ root.card=d+1, ∃ q,
      DownwardBush C.ordinary (C.ordinaryParent (rootFallback G d ⟨root,h⟩))
        (C.ordinaryCreated (rootFallback G d ⟨root,h⟩)) R q := by
  obtain ⟨_,_,h,hn⟩ := hbad
  refine ⟨h,?_⟩
  by_contra! hno
  apply hn
  refine ⟨hA ▸ C,?_,?_⟩
  · exact (ArrivalRanks.extraTotal_cast hA C).trans hC
  · exact (ArrivalRanks.noBush_cast hA C (rootFallback G d ⟨root,h⟩) R).2 hno

/-- The deterministic actual online-word survival interface. It is proved
by induction on an ordinary downward bush from the recorded parent and
created ridge words. -/
def ActualOnlineBushWitness (V : Type) [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) (d D S L R : ℕ) (root A : Finset V)
    (C : ArrivalRanks G d root A) (X : OnlineCountLabels V d) (tested : Finset (Finset V))
    (fallback : DRidge d V), 0<d → 0<R →
    ArrivalAddressAgreement C X tested →
    (∀ q w, X.labels.labels q=some w → FiniteRidgeWordBound S D d (L+1) w) →
    ∀ upper : TaggedRidgeAddress S D d (L+R+1) → ℕ,
    (∀ q∈tested, ∀ a : FiniteRidgeAddress S D d (L+R+1),
      X.labels.labels q=some (finiteRidgeDecode S D d (L+R+1) a) →
      X.counts q ≤ upper (a,false)) →
    (∃ q, DownwardBush C.ordinary (C.ordinaryParent fallback)
      (C.ordinaryCreated fallback) R q) →
    ∃ r : FiniteRidgeAddress S D d (L+1),
      regularPoissonSurvives D d R (fun b => upper (taggedSubtreeEmbedding S D d L R r b))

/-- Actual fixed-root bush tail. The sole deterministic interface is the
explicit word-based survival witness; the complete finite online traversal
and genuine actual conditional Poisson law have already been checked. -/
theorem real_rootBushBad_le_of_witness (hWitness : ActualOnlineBushWitness V)
    (p q : I) (a rate : ℝ≥0) (d D J L R : ℕ) (hd : 0<d) (hR : 0<R)
    (hq : (p:ℝ)^d≤q) (ha : (q:ℝ)≤1-Real.exp (-(a:ℝ)))
    (hrate : Fintype.card V • a≤rate) (root : Finset V) :
    (G(V,p)).real {G | RootBushBad d D J L R root G} ≤
      (oracleSeedCap d J : ℝ)*(D*d+1:ℕ)^(L+1)*peelingProb d (rate:ℝ) R := by
  let S := oracleSeedCap d J
  let cap := L+R+1
  let scheme := finiteOnlineScheme (V:=V) S D d cap
  let state := finiteOnlineInitial (V:=V) S D d cap L root
  let fuel := L*(Fintype.card (Finset V)+1)
  let fallback := finiteOnlineFallback d D J L R
  let bad : Set (SimpleGraph V) := {G | RootBushBad d D J L R root G}
  have he : state.evidence=rootEvidence root := rfl
  have hbad : bad⊆state.evidence.event := by
    intro G hG
    obtain ⟨_,_,⟨h,_⟩⟩ := hG
    rw [he]
    exact (mem_rootEvidence_iff G root).2 h.1
  have hdet : ∀ G∈bad, ∀ upper : TaggedRidgeAddress S D d cap→ℕ,
      (runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel univ state).PathDominated upper
        ((runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel univ state).actualPath G) →
      ∃ r : FiniteRidgeAddress S D d (L+1),
        regularPoissonSurvives D d R (fun b => upper (taggedSubtreeEmbedding S D d L R r b)) := by
    intro G hG upper hdom
    have hG' : RootBushBad d D J L R root G := hG
    obtain ⟨hcap,hhits,⟨hclcard,_⟩⟩ := hG'
    let last := referenceRun scheme d G fallback fuel state
    obtain ⟨C,hC,hlast,hbound,haddr,hlog⟩ :=
      finiteOnline_good_reference G d D J L R root hclcard.1 hclcard.2 hcap hhits
    have hv : ReferenceValid G d state := by
      have hi := finiteOnlineInitial_eq_actual S D d cap L root G hclcard.1
      change ReferenceValid G d (finiteOnlineInitial S D d cap L root)
      rw [hi]
      exact referenceValid_initial G d root hclcard.1 L _
    have hcounts := reference_counts_le_of_dominated scheme OnlineCountLabels.counts d G
      fallback fuel univ state hv haddr upper (by simp [state,finiteOnlineInitial,addressedBreadthInitial])
      hdom hlog
    have hdom' : ∀ q∈last.oracle.breadth.tested, ∀ a : FiniteRidgeAddress S D d cap,
        last.data.labels.labels.labels q=some (finiteRidgeDecode S D d cap a) →
        last.data.labels.counts q≤upper (a,false) := by
      intro q hq a ha
      exact hcounts q hq (a,false) (a,true) (finiteOnline_address_of_word S D d cap _ q _ a ha rfl)
    obtain ⟨hproof,bushq,hbush⟩ := rootBushBad_has_bush G d D J L R root hG
      C.ranks.toArrivalRanks (congrArg CliqueBreadthState.arrived hlast) hC
    exact hWitness G d D S L R root last.oracle.breadth.arrived C.ranks.toArrivalRanks
      last.data.labels last.oracle.breadth.tested (rootFallback G d ⟨root,hproof⟩)
      hd hR C.agreement hbound upper hdom' ⟨bushq,hbush⟩
  have hb := real_addressed_graph_event_le_regular scheme p q a rate d D R fuel univ state
    hq ha hrate bad hbad (taggedSubtreeEmbedding S D d L R) hdet
  apply hb.trans
  have hK : 0 ≤ (Fintype.card (FiniteRidgeAddress S D d (L+1)) : ℝ) *
      peelingProb d (rate:ℝ) R := mul_nonneg (Nat.cast_nonneg _) (peelingProb_nonneg (by positivity) _)
  have hc := card_seededSubtreeRoots_le S D d L
  calc
    _ ≤ (Fintype.card (FiniteRidgeAddress S D d (L+1)) : ℝ)*peelingProb d (rate:ℝ) R :=
      mul_le_of_le_one_left hK (by simp)
    _ ≤ ((S*(D*d+1)^(L+1):ℕ):ℝ)*peelingProb d (rate:ℝ) R :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (peelingProb_nonneg (by positivity) _)
    _ = _ := by simp [S,Nat.cast_mul,Nat.cast_pow]

end TopComb.RandomGraph
