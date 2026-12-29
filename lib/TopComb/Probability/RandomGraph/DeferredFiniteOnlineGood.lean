module

public import TopComb.Probability.RandomGraph.DeferredFiniteOnlineScheme
public import TopComb.Probability.RandomGraph.DeferredOnlineReferenceJoint

@[expose] public section

/-! # Actual graph budgets guarantee the complete finite addressed run -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The uniform number of seed ridges from the root and exceptional facets. -/
def oracleSeedCap (d J : ℕ) : ℕ := (d+1)*(1+J*(d+J).choose d)

theorem oracleSeedCap_pos (d J : ℕ) : 0<oracleSeedCap d J := by
  unfold oracleSeedCap
  positivity

/-- An unused reference fallback address. On every good actual run the
reference address is present, so this fallback is never used. -/
def finiteOnlineFallback (d D J L R : ℕ) :
    TaggedRidgeAddress (oracleSeedCap d J) D d (L+R+1) :=
  ((⟨0,oracleSeedCap_pos d J⟩,none),false)

omit [Fintype V] in
theorem finiteOnlineInitial_eq_actual (S D d cap L : ℕ) (root : Finset V)
    (G : SimpleGraph V) (hroot : G.IsClique (root : Set V)) :
    finiteOnlineInitial S D d cap L root =
      addressedBreadthInitial (A:=TaggedRidgeAddress S D d cap) root L
        (OnlineCountLabels.initial G d root) := by
  unfold finiteOnlineInitial
  congr 1
  unfold OnlineCountLabels.initial
  rw [← knownInternal_root G root hroot,discoveredRidges_knownInternal]

/-- On an actual good graph, the finite online scheme has enough seeds,
enough child slots and sufficient tree depth. Every actual count is logged
at its stable primary address; the full reference schedule agrees with the
finite addressed program. -/
theorem finiteOnline_good_reference (G : SimpleGraph V) (d D J L R : ℕ)
    (root : Finset V) (hroot : G.IsClique (root : Set V)) (hc : root.card=d+1)
    (hcap : CofaceCap G d D) (hhits : (runCliqueOracle d root L).hits G≤J) :
    let S := oracleSeedCap d J
    let cap := L+R+1
    let scheme := finiteOnlineScheme (V:=V) S D d cap
    let fallback := finiteOnlineFallback d D J L R
    let fuel := L*(Fintype.card (Finset V)+1)
    let state := finiteOnlineInitial (V:=V) S D d cap L root
    let last := referenceRun scheme d G fallback fuel state
    ∃ C : OnlineReferenceJoint G d D L root last.oracle.breadth last.data.labels
      last.data.remaining last.data.pending,
      C.ranks.toArrivalRanks.extraTotal = (runCliqueOracle d root L).hits G ∧
      last.oracle.breadth = runCliqueBreadth G d root L ∧
      (∀ q w, last.data.labels.labels.labels q=some w →
        FiniteRidgeWordBound S D d (L+1) w) ∧
      referenceAddressOK scheme d G fuel univ state ∧
      ReferenceCountLog scheme OnlineCountLabels.counts last := by
  let S := oracleSeedCap d J
  let cap := L+R+1
  let scheme := finiteOnlineScheme (V:=V) S D d cap
  let fallback := finiteOnlineFallback d D J L R
  let fuel := L*(Fintype.card (Finset V)+1)
  let state := finiteOnlineInitial (V:=V) S D d cap L root
  let last := referenceRun scheme d G fallback fuel state
  have hinitial : state = addressedBreadthInitial root L (OnlineCountLabels.initial G d root) :=
    finiteOnlineInitial_eq_actual S D d cap L root G hroot
  have hv : ReferenceValid G d state := by rw [hinitial]; exact referenceValid_initial G d root hroot L _
  have hx : FiniteOnlineExtra G S D d cap state :=
    finiteOnlineExtra_initial G S D d cap L root hroot
  have hjoint := OnlineReferenceJoint.referenceRun_initial_joint (d:=d) (D:=D) (L:=L)
    scheme G root fallback hroot hcap (by rfl)
  have hC : ∃ C : OnlineReferenceJoint G d D L root last.oracle.breadth last.data.labels
      last.data.remaining last.data.pending,
      C.ranks.toArrivalRanks.extraTotal = (runCliqueOracle d root L).hits G := by
    have he : last = referenceRun scheme d G fallback fuel
        (addressedBreadthInitial root L (OnlineCountLabels.initial G d root)) :=
      congrArg (referenceRun scheme d G fallback fuel) hinitial
    rw [he]
    exact hjoint
  obtain ⟨C,hC⟩ := hC
  have hlast : last.oracle.breadth = runCliqueBreadth G d root L := by
    simp only [last,hinitial,fuel]
    exact referenceRun_initial_breadth scheme d L G root hroot _ fallback
  have hseed : last.data.labels.labels.nextSeed ≤ S :=
    arrivalAddress_seed_bound C.ranks _ hc C.valid C.seedComplete C.agreement J (hC ▸ hhits)
  have hboundSmall : ∀ q w, last.data.labels.labels.labels q=some w →
      FiniteRidgeWordBound S D d (L+1) w := by
    intro q w hw
    exact ⟨(C.valid.seed_bound q w hw).trans_le hseed,
      by have hd := C.depth q w hw; have hr := C.round_eq; omega,
      C.groups q w hw⟩
  have hbound : FiniteOnlineBound S D d cap last := by
    intro q w hw
    obtain ⟨hs,hl,hg⟩ := hboundSmall q w hw
    exact ⟨hs,by dsimp [cap]; omega,hg⟩
  have haddress : referenceAddressOK scheme d G fuel univ state :=
    referenceAddressOK_of_finalBound scheme d G fallback
      (FiniteOnlineExtra G S D d cap) (FiniteOnlineBound S D d cap)
      (finiteOnline_extra_next G S D d cap fallback)
      (finiteOnline_bound_back G S D d cap fallback)
      (finiteOnline_address_fresh_of_bound G S D d cap)
      (finiteOnline_address_stable G S D d cap fallback)
      fuel univ state hv hx (by intro a ha; exact (ha (mem_univ _)).elim) hbound
  have hlog : ReferenceCountLog scheme OnlineCountLabels.counts last :=
    referenceRun_countLog scheme OnlineCountLabels.counts (FiniteOnlineExtra G S D d cap)
      d G fallback (finiteOnline_extra_next G S D d cap fallback)
      (finiteOnline_address_stable G S D d cap fallback)
      (finiteOnline_count_update G S D d cap fallback)
      fuel univ state hv hx (by intro q hq; exact (notMem_empty _ hq).elim) haddress
  exact ⟨C,hC,hlast,hboundSmall,haddress,hlog⟩

end TopComb.RandomGraph
