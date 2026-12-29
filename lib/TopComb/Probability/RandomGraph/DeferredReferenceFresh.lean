module

public import TopComb.Probability.RandomGraph.DeferredReferenceSchedule

@[expose] public section

/-! # Online address availability from stable labels and final bounds -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V A X : Type} [Fintype V] [DecidableEq V] [DecidableEq A]

/-- Every unavailable address belongs to a ridge already tested, using the
current stable address labels. -/
def UnavailableTested (scheme : RidgeAddressScheme V A X)
    (state : RefState V A X) (avail : Finset A) : Prop :=
  ∀ addr ∉ avail, ∃ S ∈ state.oracle.breadth.tested, ∃ a aux,
    scheme.address state.data.labels S = some (a,aux) ∧ (addr=a ∨ addr=aux)

omit [DecidableEq A] in
/-- Propagate a final-state bound backwards through stable assignments,
provided the auxiliary structural label invariant is maintained forward. -/
theorem referenceBound_of_final (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (Extra Bound : RefState V A X → Prop)
    (hextra : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next → Extra next)
    (hback : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next → Bound next → Bound state)
    (fuel : ℕ) (state : RefState V A X) (hv : ReferenceValid G d state) (hx : Extra state)
    (hb : Bound (referenceRun scheme d G fallback fuel state)) : Bound state := by
  induction fuel generalizing state with
  | zero => exact hb
  | succ fuel ih =>
    cases hn : referenceNext scheme d G fallback state with
    | none => simpa [referenceRun,hn] using hb
    | some next =>
      apply hback state next hv hx hn
      exact ih next (referenceNext_valid scheme d G fallback state next hv hn)
        (hextra state next hv hx hn) (by simpa [referenceRun,hn] using hb)

omit [DecidableEq A] in
/-- Exact tested-ridge set after one chosen actual reference block. -/
theorem referenceNext_tested (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state next : RefState V A X)
    (hv : ReferenceValid G d state) (hn : referenceNext scheme d G fallback state=some next)
    (S : Finset V) (l : List (Finset V))
    (hp : state.data.nextPending d state.oracle=S::l) :
    next.oracle.breadth.tested = insert S state.oracle.breadth.tested := by
  simp only [referenceNext,hp,Option.some.injEq] at hn
  subst next
  have hs := (hv.nextPending_valid G d state).1 S (by rw [hp]; exact List.mem_cons_self)
  obtain ⟨ht,_,_,_⟩ := addressedBreadth_after_actual scheme d G state S
    ((scheme.address state.data.labels S).getD (fallback,fallback)).1
    hv.known hv.evidence hs.1
  rw [ht]
  rfl

/-- Stable labels and a finite final bound suffice for the actual reference
scheduler to never fail the online address guards. Extra is the structural
label invariant, Bound is the finite seed/depth/group bound. -/
theorem referenceAddressOK_of_finalBound (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (Extra Bound : RefState V A X → Prop)
    (hextra : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next → Extra next)
    (hback : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next → Bound next → Bound state)
    (haddress : ∀ state, ReferenceValid G d state → Extra state → Bound state →
      ∀ S ∈ state.data.nextPending d state.oracle,
      ∃ a aux, scheme.address state.data.labels S=some (a,aux) ∧ a≠aux ∧
        ∀ T ∈ state.oracle.breadth.tested, ∀ b c,
          scheme.address state.data.labels T=some (b,c) →
          a≠b ∧ a≠c ∧ aux≠b ∧ aux≠c)
    (hstable : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next →
      ∀ S, scheme.address state.data.labels S ≠ none →
        scheme.address next.data.labels S=scheme.address state.data.labels S)
    (fuel : ℕ) (avail : Finset A) (state : RefState V A X)
    (hv : ReferenceValid G d state) (hx : Extra state)
    (hused : UnavailableTested scheme state avail)
    (hb : Bound (referenceRun scheme d G fallback fuel state)) :
    referenceAddressOK scheme d G fuel avail state := by
  induction fuel generalizing avail state with
  | zero => trivial
  | succ fuel ih =>
    cases hp : state.data.nextPending d state.oracle with
    | nil => simp [referenceAddressOK,hp]
    | cons S l =>
      have hcur := referenceBound_of_final scheme d G fallback Extra Bound hextra hback
        (fuel+1) state hv hx hb
      obtain ⟨a,aux,ha,hneq,hdis⟩ := haddress state hv hx hcur S
        (by rw [hp]; exact List.mem_cons_self)
      have havail : a∈avail := by
        by_contra hn
        obtain ⟨T,hT,b,c,hbc,he⟩ := hused a hn
        have hd := hdis T hT b c hbc
        exact he.elim hd.1 hd.2.1
      have haux : aux∈avail.erase a := by
        refine mem_erase.2 ⟨Ne.symm hneq,?_⟩
        by_contra hn
        obtain ⟨T,hT,b,c,hbc,he⟩ := hused aux hn
        have hd := hdis T hT b c hbc
        exact he.elim hd.2.2.1 hd.2.2.2
      let next := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
      have hn : referenceNext scheme d G fallback state=some next := by
        simp [referenceNext,hp,ha,next]
      have hnext := referenceNext_valid scheme d G fallback state next hv hn
      have hxt := hextra state next hv hx hn
      have htested := referenceNext_tested scheme d G fallback state next hv hn S l hp
      have hused' : UnavailableTested scheme next ((avail.erase a).erase aux) := by
        intro addr hnot
        by_cases he : addr=a ∨ addr=aux
        · refine ⟨S,htested.symm ▸ mem_insert_self _ _,a,aux,?_,he⟩
          rw [hstable state next hv hx hn S (by rw [ha]; simp),ha]
        · have hnot' : addr∉avail := by
            intro hm
            exact hnot (mem_erase.2 ⟨fun h => he (Or.inr h),
              mem_erase.2 ⟨fun h => he (Or.inl h),hm⟩⟩)
          obtain ⟨T,hT,b,c,hbc,heq⟩ := hused addr hnot'
          refine ⟨T,htested.symm ▸ mem_insert_of_mem hT,b,c,?_,heq⟩
          rw [hstable state next hv hx hn T (by rw [hbc]; simp),hbc]
      have hfin : Bound (referenceRun scheme d G fallback fuel next) := by
        simpa [referenceRun,hn] using hb
      simp only [referenceAddressOK,hp]
      exact ⟨a,aux,ha,havail,haux,ih _ next hnext hxt hused' hfin⟩


omit [DecidableEq A] in
/-- Any invariant preserved at a genuine reference block holds at the end of
the complete reference schedule. -/
theorem referenceRun_invariant (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (Inv : RefState V A X → Prop)
    (hstep : ∀ state next, ReferenceValid G d state → Inv state →
      referenceNext scheme d G fallback state=some next → Inv next)
    (fuel : ℕ) (state : RefState V A X) (hv : ReferenceValid G d state) (hi : Inv state) :
    ReferenceValid G d (referenceRun scheme d G fallback fuel state) ∧
      Inv (referenceRun scheme d G fallback fuel state) := by
  induction fuel generalizing state with
  | zero => exact ⟨hv,hi⟩
  | succ fuel ih =>
    cases hn : referenceNext scheme d G fallback state with
    | none => simpa [referenceRun,hn] using And.intro hv hi
    | some next =>
      rw [referenceRun,hn]
      exact ih next (referenceNext_valid scheme d G fallback state next hv hn)
        (hstep state next hv hi hn)

end TopComb.RandomGraph
