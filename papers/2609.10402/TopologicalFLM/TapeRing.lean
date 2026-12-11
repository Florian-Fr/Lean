module

public import TopologicalFLM.TapeRounds
public import TopologicalFLM.TapeTable

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb
open Function TapeMachine.Bound
variable {F : Type} [Field F] [Fintype F] [Wire F]

/-- Mathematical specification of the ordinary, full-face algorithm. -/
structure ClassicalRing (F : Type) [Field F] [Wire F] extends LinearKit F where
  reads {V : Type} [Fintype V] [DecidableEq V] {J : AbstractSimplicialComplex V}
    (e : V → Label) (he : Function.Injective e) (xs : Raw) (h : Lists J e xs)
    (u : HF F J.Realization 0) (hu : (coho u).Unital) (D : ℕ) :
    Nonempty (Reads (coho u) (ops (ambient xs)) D)

abbrev EmptyHeader := List Label
def pipeline (h : LinearKit F) (r : ℕ) (x : Packet EmptyHeader) :=
  packOut h (closed h r (h.ambient x.2.2,x.2.1))
def facetRing (h : LinearKit F) (r : ℕ) (x : Input EmptyHeader) := pipeline h r (expansion (coeff r) x)
def ringInput {V : Type} (e : V → Label) (fs : Facets V) : Input EmptyHeader := ([],labeled e fs)

omit [Field F] in
theorem ring_time (t : LinearKit F) (r : ℕ) : Quasi (coeff r) (facetRing t r) :=
  expansion_quasi (coeff r) _ (((out_poly t).comp (closed_poly t r)).comp ((t.build.comp right.snd).pair right.fst))

variable {V : Type} [DecidableEq V] [Fintype V] {K : AbstractSimplicialComplex V}
/-- The output actually lists the bases, structure constants and length.
Presentation gives correctness for the displayed bases and every coefficient
and a multiplicative isomorphism to the algebra on the original complex. -/
def CorrectRing (t : LinearKit F) (u : HF F K.Realization 0) (r : ℕ) (x : Output F) :=
  let d := x.1.2.d
  Presentation (skeletalMap K u d) r d (t.ops x.1.1) x.1.2.grid ∧
  x.2.1 = constants t x.1 ∧ x.2.2 = Ops.lengthOut x.1.2.grid

omit [Fintype F] in
theorem ring_correct (t : ClassicalRing F) (u : HF F K.Realization 0) (hu : UnitInput K u)
    (r : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ Fintype.card V) (e : V → Label) (he : Function.Injective e)
    (fs : Facets V) (hp : Presents K fs) :
    CorrectRing t.toLinearKit u r (facetRing t.toLinearKit r (ringInput e fs)) := by
  let L := size (ringInput e fs)
  let D := depth (coeff r) L
  let o := t.ops (t.ambient (words (labeled e fs) D))
  have hl : Fintype.card V ≤ L := (input_bounds K e fs hp ([] : EmptyHeader)).1
  obtain ⟨hb,hg⟩ := enough r _ _ hn hl
  obtain ⟨w⟩ := t.reads e he _ (lists_words K e fs hp D) _ (hu _) D
  refine ⟨?_,rfl,rfl⟩
  change Presentation (skeletalMap K u D) r D o (o.answer r D)
  exact present _ (ring_reduction K u r L hn hl) (hu _) w (hr.trans hg) (fun d hd => truncation K u r hn d (hb.trans_lt hd))

theorem facet_ring (t : ClassicalRing F) (r : ℕ) (hr : 1 ≤ r) :
    Quasi (coeff r) (facetRing t.toLinearKit r) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ u,UnitInput K u → ∀ (e : V → Label),Function.Injective e →
    ∀ fs,Presents K fs → CorrectRing t.toLinearKit u r (facetRing t.toLinearKit r (ringInput e fs)) :=
  ⟨ring_time t.toLinearKit r,fun hn u hu e he fs hp => ring_correct t u hu r hr hn e he fs hp⟩
end TopologicalFLM.Algorithms.TapeMachine
