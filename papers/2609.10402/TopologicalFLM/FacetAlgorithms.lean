module

public import TopologicalFLM.NormalFaces
public import TopologicalFLM.Theorem29

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Sheets
/-- The routine from earlier literature is only needed on a list of
distinct nonempty faces, ordered internally by one common vertex order. -/
structure FaceHeight where
  w {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J) :
    Height.H (QuotientSpace s) 1
  compare {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J) :
    ComparisonInput s (w s)
  index {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J) :
    IndexInput s (w s)
  ordinary : Input Action → ℕ
  poly : Poly ordinary
  correct {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J)
    (e : V → Label) (inj : Function.Injective e) (a : Action) (ha : Describes s e a)
    (ls : Raw) (hl : Lists J e ls) (simple : Simple ls) : Maximum (PowerNonzero s (w s)) (ordinary (a,ls))

def FaceHeight.ordinaryKit (h : FaceHeight) : ClassicalHeight where
  w := h.w
  compare := h.compare
  index := h.index
  ordinary s := h.ordinary (s.1,normalize s.2)
  poly := h.poly.comp (left.pair (normalize_poly.comp right))
  correct s e he a ha ls hl := h.correct s e he a ha (normalize ls) (hl.normalize he) (simple_norm ls)

/-- Theorem 29(1) with a standard full-face input to the cited routine. -/
theorem height_from_facets (h : FaceHeight) :
    ∃ p k,∀ {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K),
    2 ≤ Fintype.card V → ∀ (e : V → Label),Function.Injective e → ∀ a,Describes t e a →
    ∀ fs,Presents K fs → ∃ n,Executes p 8 k (a,labeled e fs) n ∧ Maximum (PowerNonzero t (h.w t)) n :=
  theorem29_height h.ordinaryKit

structure FaceRing (F : Type) [Field F] [Wire F] extends LinearKit F where
  reads {V : Type} [Fintype V] [DecidableEq V] {J : AbstractSimplicialComplex V}
    (e : V → Label) (he : Function.Injective e) (xs : Raw) (h : Lists J e xs) (simple : Simple xs)
    (u : HF F J.Realization 0) (hu : (coho u).Unital) (D : ℕ) :
    Nonempty (Reads (coho u) (ops (ambient xs)) D)

variable {F : Type} [Field F] [Wire F]
def FaceRing.ordinaryKit (t : FaceRing F) : ClassicalRing F where
  toLinearKit := { t.toLinearKit with
    ambient := fun xs => t.ambient (normalize xs)
    build := t.build.comp normalize_poly }
  reads e he xs h u hu d := t.reads e he (normalize xs) (h.normalize he) (simple_norm xs) u hu d

/-- Theorem 29(2) with a standard full-face input to the cited routine. -/
theorem algebra_from_facets [Fintype F] (t : FaceRing F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ ∃ p k,∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ u,UnitInput K u → ∀ (e : V → Label),Function.Injective e →
    ∀ fs,Presents K fs → ∃ z : Output F,Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing t.toLinearKit u r z ∧ Realizes (coho u) r z ∧
      Maximum (LengthAt (coho u) ((coho u).space r 1)) z.2.2 ∧
      (Full (coho u) r → Whole (coho u) z ∧ Maximum (LengthAt (coho u) (fun _ => ⊤)) z.2.2) :=
  theorem29_algebra t.ordinaryKit r hr
end TopologicalFLM.Algorithms.TapeMachine
