module

public import NeuralCodes.PolynomialClock
public import NeuralCodes.Incidence

/-!
# Polynomial verification of binary languages

The data and the certificate are strings of bits separated by a delimiter. A verifier
accepts only sound certificates, and a polynomial in the data length bounds the size
of a shortest certificate for each positive instance.
-/

@[expose] public section

namespace NeuralCodes.Cook

/-- Input of a certificate verifier. -/
def joint (w z : List Bool) : Tape := w.map some ++ none :: z.map some

/-- A polynomial time verifier in Mathlib's finite-stack machine model. -/
def VerifierNP (L : List Bool → Prop) : Prop :=
  ∃ (f : Tape → Bool)
    (M : Turing.TM2ComputableInPolyTime id id (fun u => [f u])) (p : Polynomial ℕ),
    (∀ k, Finite (M.tm.Γ k)) ∧ (∀ w z, f (joint w z) = true → L w) ∧
      ∀ w, L w → ∃ z : List Bool, z.length ≤ p.eval w.length ∧ f (joint w z) = true

/-- A deterministic verifier with one operation per stack in a step. -/
structure Checker (A K S : Type) where
  input : K
  symbol : Option Bool → A
  start : S
  accept : S → Prop
  step : S → (K → Option A) → S × (K → Stack.Op A)

namespace Checker

variable {A K S : Type} (M : Checker A K S)

def tick (c : S × (K → List A)) : S × (K → List A) :=
  let u := M.step c.1 (fun k => (c.2 k).head?)
  (u.1, fun k => (u.2 k).act (c.2 k))

def run [DecidableEq K] (u : Tape) (n : ℕ) : S × (K → List A) :=
  M.tick^[n] (M.start, Stack.single M.input (u.map M.symbol))

end Checker

/-- The verifier has a polynomial bound on accepting times and rejects every
negative instance at every time. -/
def Checked (f : Tape → Bool) : Prop :=
  ∃ (A K S : Type) (_ : Fintype A) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype S)
    (M : Checker A K S) (p : Polynomial ℕ),
    (∀ u t, M.accept (M.run u t).1 → f u = true) ∧
      ∀ u, f u = true → ∃ t ≤ p.eval u.length, M.accept (M.run u t).1

end NeuralCodes.Cook
