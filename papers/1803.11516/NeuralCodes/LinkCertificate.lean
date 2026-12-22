module

public import NeuralCodes.OrderCheck
public import NeuralCodes.OrderMachine

/-!
# Certificates for the links of missing faces

A certificate row encodes a missing face and two faces of its link. The bit pair
`10` identifies the missing face, `11` the lower face and `01` the rest of the
upper face. Each link reads its rows in the order they occur on the tape.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert

/-- Visit the ones of a row in order, retaining those selected by the mask. -/
def select : List Bool → List Bool → List Bool
  | _, [] => []
  | b, false :: t => false :: select b t
  | b, true :: t => b.headD false :: select b.tail t

def key (p : BitPair) := List.zipWith (fun a b => a && !b) p.1 p.2

def clean (p : BitPair) : BitPair := (List.zipWith (· && ·) p.1 p.2, p.2)

def group (s : List Bool) (L : List BitPair) :=
  (L.filter fun p => decide (key p = s)).map clean

def Face (k : ℕ) (w : Word) (s : List Bool) : Prop :=
  true ∈ s ∧ ∃ l, present w l ∧ ∃ b : Fin k → Bool, select (List.ofFn b) l = s

def apart : List Bool → List Bool → Prop
  | [], [] => True
  | a :: s, b :: t => (a = true → b = false) ∧ apart s t
  | _, _ => False

/-- Disjoint nonempty faces whose union lies in an input row. -/
def Fits (w : Word) (s r : List Bool) : Prop :=
  true ∈ r ∧ apart s r ∧ ∃ l, present w l ∧ subBits s l ∧ subBits r l

/-- The ordered free-pair conditions for one link. -/
def Good (k : ℕ) (w : Word) (s : List Bool) (L : List BitPair) : Prop :=
  (∀ p ∈ L, bitOK p ∧ Fits w s p.1 ∧ Fits w s p.2) ∧
  (∀ r, Face k w r → Fits w s r → ∃ p ∈ L, r = p.1 ∨ r = p.2) ∧
  (∃ p ∈ L, p.1 = p.2) ∧ L.Pairwise bitBefore

def Accept (k : ℕ) (w : Word) : Prop :=
  ∀ s, Face k w s → ¬present w s → Good k w s (group s (pairs w))

end NeuralCodes.LinkCert
