module

public import NeuralCodes.OrderTape

/-!
# Reading ordered collapse pairs

Each witness marker gives one pair of bit vectors. The order of the markers is the order
in which the free pairs are removed, with the surviving vertex recorded last.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

abbrev BitPair := List Bool × List Bool

/-- Incidence vector of a face. -/
def vec {m : ℕ} (σ : Finset (Fin m)) : List Bool :=
  List.ofFn fun i => decide (i ∈ σ)

/-- The two vectors in the row starting at the head of the word. -/
def tracks (s : Word) : BitPair := (track false s, track true s)

/-- Read one pair at each witness marker, including markers followed by no bits. -/
def pairs : Word → List BitPair
  | [] => []
  | a :: w =>
    if a = some none then tracks (a :: w) :: pairs w else pairs w

end NeuralCodes.OrderCert
