module

public import NeuralCodes.LinkCertificate

/-!
# Row views for sparse link certificates

A fixed mask selects a subface of an input word. The other projections recover
the input word or one of the three faces stored in a certificate row.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert

inductive View
  | original
  | mask (b : List Bool)
  | tag
  | lower
  | upper

/-- The bit string represented by a view of a row. -/
def read : View → Word → List Bool
  | .original, w => track false w
  | .mask b, w => select b (track false w)
  | .tag, w => key (tracks w)
  | .lower, w => (clean (tracks w)).1
  | .upper, w => (clean (tracks w)).2

end NeuralCodes.LinkCert
