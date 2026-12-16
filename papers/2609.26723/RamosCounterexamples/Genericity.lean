module

public import TopComb.PhaseRetrieval.GenericTopology

/-!
# Generic rank-one measurements

The genericity assertion of Balan–Casazza–Edidin cited in the proof of Corollary 5.1 of
arXiv:2609.26723: the families of `2r − 1` real rank-one measurements that do phase retrieval
form an open dense set in the Euclidean space of measuring vectors.
-/

@[expose] public section

namespace RamosCounterexamples

open TopComb.PhaseRetrieval Matrix

/-- The genericity assertion in the proof of Corollary 5.1 of arXiv:2609.26723, from
Balan–Casazza–Edidin, *On signal reconstruction without phase*, Theorem 2.2 and Corollary 2.7(1).
The topology is the Euclidean topology on families of measuring vectors. -/
theorem corollary_5_1_generic (r : ℕ) :
    IsOpen {w : Fin (2 * r - 1) → Fin r → ℝ | DoesPR fun i => vecMulVec (w i) (w i)} ∧
      Dense {w : Fin (2 * r - 1) → Fin r → ℝ | DoesPR fun i => vecMulVec (w i) (w i)} :=
  isOpen_dense_doesPR_rankOne r

end RamosCounterexamples
