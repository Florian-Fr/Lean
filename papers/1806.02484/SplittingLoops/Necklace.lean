module

public import TopComb.Necklace.Alon

/-!
# Continuous necklace splitting

Theorem 2.2 of arXiv:1806.02484: `m` continuous functions admit an equal-increment partition into
`r` classes with `(r − 1)m` cuts. See N. Alon, *Splitting necklaces*, Adv. Math. 63 (1987),
247–253, for the necklace-splitting theorem.
-/

@[expose] public section

open Set TopComb.Necklace

namespace SplittingLoops

/--
Theorem 2.2 of arXiv:1806.02484: continuous necklace splitting for every integer `r ≥ 2`, with
`(r − 1)m` cuts. Repeated cuts represent empty pieces.
-/
theorem theorem_2_2 (r m : ℕ) (hr : 2 ≤ r) (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ t : Fin ((r - 1) * m + 2) → ℝ, IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * m + 1) → Fin r,
        ∀ k i i', classIncr (f k) t T i = classIncr (f k) t T i' :=
  splits (by omega) m f hf

end SplittingLoops
