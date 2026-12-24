module

public import TopComb.TransformationGroups.SigmaHomology.PlumbingHalfBall

/-!
# Exercise V.5: the plumbing over the half ball

The statement of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercise V.5 (p. 294), on the plumbing in the remarks after Theorem V.10.4 (p. 286).

Encodings, as in `CompactTransformationGroups/ChapterV/ExercisesHalfBall.lean`: `D³₊`, `B²` and `D²`
are `TopComb.HalfBall`, `TopComb.HalfBall.cap` and `TopComb.HalfBall.flat`. The plumbing
`P^{2n}(A_m)` (pp. 267–269) is `TopComb.Plumbing n m`, with boundary `TopComb.plumbingBoundary n m`.
-/

@[expose] public section

open Matrix TopComb TopComb.HalfBall

namespace CompactTransformationGroups

/-- **Exercise V.5, the plumbing** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.5 (p. 294), Remarks (p. 286)). Let `n ≥ 2` and `k ≥ 2`. The plumbing `P^{2n}(A_{k-1})` is
a locally smooth `O(n)`-space over `(D³₊, B², A)` for a set `A` of `k` interior points of `B²`: the
orbit types are `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B² - A` and `O(n)/O(n - 2)` elsewhere. The
part over `D²` is the boundary of the plumbing, and it is equivalent to `Σ_k^{2n-1}`. Thus
Theorem V.10.4 with `k = δ` is realized by the plumbing. -/
theorem exercise_V_5_plumbing {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A) (Plumbing n (k - 1))),
      A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = k ∧
      s.proj ⁻¹' flat = plumbingBoundary n (k - 1) ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) (Plumbing n (k - 1))
        (plumbingBoundary n (k - 1)) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hk)
  exact exists_spaceOver_plumbing hn (by omega)

end CompactTransformationGroups
