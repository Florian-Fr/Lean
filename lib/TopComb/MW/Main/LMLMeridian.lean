module

public import TopComb.MW.Main.Unknotting
public import TopComb.Unknot.LMLHudsonMeridian

@[expose] public section

/-!
# The meridian move from Zeeman's unknotting theorem

Before constructing a relative cut, the two embeddings of the complementary product may be
made to agree on a chosen meridional disk by an ambient PL homeomorphism fixed on the boundary.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

/-- The meridian-straightening step of relative product unknotting, using the proved
codimension-three theorem for proper balls. -/
theorem exists_match_meridian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k p n : ℕ} {B X Y : Set E} (hB : IsPLBallE n B)
    (codim : k + 1 + 3 ≤ n) (hX : X ⊆ B) (hY : Y ⊆ B)
    (i : PLEquiv (complementaryProduct k p) X) (j : PLEquiv (complementaryProduct k p) Y)
    (hi : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (hj : ∀ z, (j.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (agree : ∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z)
    (θ : sphere (0 : Fin p → ℝ) 1) :
    ∃ U : PLEquiv B B,
      (∀ y : B, (y : E) ∈ plBoundary n B → U.toHomeomorph y = y) ∧
        ∀ x, (U.toHomeomorph ⟨i.toHomeomorph (meridianPoint θ x),
          hX (i.toHomeomorph (meridianPoint θ x)).2⟩ : E) = j.toHomeomorph (meridianPoint θ x) :=
  exists_match_meridian_of_unknot hB codim (unknotBallStmt_all' _) hX hY i j hi hj agree θ

end TopComb.MW.LML
