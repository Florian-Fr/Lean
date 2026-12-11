module

public import TopComb.MW.Main.LMLAngularZero
public import TopComb.MW.LML.FixedHandleTower

@[expose] public section

/-!
# Fixed-sheet recognition by successive angular cuts

Reassemble from the last, two-disk cut through every larger angular wall. The
same transverse disk parameter persists at all ranks, and the output prescribes
every point of the original wide ribbon.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

theorem AngularCutTower.exists_boxChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k n q β : ℕ} {r : ℝ} {B : Set E} {f : V (k+1) × V q → E}
    (cuts : AngularCutTower q r k n B f) (hr : 0 < r) (hq : 2 ≤ q)
    (hd : k+1+(q+β) = n) (hc : k+q+k+3 ≤ n) (hB : IsPLBallE n B) (hf : IsProperRibbon k q n r B f) :
    ∃ H : PLEquiv (ribbonBox k q β r) B, ∀ z (hz : z ∈ ribbonDomain k q r),
      (H.toHomeomorph ⟨ribbonInclusion k q β z,(isProperRibbon_inclusion k q β hr).mapsTo hz⟩ : E) = f z := by
  induction cuts with
  | zero ψ t ht G height =>
    exact exists_zeroBoxExtension hd hr ht (by omega) (by omega) hf G height
  | succ ψ t ht G height lower ih =>
    obtain ⟨v,hv⟩ := ih (by omega) (by omega) G.face_ball (hf.on_angularWall ht G height)
    exact exists_angularBoxExtension hd hr ht hq (by omega) hB hf G height v hv

/-- A tower of actual ambient cuts supplies the fixed chart for the original
extended tube. All half charts, face corrections and gluings are internal. -/
theorem CollaredTube.fixedChart_of_angularCuts {k d ni nr : ℕ} {D : SurgeryData d ni nr k}
    {A : V (k+1) × ℝ → V nr} {T : ParametrizedTube D A} (C : CollaredTube T)
    (hm : 2*k+3 ≤ ni+nr-d) (cuts : AngularCutTower D.q' C.radius k nr C.ballSet C.wide) :
    Nonempty (FixedChart T) := by
  have hq : 2 ≤ D.q' := by dsimp [SurgeryData.q']; omega
  obtain ⟨e,he⟩ := cuts.exists_boxChart (lt_trans (by norm_num : (0:ℝ)<2) C.two_lt) hq
    (fixedBox_dim D) (fixedRibbon_range D) C.isBall C.proper
  exact C.fixedChart_of_boxEquivalence e he

/-- The original extended tube has a parametrized fixed-sheet chart in every
admissible angular dimension. The annulus boundary values are retained. -/
theorem ExtendedTube.exists_fixedChart {k d ni nr : ℕ} {D : SurgeryData d ni nr k}
    {A : V (k+1) × ℝ → V nr} (T : ExtendedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : Nonempty (FixedChart T.toParametrizedTube) := by
  obtain ⟨C,-,-,cuts⟩ := T.exists_angularTower hm hend
  exact C.fixedChart_of_angularCuts hm cuts

end TopComb.MW.LinearFrame.LML
