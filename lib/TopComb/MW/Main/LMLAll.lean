module

public import TopComb.MW.Main.LMLFromTube
public import TopComb.MW.Main.LMLTubeMarkedWall
public import TopComb.MW.Main.LMLTubeStableResult
public import TopComb.MW.Main.LMLTubeStableSphere
public import TopComb.MW.LML.GeneralPositionContinuation

@[expose] public section

/-! # The relative local model for an arbitrary prescribed surgery annulus -/

namespace TopComb.MW.LinearFrame.LML

open Set Metric

/-- The continued annulus has a product tube in the original slice. The
shifted cut used to construct the two global stable charts is the same cut
on which the compact normal transition is filled. -/
theorem RelativeProblem.exists_extendedTube_succ {k : ℕ} (B : RelativeProblem (k+1)) :
    Nonempty (ExtendedTube B.data B.annulus) := by
  obtain ⟨J,hJ,hi,hm,left⟩ := TopComb.MW.LML.exists_annulusContinuation B.data B.pl B.inj B.end_eq B.mapsTo B.dimension
  have ht : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  obtain ⟨_,_,_,_,W,⟨R⟩,main,cap⟩ := SurgeryData.exists_markedWall B.data hJ hi hm
    (Nat.zero_lt_succ _) B.dimension ht
  obtain ⟨G,fix,realizes⟩ := W.exists_stable_sphere B.dimension hm main cap
  exact W.extendedTube_of_stableSphere R left B.end_eq B.dimension main cap G fix realizes

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW

/-- The relative local model lemma, with its original pointwise sheet
conditions and both collar clauses, holds in every surgery dimension. -/
theorem lmlInput (k : ℕ) : LMLInput k := by
  cases k with
  | zero => exact lmlInput_zero
  | succ k => exact LinearFrame.LML.lmlInput_of_annularTubes _ fun B => B.exists_extendedTube_succ

end TopComb.MW
