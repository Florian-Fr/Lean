module

public import TopComb.MW.Main.Final
public import TopComb.MW.Main.LMLAll

@[expose] public section

/-! # The intersection criterion supplied to the admissible-prescribable theorem -/

namespace TopComb

/-- The positive-intersection input to arXiv:2612.02152 for all multiplicities
and dimensions, using the relative local model proved in this project. -/
theorem mwPosInput (r d : ℕ) : MWPosInput r d :=
  MW.mwPosInput_all_of_lml MW.lmlInput r d

end TopComb
