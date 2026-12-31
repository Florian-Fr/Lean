module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40570 : validBlock fastDb fastHints 38048 40570 11 = true := by rfl
theorem verify40581 : validBlock fastDb fastHints 38048 40581 12 = true := by rfl
theorem verify40593 : validBlock fastDb fastHints 38048 40593 14 = true := by rfl
theorem verify40607 : validBlock fastDb fastHints 38048 40607 9 = true := by rfl
theorem verify40616 : validBlock fastDb fastHints 38048 40616 9 = true := by rfl
theorem verify40625 : validBlock fastDb fastHints 38048 40625 11 = true := by rfl
theorem verify40636 : validBlock fastDb fastHints 38048 40636 15 = true := by rfl
theorem verify40651 : validBlock fastDb fastHints 38048 40651 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
