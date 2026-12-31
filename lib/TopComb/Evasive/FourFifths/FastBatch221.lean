module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40459 : validBlock fastDb fastHints 38048 40459 15 = true := by rfl
theorem verify40474 : validBlock fastDb fastHints 38048 40474 12 = true := by rfl
theorem verify40486 : validBlock fastDb fastHints 38048 40486 14 = true := by rfl
theorem verify40500 : validBlock fastDb fastHints 38048 40500 20 = true := by rfl
theorem verify40520 : validBlock fastDb fastHints 38048 40520 14 = true := by rfl
theorem verify40534 : validBlock fastDb fastHints 38048 40534 11 = true := by rfl
theorem verify40545 : validBlock fastDb fastHints 38048 40545 9 = true := by rfl
theorem verify40554 : validBlock fastDb fastHints 38048 40554 16 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
