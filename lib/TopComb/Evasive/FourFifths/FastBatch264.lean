module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46569 : validBlock fastDb fastHints 38048 46569 11 = true := by rfl
theorem verify46580 : validBlock fastDb fastHints 38048 46580 15 = true := by rfl
theorem verify46595 : validBlock fastDb fastHints 38048 46595 21 = true := by rfl
theorem verify46616 : validBlock fastDb fastHints 38048 46616 19 = true := by rfl
theorem verify46635 : validBlock fastDb fastHints 38048 46635 23 = true := by rfl
theorem verify46658 : validBlock fastDb fastHints 38048 46658 18 = true := by rfl
theorem verify46676 : validBlock fastDb fastHints 38048 46676 19 = true := by rfl
theorem verify46695 : validBlock fastDb fastHints 38048 46695 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
