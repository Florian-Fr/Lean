module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22328 : validBlock fastDb fastHints 38048 22328 6 = true := by rfl
theorem verify22334 : validBlock fastDb fastHints 38048 22334 15 = true := by rfl
theorem verify22349 : validBlock fastDb fastHints 38048 22349 11 = true := by rfl
theorem verify22360 : validBlock fastDb fastHints 38048 22360 13 = true := by rfl
theorem verify22373 : validBlock fastDb fastHints 38048 22373 8 = true := by rfl
theorem verify22381 : validBlock fastDb fastHints 38048 22381 9 = true := by rfl
theorem verify22390 : validBlock fastDb fastHints 38048 22390 6 = true := by rfl
theorem verify22396 : validBlock fastDb fastHints 38048 22396 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
