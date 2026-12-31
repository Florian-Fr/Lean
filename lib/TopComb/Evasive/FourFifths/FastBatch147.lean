module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26410 : validBlock fastDb fastHints 38048 26410 12 = true := by rfl
theorem verify26422 : validBlock fastDb fastHints 38048 26422 11 = true := by rfl
theorem verify26433 : validBlock fastDb fastHints 38048 26433 12 = true := by rfl
theorem verify26445 : validBlock fastDb fastHints 38048 26445 11 = true := by rfl
theorem verify26456 : validBlock fastDb fastHints 38048 26456 7 = true := by rfl
theorem verify26463 : validBlock fastDb fastHints 38048 26463 19 = true := by rfl
theorem verify26482 : validBlock fastDb fastHints 38048 26482 10 = true := by rfl
theorem verify26492 : validBlock fastDb fastHints 38048 26492 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
