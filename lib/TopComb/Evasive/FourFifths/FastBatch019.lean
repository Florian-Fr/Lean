module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1446 : validBlock fastDb fastHints 38048 1446 2 = true := by rfl
theorem verify1448 : validBlock fastDb fastHints 38048 1448 2 = true := by rfl
theorem verify1450 : validBlock fastDb fastHints 38048 1450 6 = true := by rfl
theorem verify1456 : validBlock fastDb fastHints 38048 1456 6 = true := by rfl
theorem verify1462 : validBlock fastDb fastHints 38048 1462 2 = true := by rfl
theorem verify1464 : validBlock fastDb fastHints 38048 1464 7 = true := by rfl
theorem verify1471 : validBlock fastDb fastHints 38048 1471 2 = true := by rfl
theorem verify1473 : validBlock fastDb fastHints 38048 1473 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
