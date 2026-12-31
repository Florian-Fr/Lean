module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1384 : validBlock fastDb fastHints 38048 1384 8 = true := by rfl
theorem verify1392 : validBlock fastDb fastHints 38048 1392 4 = true := by rfl
theorem verify1396 : validBlock fastDb fastHints 38048 1396 4 = true := by rfl
theorem verify1400 : validBlock fastDb fastHints 38048 1400 5 = true := by rfl
theorem verify1405 : validBlock fastDb fastHints 38048 1405 6 = true := by rfl
theorem verify1411 : validBlock fastDb fastHints 38048 1411 4 = true := by rfl
theorem verify1415 : validBlock fastDb fastHints 38048 1415 2 = true := by rfl
theorem verify1417 : validBlock fastDb fastHints 38048 1417 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
