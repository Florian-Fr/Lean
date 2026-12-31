module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1343 : validBlock fastDb fastHints 38048 1343 4 = true := by rfl
theorem verify1347 : validBlock fastDb fastHints 38048 1347 4 = true := by rfl
theorem verify1351 : validBlock fastDb fastHints 38048 1351 5 = true := by rfl
theorem verify1356 : validBlock fastDb fastHints 38048 1356 6 = true := by rfl
theorem verify1362 : validBlock fastDb fastHints 38048 1362 4 = true := by rfl
theorem verify1366 : validBlock fastDb fastHints 38048 1366 5 = true := by rfl
theorem verify1371 : validBlock fastDb fastHints 38048 1371 9 = true := by rfl
theorem verify1380 : validBlock fastDb fastHints 38048 1380 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
