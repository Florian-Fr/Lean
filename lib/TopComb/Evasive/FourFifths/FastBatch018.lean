module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1419 : validBlock fastDb fastHints 38048 1419 1 = true := by rfl
theorem verify1420 : validBlock fastDb fastHints 38048 1420 3 = true := by rfl
theorem verify1423 : validBlock fastDb fastHints 38048 1423 2 = true := by rfl
theorem verify1425 : validBlock fastDb fastHints 38048 1425 3 = true := by rfl
theorem verify1428 : validBlock fastDb fastHints 38048 1428 2 = true := by rfl
theorem verify1430 : validBlock fastDb fastHints 38048 1430 3 = true := by rfl
theorem verify1433 : validBlock fastDb fastHints 38048 1433 7 = true := by rfl
theorem verify1440 : validBlock fastDb fastHints 38048 1440 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
