module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1478 : validBlock fastDb fastHints 38048 1478 8 = true := by rfl
theorem verify1486 : validBlock fastDb fastHints 38048 1486 4 = true := by rfl
theorem verify1490 : validBlock fastDb fastHints 38048 1490 6 = true := by rfl
theorem verify1496 : validBlock fastDb fastHints 38048 1496 4 = true := by rfl
theorem verify1500 : validBlock fastDb fastHints 38048 1500 14 = true := by rfl
theorem verify1514 : validBlock fastDb fastHints 38048 1514 4 = true := by rfl
theorem verify1518 : validBlock fastDb fastHints 38048 1518 11 = true := by rfl
theorem verify1529 : validBlock fastDb fastHints 38048 1529 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
