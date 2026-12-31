module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24371 : validBlock fastDb fastHints 38048 24371 9 = true := by rfl
theorem verify24380 : validBlock fastDb fastHints 38048 24380 11 = true := by rfl
theorem verify24391 : validBlock fastDb fastHints 38048 24391 14 = true := by rfl
theorem verify24405 : validBlock fastDb fastHints 38048 24405 13 = true := by rfl
theorem verify24418 : validBlock fastDb fastHints 38048 24418 15 = true := by rfl
theorem verify24433 : validBlock fastDb fastHints 38048 24433 20 = true := by rfl
theorem verify24453 : validBlock fastDb fastHints 38048 24453 9 = true := by rfl
theorem verify24462 : validBlock fastDb fastHints 38048 24462 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
