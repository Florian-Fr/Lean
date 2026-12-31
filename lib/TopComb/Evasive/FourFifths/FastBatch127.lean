module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24471 : validBlock fastDb fastHints 38048 24471 8 = true := by rfl
theorem verify24479 : validBlock fastDb fastHints 38048 24479 12 = true := by rfl
theorem verify24491 : validBlock fastDb fastHints 38048 24491 11 = true := by rfl
theorem verify24502 : validBlock fastDb fastHints 38048 24502 16 = true := by rfl
theorem verify24518 : validBlock fastDb fastHints 38048 24518 14 = true := by rfl
theorem verify24532 : validBlock fastDb fastHints 38048 24532 8 = true := by rfl
theorem verify24540 : validBlock fastDb fastHints 38048 24540 11 = true := by rfl
theorem verify24551 : validBlock fastDb fastHints 38048 24551 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
