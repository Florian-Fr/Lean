module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24265 : validBlock fastDb fastHints 38048 24265 15 = true := by rfl
theorem verify24280 : validBlock fastDb fastHints 38048 24280 11 = true := by rfl
theorem verify24291 : validBlock fastDb fastHints 38048 24291 13 = true := by rfl
theorem verify24304 : validBlock fastDb fastHints 38048 24304 15 = true := by rfl
theorem verify24319 : validBlock fastDb fastHints 38048 24319 12 = true := by rfl
theorem verify24331 : validBlock fastDb fastHints 38048 24331 14 = true := by rfl
theorem verify24345 : validBlock fastDb fastHints 38048 24345 13 = true := by rfl
theorem verify24358 : validBlock fastDb fastHints 38048 24358 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
