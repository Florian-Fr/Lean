module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25334 : validBlock fastDb fastHints 38048 25334 24 = true := by rfl
theorem verify25358 : validBlock fastDb fastHints 38048 25358 14 = true := by rfl
theorem verify25372 : validBlock fastDb fastHints 38048 25372 18 = true := by rfl
theorem verify25390 : validBlock fastDb fastHints 38048 25390 13 = true := by rfl
theorem verify25403 : validBlock fastDb fastHints 38048 25403 10 = true := by rfl
theorem verify25413 : validBlock fastDb fastHints 38048 25413 12 = true := by rfl
theorem verify25425 : validBlock fastDb fastHints 38048 25425 10 = true := by rfl
theorem verify25435 : validBlock fastDb fastHints 38048 25435 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
