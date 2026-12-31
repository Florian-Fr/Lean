module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25445 : validBlock fastDb fastHints 38048 25445 12 = true := by rfl
theorem verify25457 : validBlock fastDb fastHints 38048 25457 24 = true := by rfl
theorem verify25481 : validBlock fastDb fastHints 38048 25481 18 = true := by rfl
theorem verify25499 : validBlock fastDb fastHints 38048 25499 12 = true := by rfl
theorem verify25511 : validBlock fastDb fastHints 38048 25511 12 = true := by rfl
theorem verify25523 : validBlock fastDb fastHints 38048 25523 14 = true := by rfl
theorem verify25537 : validBlock fastDb fastHints 38048 25537 17 = true := by rfl
theorem verify25554 : validBlock fastDb fastHints 38048 25554 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
