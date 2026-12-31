module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify37440 : validBlock fastDb fastHints 38048 37440 13 = true := by rfl
theorem verify37453 : validBlock fastDb fastHints 38048 37453 11 = true := by rfl
theorem verify37464 : validBlock fastDb fastHints 38048 37464 11 = true := by rfl
theorem verify37475 : validBlock fastDb fastHints 38048 37475 7 = true := by rfl
theorem verify37482 : validBlock fastDb fastHints 38048 37482 7 = true := by rfl
theorem verify37489 : validBlock fastDb fastHints 38048 37489 14 = true := by rfl
theorem verify37503 : validBlock fastDb fastHints 38048 37503 8 = true := by rfl
theorem verify37511 : validBlock fastDb fastHints 38048 37511 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
