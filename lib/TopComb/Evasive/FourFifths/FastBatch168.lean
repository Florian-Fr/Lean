module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28380 : validBlock fastDb fastHints 38048 28380 9 = true := by rfl
theorem verify28389 : validBlock fastDb fastHints 38048 28389 7 = true := by rfl
theorem verify28396 : validBlock fastDb fastHints 38048 28396 13 = true := by rfl
theorem verify28409 : validBlock fastDb fastHints 38048 28409 13 = true := by rfl
theorem verify28422 : validBlock fastDb fastHints 38048 28422 10 = true := by rfl
theorem verify28432 : validBlock fastDb fastHints 38048 28432 11 = true := by rfl
theorem verify28443 : validBlock fastDb fastHints 38048 28443 11 = true := by rfl
theorem verify28454 : validBlock fastDb fastHints 38048 28454 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
