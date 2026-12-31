module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2477 : validBlock fastDb fastHints 38048 2477 4 = true := by rfl
theorem verify2481 : validBlock fastDb fastHints 38048 2481 3 = true := by rfl
theorem verify2484 : validBlock fastDb fastHints 38048 2484 3 = true := by rfl
theorem verify2487 : validBlock fastDb fastHints 38048 2487 7 = true := by rfl
theorem verify2494 : validBlock fastDb fastHints 38048 2494 3 = true := by rfl
theorem verify2497 : validBlock fastDb fastHints 38048 2497 3 = true := by rfl
theorem verify2500 : validBlock fastDb fastHints 38048 2500 2 = true := by rfl
theorem verify2502 : validBlock fastDb fastHints 38048 2502 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
