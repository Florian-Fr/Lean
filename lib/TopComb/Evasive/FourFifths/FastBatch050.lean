module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2444 : validBlock fastDb fastHints 38048 2444 4 = true := by rfl
theorem verify2448 : validBlock fastDb fastHints 38048 2448 5 = true := by rfl
theorem verify2453 : validBlock fastDb fastHints 38048 2453 2 = true := by rfl
theorem verify2455 : validBlock fastDb fastHints 38048 2455 4 = true := by rfl
theorem verify2459 : validBlock fastDb fastHints 38048 2459 2 = true := by rfl
theorem verify2461 : validBlock fastDb fastHints 38048 2461 2 = true := by rfl
theorem verify2463 : validBlock fastDb fastHints 38048 2463 9 = true := by rfl
theorem verify2472 : validBlock fastDb fastHints 38048 2472 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
