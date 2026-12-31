module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2413 : validBlock fastDb fastHints 38048 2413 2 = true := by rfl
theorem verify2415 : validBlock fastDb fastHints 38048 2415 3 = true := by rfl
theorem verify2418 : validBlock fastDb fastHints 38048 2418 5 = true := by rfl
theorem verify2423 : validBlock fastDb fastHints 38048 2423 3 = true := by rfl
theorem verify2426 : validBlock fastDb fastHints 38048 2426 2 = true := by rfl
theorem verify2428 : validBlock fastDb fastHints 38048 2428 3 = true := by rfl
theorem verify2431 : validBlock fastDb fastHints 38048 2431 8 = true := by rfl
theorem verify2439 : validBlock fastDb fastHints 38048 2439 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
