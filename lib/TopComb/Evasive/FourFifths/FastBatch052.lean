module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2504 : validBlock fastDb fastHints 38048 2504 3 = true := by rfl
theorem verify2507 : validBlock fastDb fastHints 38048 2507 4 = true := by rfl
theorem verify2511 : validBlock fastDb fastHints 38048 2511 9 = true := by rfl
theorem verify2520 : validBlock fastDb fastHints 38048 2520 6 = true := by rfl
theorem verify2526 : validBlock fastDb fastHints 38048 2526 6 = true := by rfl
theorem verify2532 : validBlock fastDb fastHints 38048 2532 5 = true := by rfl
theorem verify2537 : validBlock fastDb fastHints 38048 2537 4 = true := by rfl
theorem verify2541 : validBlock fastDb fastHints 38048 2541 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
