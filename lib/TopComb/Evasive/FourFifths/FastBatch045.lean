module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2279 : validBlock fastDb fastHints 38048 2279 3 = true := by rfl
theorem verify2282 : validBlock fastDb fastHints 38048 2282 5 = true := by rfl
theorem verify2287 : validBlock fastDb fastHints 38048 2287 3 = true := by rfl
theorem verify2290 : validBlock fastDb fastHints 38048 2290 4 = true := by rfl
theorem verify2294 : validBlock fastDb fastHints 38048 2294 2 = true := by rfl
theorem verify2296 : validBlock fastDb fastHints 38048 2296 4 = true := by rfl
theorem verify2300 : validBlock fastDb fastHints 38048 2300 3 = true := by rfl
theorem verify2303 : validBlock fastDb fastHints 38048 2303 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
