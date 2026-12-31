module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2311 : validBlock fastDb fastHints 38048 2311 6 = true := by rfl
theorem verify2317 : validBlock fastDb fastHints 38048 2317 2 = true := by rfl
theorem verify2319 : validBlock fastDb fastHints 38048 2319 4 = true := by rfl
theorem verify2323 : validBlock fastDb fastHints 38048 2323 5 = true := by rfl
theorem verify2328 : validBlock fastDb fastHints 38048 2328 5 = true := by rfl
theorem verify2333 : validBlock fastDb fastHints 38048 2333 2 = true := by rfl
theorem verify2335 : validBlock fastDb fastHints 38048 2335 2 = true := by rfl
theorem verify2337 : validBlock fastDb fastHints 38048 2337 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
