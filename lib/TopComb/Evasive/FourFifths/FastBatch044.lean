module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2253 : validBlock fastDb fastHints 38048 2253 3 = true := by rfl
theorem verify2256 : validBlock fastDb fastHints 38048 2256 2 = true := by rfl
theorem verify2258 : validBlock fastDb fastHints 38048 2258 4 = true := by rfl
theorem verify2262 : validBlock fastDb fastHints 38048 2262 3 = true := by rfl
theorem verify2265 : validBlock fastDb fastHints 38048 2265 3 = true := by rfl
theorem verify2268 : validBlock fastDb fastHints 38048 2268 7 = true := by rfl
theorem verify2275 : validBlock fastDb fastHints 38048 2275 2 = true := by rfl
theorem verify2277 : validBlock fastDb fastHints 38048 2277 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
