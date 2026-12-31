module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2225 : validBlock fastDb fastHints 38048 2225 7 = true := by rfl
theorem verify2232 : validBlock fastDb fastHints 38048 2232 4 = true := by rfl
theorem verify2236 : validBlock fastDb fastHints 38048 2236 2 = true := by rfl
theorem verify2238 : validBlock fastDb fastHints 38048 2238 3 = true := by rfl
theorem verify2241 : validBlock fastDb fastHints 38048 2241 2 = true := by rfl
theorem verify2243 : validBlock fastDb fastHints 38048 2243 4 = true := by rfl
theorem verify2247 : validBlock fastDb fastHints 38048 2247 3 = true := by rfl
theorem verify2250 : validBlock fastDb fastHints 38048 2250 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
