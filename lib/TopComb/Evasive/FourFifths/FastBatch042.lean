module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2206 : validBlock fastDb fastHints 38048 2206 2 = true := by rfl
theorem verify2208 : validBlock fastDb fastHints 38048 2208 1 = true := by rfl
theorem verify2209 : validBlock fastDb fastHints 38048 2209 1 = true := by rfl
theorem verify2210 : validBlock fastDb fastHints 38048 2210 2 = true := by rfl
theorem verify2212 : validBlock fastDb fastHints 38048 2212 4 = true := by rfl
theorem verify2216 : validBlock fastDb fastHints 38048 2216 3 = true := by rfl
theorem verify2219 : validBlock fastDb fastHints 38048 2219 3 = true := by rfl
theorem verify2222 : validBlock fastDb fastHints 38048 2222 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
