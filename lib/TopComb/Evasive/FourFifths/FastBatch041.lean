module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2184 : validBlock fastDb fastHints 38048 2184 4 = true := by rfl
theorem verify2188 : validBlock fastDb fastHints 38048 2188 4 = true := by rfl
theorem verify2192 : validBlock fastDb fastHints 38048 2192 2 = true := by rfl
theorem verify2194 : validBlock fastDb fastHints 38048 2194 2 = true := by rfl
theorem verify2196 : validBlock fastDb fastHints 38048 2196 4 = true := by rfl
theorem verify2200 : validBlock fastDb fastHints 38048 2200 2 = true := by rfl
theorem verify2202 : validBlock fastDb fastHints 38048 2202 1 = true := by rfl
theorem verify2203 : validBlock fastDb fastHints 38048 2203 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
