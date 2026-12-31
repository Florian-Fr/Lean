module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2153 : validBlock fastDb fastHints 38048 2153 1 = true := by rfl
theorem verify2154 : validBlock fastDb fastHints 38048 2154 3 = true := by rfl
theorem verify2157 : validBlock fastDb fastHints 38048 2157 4 = true := by rfl
theorem verify2161 : validBlock fastDb fastHints 38048 2161 7 = true := by rfl
theorem verify2168 : validBlock fastDb fastHints 38048 2168 4 = true := by rfl
theorem verify2172 : validBlock fastDb fastHints 38048 2172 4 = true := by rfl
theorem verify2176 : validBlock fastDb fastHints 38048 2176 4 = true := by rfl
theorem verify2180 : validBlock fastDb fastHints 38048 2180 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
