module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2084 : validBlock fastDb fastHints 38048 2084 5 = true := by rfl
theorem verify2089 : validBlock fastDb fastHints 38048 2089 2 = true := by rfl
theorem verify2091 : validBlock fastDb fastHints 38048 2091 4 = true := by rfl
theorem verify2095 : validBlock fastDb fastHints 38048 2095 5 = true := by rfl
theorem verify2100 : validBlock fastDb fastHints 38048 2100 10 = true := by rfl
theorem verify2110 : validBlock fastDb fastHints 38048 2110 6 = true := by rfl
theorem verify2116 : validBlock fastDb fastHints 38048 2116 5 = true := by rfl
theorem verify2121 : validBlock fastDb fastHints 38048 2121 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
