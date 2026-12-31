module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2049 : validBlock fastDb fastHints 38048 2049 3 = true := by rfl
theorem verify2052 : validBlock fastDb fastHints 38048 2052 3 = true := by rfl
theorem verify2055 : validBlock fastDb fastHints 38048 2055 5 = true := by rfl
theorem verify2060 : validBlock fastDb fastHints 38048 2060 7 = true := by rfl
theorem verify2067 : validBlock fastDb fastHints 38048 2067 3 = true := by rfl
theorem verify2070 : validBlock fastDb fastHints 38048 2070 7 = true := by rfl
theorem verify2077 : validBlock fastDb fastHints 38048 2077 3 = true := by rfl
theorem verify2080 : validBlock fastDb fastHints 38048 2080 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
