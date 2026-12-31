module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify3024 : validBlock fastDb fastHints 38048 3024 38 = true := by rfl
theorem verify3062 : validBlock fastDb fastHints 38048 3062 9 = true := by rfl
theorem verify3071 : validBlock fastDb fastHints 38048 3071 9 = true := by rfl
theorem verify3080 : validBlock fastDb fastHints 38048 3080 8 = true := by rfl
theorem verify3088 : validBlock fastDb fastHints 38048 3088 13 = true := by rfl
theorem verify3101 : validBlock fastDb fastHints 38048 3101 7 = true := by rfl
theorem verify3108 : validBlock fastDb fastHints 38048 3108 12 = true := by rfl
theorem verify3120 : validBlock fastDb fastHints 38048 3120 16 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
