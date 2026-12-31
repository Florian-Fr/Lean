module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify3136 : validBlock fastDb fastHints 38048 3136 9 = true := by rfl
theorem verify3145 : validBlock fastDb fastHints 38048 3145 2 = true := by rfl
theorem verify3147 : validBlock fastDb fastHints 38048 3147 1 = true := by rfl
theorem verify3148 : validBlock fastDb fastHints 38048 3148 2 = true := by rfl
theorem verify3150 : validBlock fastDb fastHints 38048 3150 4 = true := by rfl
theorem verify3154 : validBlock fastDb fastHints 38048 3154 11 = true := by rfl
theorem verify3165 : validBlock fastDb fastHints 38048 3165 1 = true := by rfl
theorem verify3166 : validBlock fastDb fastHints 38048 3166 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
