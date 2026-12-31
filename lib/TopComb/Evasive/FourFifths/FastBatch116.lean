module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23296 : validBlock fastDb fastHints 38048 23296 7 = true := by rfl
theorem verify23303 : validBlock fastDb fastHints 38048 23303 5 = true := by rfl
theorem verify23308 : validBlock fastDb fastHints 38048 23308 8 = true := by rfl
theorem verify23316 : validBlock fastDb fastHints 38048 23316 6 = true := by rfl
theorem verify23322 : validBlock fastDb fastHints 38048 23322 8 = true := by rfl
theorem verify23330 : validBlock fastDb fastHints 38048 23330 128 = true := by rfl
theorem verify23458 : validBlock fastDb fastHints 38048 23458 128 = true := by rfl
theorem verify23586 : validBlock fastDb fastHints 38048 23586 74 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
