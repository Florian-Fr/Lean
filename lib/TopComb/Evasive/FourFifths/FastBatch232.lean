module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42015 : validBlock fastDb fastHints 38048 42015 14 = true := by rfl
theorem verify42029 : validBlock fastDb fastHints 38048 42029 9 = true := by rfl
theorem verify42038 : validBlock fastDb fastHints 38048 42038 13 = true := by rfl
theorem verify42051 : validBlock fastDb fastHints 38048 42051 17 = true := by rfl
theorem verify42068 : validBlock fastDb fastHints 38048 42068 24 = true := by rfl
theorem verify42092 : validBlock fastDb fastHints 38048 42092 16 = true := by rfl
theorem verify42108 : validBlock fastDb fastHints 38048 42108 16 = true := by rfl
theorem verify42124 : validBlock fastDb fastHints 38048 42124 23 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
