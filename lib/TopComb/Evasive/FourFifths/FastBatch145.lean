module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26218 : validBlock fastDb fastHints 38048 26218 12 = true := by rfl
theorem verify26230 : validBlock fastDb fastHints 38048 26230 16 = true := by rfl
theorem verify26246 : validBlock fastDb fastHints 38048 26246 20 = true := by rfl
theorem verify26266 : validBlock fastDb fastHints 38048 26266 12 = true := by rfl
theorem verify26278 : validBlock fastDb fastHints 38048 26278 15 = true := by rfl
theorem verify26293 : validBlock fastDb fastHints 38048 26293 9 = true := by rfl
theorem verify26302 : validBlock fastDb fastHints 38048 26302 9 = true := by rfl
theorem verify26311 : validBlock fastDb fastHints 38048 26311 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
