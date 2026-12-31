module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify50225 : validBlock fastDb fastHints 38048 50225 128 = true := by rfl
theorem verify50353 : validBlock fastDb fastHints 38048 50353 128 = true := by rfl
theorem verify50481 : validBlock fastDb fastHints 38048 50481 128 = true := by rfl
theorem verify50609 : validBlock fastDb fastHints 38048 50609 47 = true := by rfl
theorem verify50656 : validBlock fastDb fastHints 38048 50656 23 = true := by rfl
theorem verify50679 : validBlock fastDb fastHints 38048 50679 36 = true := by rfl
theorem verify50715 : validBlock fastDb fastHints 38048 50715 23 = true := by rfl
theorem verify50738 : validBlock fastDb fastHints 38048 50738 35 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
