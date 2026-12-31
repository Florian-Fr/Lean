module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify16656 : validBlock fastDb fastHints 38048 16656 128 = true := by rfl
theorem verify16784 : validBlock fastDb fastHints 38048 16784 128 = true := by rfl
theorem verify16912 : validBlock fastDb fastHints 38048 16912 128 = true := by rfl
theorem verify17040 : validBlock fastDb fastHints 38048 17040 128 = true := by rfl
theorem verify17168 : validBlock fastDb fastHints 38048 17168 128 = true := by rfl
theorem verify17296 : validBlock fastDb fastHints 38048 17296 128 = true := by rfl
theorem verify17424 : validBlock fastDb fastHints 38048 17424 128 = true := by rfl
theorem verify17552 : validBlock fastDb fastHints 38048 17552 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
