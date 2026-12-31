module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify32389 : validBlock fastDb fastHints 38048 32389 128 = true := by rfl
theorem verify32517 : validBlock fastDb fastHints 38048 32517 128 = true := by rfl
theorem verify32645 : validBlock fastDb fastHints 38048 32645 54 = true := by rfl
theorem verify32699 : validBlock fastDb fastHints 38048 32699 13 = true := by rfl
theorem verify32712 : validBlock fastDb fastHints 38048 32712 5 = true := by rfl
theorem verify32717 : validBlock fastDb fastHints 38048 32717 15 = true := by rfl
theorem verify32732 : validBlock fastDb fastHints 38048 32732 14 = true := by rfl
theorem verify32746 : validBlock fastDb fastHints 38048 32746 17 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
