module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify50773 : validBlock fastDb fastHints 38048 50773 25 = true := by rfl
theorem verify50798 : validBlock fastDb fastHints 38048 50798 18 = true := by rfl
theorem verify50816 : validBlock fastDb fastHints 38048 50816 18 = true := by rfl
theorem verify50834 : validBlock fastDb fastHints 38048 50834 20 = true := by rfl
theorem verify50854 : validBlock fastDb fastHints 38048 50854 32 = true := by rfl
theorem verify50886 : validBlock fastDb fastHints 38048 50886 23 = true := by rfl
theorem verify50909 : validBlock fastDb fastHints 38048 50909 19 = true := by rfl
theorem verify50928 : validBlock fastDb fastHints 38048 50928 24 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
