module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify5342 : validBlock fastDb fastHints 38048 5342 128 = true := by rfl
theorem verify5470 : validBlock fastDb fastHints 38048 5470 128 = true := by rfl
theorem verify5598 : validBlock fastDb fastHints 38048 5598 128 = true := by rfl
theorem verify5726 : validBlock fastDb fastHints 38048 5726 128 = true := by rfl
theorem verify5854 : validBlock fastDb fastHints 38048 5854 128 = true := by rfl
theorem verify5982 : validBlock fastDb fastHints 38048 5982 128 = true := by rfl
theorem verify6110 : validBlock fastDb fastHints 38048 6110 128 = true := by rfl
theorem verify6238 : validBlock fastDb fastHints 38048 6238 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
