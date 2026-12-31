module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify0 : validBlock fastDb fastHints 38048 0 116 = true := by rfl
theorem verify116 : validBlock fastDb fastHints 38048 116 112 = true := by rfl
theorem verify228 : validBlock fastDb fastHints 38048 228 128 = true := by rfl
theorem verify356 : validBlock fastDb fastHints 38048 356 96 = true := by rfl
theorem verify452 : validBlock fastDb fastHints 38048 452 13 = true := by rfl
theorem verify465 : validBlock fastDb fastHints 38048 465 15 = true := by rfl
theorem verify480 : validBlock fastDb fastHints 38048 480 6 = true := by rfl
theorem verify486 : validBlock fastDb fastHints 38048 486 16 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
