module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify6366 : validBlock fastDb fastHints 38048 6366 128 = true := by rfl
theorem verify6494 : validBlock fastDb fastHints 38048 6494 128 = true := by rfl
theorem verify6622 : validBlock fastDb fastHints 38048 6622 128 = true := by rfl
theorem verify6750 : validBlock fastDb fastHints 38048 6750 128 = true := by rfl
theorem verify6878 : validBlock fastDb fastHints 38048 6878 128 = true := by rfl
theorem verify7006 : validBlock fastDb fastHints 38048 7006 128 = true := by rfl
theorem verify7134 : validBlock fastDb fastHints 38048 7134 128 = true := by rfl
theorem verify7262 : validBlock fastDb fastHints 38048 7262 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
