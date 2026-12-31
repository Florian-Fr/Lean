module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify10462 : validBlock fastDb fastHints 38048 10462 128 = true := by rfl
theorem verify10590 : validBlock fastDb fastHints 38048 10590 128 = true := by rfl
theorem verify10718 : validBlock fastDb fastHints 38048 10718 128 = true := by rfl
theorem verify10846 : validBlock fastDb fastHints 38048 10846 128 = true := by rfl
theorem verify10974 : validBlock fastDb fastHints 38048 10974 128 = true := by rfl
theorem verify11102 : validBlock fastDb fastHints 38048 11102 128 = true := by rfl
theorem verify11230 : validBlock fastDb fastHints 38048 11230 128 = true := by rfl
theorem verify11358 : validBlock fastDb fastHints 38048 11358 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
