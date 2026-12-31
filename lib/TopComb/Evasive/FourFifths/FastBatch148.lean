module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26501 : validBlock fastDb fastHints 38048 26501 12 = true := by rfl
theorem verify26513 : validBlock fastDb fastHints 38048 26513 14 = true := by rfl
theorem verify26527 : validBlock fastDb fastHints 38048 26527 21 = true := by rfl
theorem verify26548 : validBlock fastDb fastHints 38048 26548 9 = true := by rfl
theorem verify26557 : validBlock fastDb fastHints 38048 26557 11 = true := by rfl
theorem verify26568 : validBlock fastDb fastHints 38048 26568 10 = true := by rfl
theorem verify26578 : validBlock fastDb fastHints 38048 26578 11 = true := by rfl
theorem verify26589 : validBlock fastDb fastHints 38048 26589 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
