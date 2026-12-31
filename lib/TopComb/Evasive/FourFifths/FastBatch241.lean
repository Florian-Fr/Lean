module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify43471 : validBlock fastDb fastHints 38048 43471 18 = true := by rfl
theorem verify43489 : validBlock fastDb fastHints 38048 43489 29 = true := by rfl
theorem verify43518 : validBlock fastDb fastHints 38048 43518 11 = true := by rfl
theorem verify43529 : validBlock fastDb fastHints 38048 43529 11 = true := by rfl
theorem verify43540 : validBlock fastDb fastHints 38048 43540 21 = true := by rfl
theorem verify43561 : validBlock fastDb fastHints 38048 43561 15 = true := by rfl
theorem verify43576 : validBlock fastDb fastHints 38048 43576 29 = true := by rfl
theorem verify43605 : validBlock fastDb fastHints 38048 43605 33 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
