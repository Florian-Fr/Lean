module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24554 : validBlock fastDb fastHints 38048 24554 7 = true := by rfl
theorem verify24561 : validBlock fastDb fastHints 38048 24561 8 = true := by rfl
theorem verify24569 : validBlock fastDb fastHints 38048 24569 5 = true := by rfl
theorem verify24574 : validBlock fastDb fastHints 38048 24574 8 = true := by rfl
theorem verify24582 : validBlock fastDb fastHints 38048 24582 7 = true := by rfl
theorem verify24589 : validBlock fastDb fastHints 38048 24589 3 = true := by rfl
theorem verify24592 : validBlock fastDb fastHints 38048 24592 4 = true := by rfl
theorem verify24596 : validBlock fastDb fastHints 38048 24596 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
