module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28531 : validBlock fastDb fastHints 38048 28531 6 = true := by rfl
theorem verify28537 : validBlock fastDb fastHints 38048 28537 11 = true := by rfl
theorem verify28548 : validBlock fastDb fastHints 38048 28548 7 = true := by rfl
theorem verify28555 : validBlock fastDb fastHints 38048 28555 14 = true := by rfl
theorem verify28569 : validBlock fastDb fastHints 38048 28569 6 = true := by rfl
theorem verify28575 : validBlock fastDb fastHints 38048 28575 10 = true := by rfl
theorem verify28585 : validBlock fastDb fastHints 38048 28585 7 = true := by rfl
theorem verify28592 : validBlock fastDb fastHints 38048 28592 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
