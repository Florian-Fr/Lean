module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify8414 : validBlock fastDb fastHints 38048 8414 128 = true := by rfl
theorem verify8542 : validBlock fastDb fastHints 38048 8542 128 = true := by rfl
theorem verify8670 : validBlock fastDb fastHints 38048 8670 128 = true := by rfl
theorem verify8798 : validBlock fastDb fastHints 38048 8798 128 = true := by rfl
theorem verify8926 : validBlock fastDb fastHints 38048 8926 128 = true := by rfl
theorem verify9054 : validBlock fastDb fastHints 38048 9054 128 = true := by rfl
theorem verify9182 : validBlock fastDb fastHints 38048 9182 128 = true := by rfl
theorem verify9310 : validBlock fastDb fastHints 38048 9310 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
