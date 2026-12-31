module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40663 : validBlock fastDb fastHints 38048 40663 10 = true := by rfl
theorem verify40673 : validBlock fastDb fastHints 38048 40673 6 = true := by rfl
theorem verify40679 : validBlock fastDb fastHints 38048 40679 9 = true := by rfl
theorem verify40688 : validBlock fastDb fastHints 38048 40688 8 = true := by rfl
theorem verify40696 : validBlock fastDb fastHints 38048 40696 9 = true := by rfl
theorem verify40705 : validBlock fastDb fastHints 38048 40705 7 = true := by rfl
theorem verify40712 : validBlock fastDb fastHints 38048 40712 12 = true := by rfl
theorem verify40724 : validBlock fastDb fastHints 38048 40724 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
