module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1003 : validBlock fastDb fastHints 38048 1003 2 = true := by rfl
theorem verify1005 : validBlock fastDb fastHints 38048 1005 4 = true := by rfl
theorem verify1009 : validBlock fastDb fastHints 38048 1009 8 = true := by rfl
theorem verify1017 : validBlock fastDb fastHints 38048 1017 4 = true := by rfl
theorem verify1021 : validBlock fastDb fastHints 38048 1021 7 = true := by rfl
theorem verify1028 : validBlock fastDb fastHints 38048 1028 1 = true := by rfl
theorem verify1029 : validBlock fastDb fastHints 38048 1029 4 = true := by rfl
theorem verify1033 : validBlock fastDb fastHints 38048 1033 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
