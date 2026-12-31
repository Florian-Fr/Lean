module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1088 : validBlock fastDb fastHints 38048 1088 6 = true := by rfl
theorem verify1094 : validBlock fastDb fastHints 38048 1094 5 = true := by rfl
theorem verify1099 : validBlock fastDb fastHints 38048 1099 4 = true := by rfl
theorem verify1103 : validBlock fastDb fastHints 38048 1103 5 = true := by rfl
theorem verify1108 : validBlock fastDb fastHints 38048 1108 3 = true := by rfl
theorem verify1111 : validBlock fastDb fastHints 38048 1111 7 = true := by rfl
theorem verify1118 : validBlock fastDb fastHints 38048 1118 7 = true := by rfl
theorem verify1125 : validBlock fastDb fastHints 38048 1125 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
