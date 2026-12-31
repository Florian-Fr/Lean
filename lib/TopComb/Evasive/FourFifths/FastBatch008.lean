module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1039 : validBlock fastDb fastHints 38048 1039 2 = true := by rfl
theorem verify1041 : validBlock fastDb fastHints 38048 1041 12 = true := by rfl
theorem verify1053 : validBlock fastDb fastHints 38048 1053 5 = true := by rfl
theorem verify1058 : validBlock fastDb fastHints 38048 1058 9 = true := by rfl
theorem verify1067 : validBlock fastDb fastHints 38048 1067 4 = true := by rfl
theorem verify1071 : validBlock fastDb fastHints 38048 1071 2 = true := by rfl
theorem verify1073 : validBlock fastDb fastHints 38048 1073 2 = true := by rfl
theorem verify1075 : validBlock fastDb fastHints 38048 1075 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
