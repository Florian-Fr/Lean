module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1129 : validBlock fastDb fastHints 38048 1129 5 = true := by rfl
theorem verify1134 : validBlock fastDb fastHints 38048 1134 4 = true := by rfl
theorem verify1138 : validBlock fastDb fastHints 38048 1138 6 = true := by rfl
theorem verify1144 : validBlock fastDb fastHints 38048 1144 4 = true := by rfl
theorem verify1148 : validBlock fastDb fastHints 38048 1148 5 = true := by rfl
theorem verify1153 : validBlock fastDb fastHints 38048 1153 3 = true := by rfl
theorem verify1156 : validBlock fastDb fastHints 38048 1156 3 = true := by rfl
theorem verify1159 : validBlock fastDb fastHints 38048 1159 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
