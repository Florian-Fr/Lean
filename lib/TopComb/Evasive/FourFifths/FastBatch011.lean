module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1162 : validBlock fastDb fastHints 38048 1162 3 = true := by rfl
theorem verify1165 : validBlock fastDb fastHints 38048 1165 11 = true := by rfl
theorem verify1176 : validBlock fastDb fastHints 38048 1176 7 = true := by rfl
theorem verify1183 : validBlock fastDb fastHints 38048 1183 3 = true := by rfl
theorem verify1186 : validBlock fastDb fastHints 38048 1186 3 = true := by rfl
theorem verify1189 : validBlock fastDb fastHints 38048 1189 2 = true := by rfl
theorem verify1191 : validBlock fastDb fastHints 38048 1191 3 = true := by rfl
theorem verify1194 : validBlock fastDb fastHints 38048 1194 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
