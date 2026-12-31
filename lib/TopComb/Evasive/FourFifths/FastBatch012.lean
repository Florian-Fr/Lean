module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1199 : validBlock fastDb fastHints 38048 1199 5 = true := by rfl
theorem verify1204 : validBlock fastDb fastHints 38048 1204 4 = true := by rfl
theorem verify1208 : validBlock fastDb fastHints 38048 1208 4 = true := by rfl
theorem verify1212 : validBlock fastDb fastHints 38048 1212 4 = true := by rfl
theorem verify1216 : validBlock fastDb fastHints 38048 1216 5 = true := by rfl
theorem verify1221 : validBlock fastDb fastHints 38048 1221 4 = true := by rfl
theorem verify1225 : validBlock fastDb fastHints 38048 1225 7 = true := by rfl
theorem verify1232 : validBlock fastDb fastHints 38048 1232 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
