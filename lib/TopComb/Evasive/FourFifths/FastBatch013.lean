module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1236 : validBlock fastDb fastHints 38048 1236 3 = true := by rfl
theorem verify1239 : validBlock fastDb fastHints 38048 1239 4 = true := by rfl
theorem verify1243 : validBlock fastDb fastHints 38048 1243 3 = true := by rfl
theorem verify1246 : validBlock fastDb fastHints 38048 1246 5 = true := by rfl
theorem verify1251 : validBlock fastDb fastHints 38048 1251 4 = true := by rfl
theorem verify1255 : validBlock fastDb fastHints 38048 1255 4 = true := by rfl
theorem verify1259 : validBlock fastDb fastHints 38048 1259 6 = true := by rfl
theorem verify1265 : validBlock fastDb fastHints 38048 1265 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
