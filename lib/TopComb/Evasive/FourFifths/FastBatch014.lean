module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1268 : validBlock fastDb fastHints 38048 1268 5 = true := by rfl
theorem verify1273 : validBlock fastDb fastHints 38048 1273 5 = true := by rfl
theorem verify1278 : validBlock fastDb fastHints 38048 1278 7 = true := by rfl
theorem verify1285 : validBlock fastDb fastHints 38048 1285 7 = true := by rfl
theorem verify1292 : validBlock fastDb fastHints 38048 1292 3 = true := by rfl
theorem verify1295 : validBlock fastDb fastHints 38048 1295 4 = true := by rfl
theorem verify1299 : validBlock fastDb fastHints 38048 1299 3 = true := by rfl
theorem verify1302 : validBlock fastDb fastHints 38048 1302 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
