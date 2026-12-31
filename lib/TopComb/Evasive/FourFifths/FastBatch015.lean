module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1305 : validBlock fastDb fastHints 38048 1305 5 = true := by rfl
theorem verify1310 : validBlock fastDb fastHints 38048 1310 5 = true := by rfl
theorem verify1315 : validBlock fastDb fastHints 38048 1315 4 = true := by rfl
theorem verify1319 : validBlock fastDb fastHints 38048 1319 4 = true := by rfl
theorem verify1323 : validBlock fastDb fastHints 38048 1323 4 = true := by rfl
theorem verify1327 : validBlock fastDb fastHints 38048 1327 6 = true := by rfl
theorem verify1333 : validBlock fastDb fastHints 38048 1333 5 = true := by rfl
theorem verify1338 : validBlock fastDb fastHints 38048 1338 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
