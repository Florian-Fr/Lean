module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44272 : validBlock fastDb fastHints 38048 44272 13 = true := by rfl
theorem verify44285 : validBlock fastDb fastHints 38048 44285 12 = true := by rfl
theorem verify44297 : validBlock fastDb fastHints 38048 44297 13 = true := by rfl
theorem verify44310 : validBlock fastDb fastHints 38048 44310 10 = true := by rfl
theorem verify44320 : validBlock fastDb fastHints 38048 44320 23 = true := by rfl
theorem verify44343 : validBlock fastDb fastHints 38048 44343 22 = true := by rfl
theorem verify44365 : validBlock fastDb fastHints 38048 44365 12 = true := by rfl
theorem verify44377 : validBlock fastDb fastHints 38048 44377 25 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
