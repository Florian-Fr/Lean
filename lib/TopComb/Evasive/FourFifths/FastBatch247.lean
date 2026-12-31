module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44167 : validBlock fastDb fastHints 38048 44167 14 = true := by rfl
theorem verify44181 : validBlock fastDb fastHints 38048 44181 11 = true := by rfl
theorem verify44192 : validBlock fastDb fastHints 38048 44192 15 = true := by rfl
theorem verify44207 : validBlock fastDb fastHints 38048 44207 9 = true := by rfl
theorem verify44216 : validBlock fastDb fastHints 38048 44216 12 = true := by rfl
theorem verify44228 : validBlock fastDb fastHints 38048 44228 16 = true := by rfl
theorem verify44244 : validBlock fastDb fastHints 38048 44244 11 = true := by rfl
theorem verify44255 : validBlock fastDb fastHints 38048 44255 17 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
