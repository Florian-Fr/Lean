module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44081 : validBlock fastDb fastHints 38048 44081 14 = true := by rfl
theorem verify44095 : validBlock fastDb fastHints 38048 44095 9 = true := by rfl
theorem verify44104 : validBlock fastDb fastHints 38048 44104 9 = true := by rfl
theorem verify44113 : validBlock fastDb fastHints 38048 44113 11 = true := by rfl
theorem verify44124 : validBlock fastDb fastHints 38048 44124 11 = true := by rfl
theorem verify44135 : validBlock fastDb fastHints 38048 44135 8 = true := by rfl
theorem verify44143 : validBlock fastDb fastHints 38048 44143 9 = true := by rfl
theorem verify44152 : validBlock fastDb fastHints 38048 44152 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
