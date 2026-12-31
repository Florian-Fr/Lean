module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24028 : validBlock fastDb fastHints 38048 24028 9 = true := by rfl
theorem verify24037 : validBlock fastDb fastHints 38048 24037 18 = true := by rfl
theorem verify24055 : validBlock fastDb fastHints 38048 24055 19 = true := by rfl
theorem verify24074 : validBlock fastDb fastHints 38048 24074 33 = true := by rfl
theorem verify24107 : validBlock fastDb fastHints 38048 24107 18 = true := by rfl
theorem verify24125 : validBlock fastDb fastHints 38048 24125 9 = true := by rfl
theorem verify24134 : validBlock fastDb fastHints 38048 24134 9 = true := by rfl
theorem verify24143 : validBlock fastDb fastHints 38048 24143 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
