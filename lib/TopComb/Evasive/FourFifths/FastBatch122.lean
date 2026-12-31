module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23967 : validBlock fastDb fastHints 38048 23967 6 = true := by rfl
theorem verify23973 : validBlock fastDb fastHints 38048 23973 11 = true := by rfl
theorem verify23984 : validBlock fastDb fastHints 38048 23984 6 = true := by rfl
theorem verify23990 : validBlock fastDb fastHints 38048 23990 8 = true := by rfl
theorem verify23998 : validBlock fastDb fastHints 38048 23998 9 = true := by rfl
theorem verify24007 : validBlock fastDb fastHints 38048 24007 7 = true := by rfl
theorem verify24014 : validBlock fastDb fastHints 38048 24014 6 = true := by rfl
theorem verify24020 : validBlock fastDb fastHints 38048 24020 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
