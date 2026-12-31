module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24600 : validBlock fastDb fastHints 38048 24600 8 = true := by rfl
theorem verify24608 : validBlock fastDb fastHints 38048 24608 8 = true := by rfl
theorem verify24616 : validBlock fastDb fastHints 38048 24616 7 = true := by rfl
theorem verify24623 : validBlock fastDb fastHints 38048 24623 3 = true := by rfl
theorem verify24626 : validBlock fastDb fastHints 38048 24626 3 = true := by rfl
theorem verify24629 : validBlock fastDb fastHints 38048 24629 8 = true := by rfl
theorem verify24637 : validBlock fastDb fastHints 38048 24637 4 = true := by rfl
theorem verify24641 : validBlock fastDb fastHints 38048 24641 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
