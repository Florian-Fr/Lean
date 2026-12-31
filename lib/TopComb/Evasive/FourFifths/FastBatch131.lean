module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24759 : validBlock fastDb fastHints 38048 24759 12 = true := by rfl
theorem verify24771 : validBlock fastDb fastHints 38048 24771 17 = true := by rfl
theorem verify24788 : validBlock fastDb fastHints 38048 24788 24 = true := by rfl
theorem verify24812 : validBlock fastDb fastHints 38048 24812 15 = true := by rfl
theorem verify24827 : validBlock fastDb fastHints 38048 24827 7 = true := by rfl
theorem verify24834 : validBlock fastDb fastHints 38048 24834 9 = true := by rfl
theorem verify24843 : validBlock fastDb fastHints 38048 24843 20 = true := by rfl
theorem verify24863 : validBlock fastDb fastHints 38048 24863 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
