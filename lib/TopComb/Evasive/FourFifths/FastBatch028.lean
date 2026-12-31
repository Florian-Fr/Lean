module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1782 : validBlock fastDb fastHints 38048 1782 1 = true := by rfl
theorem verify1783 : validBlock fastDb fastHints 38048 1783 1 = true := by rfl
theorem verify1784 : validBlock fastDb fastHints 38048 1784 5 = true := by rfl
theorem verify1789 : validBlock fastDb fastHints 38048 1789 4 = true := by rfl
theorem verify1793 : validBlock fastDb fastHints 38048 1793 2 = true := by rfl
theorem verify1795 : validBlock fastDb fastHints 38048 1795 2 = true := by rfl
theorem verify1797 : validBlock fastDb fastHints 38048 1797 3 = true := by rfl
theorem verify1800 : validBlock fastDb fastHints 38048 1800 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
