module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1762 : validBlock fastDb fastHints 38048 1762 1 = true := by rfl
theorem verify1763 : validBlock fastDb fastHints 38048 1763 3 = true := by rfl
theorem verify1766 : validBlock fastDb fastHints 38048 1766 2 = true := by rfl
theorem verify1768 : validBlock fastDb fastHints 38048 1768 3 = true := by rfl
theorem verify1771 : validBlock fastDb fastHints 38048 1771 2 = true := by rfl
theorem verify1773 : validBlock fastDb fastHints 38048 1773 2 = true := by rfl
theorem verify1775 : validBlock fastDb fastHints 38048 1775 4 = true := by rfl
theorem verify1779 : validBlock fastDb fastHints 38048 1779 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
