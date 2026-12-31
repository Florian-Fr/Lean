module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1726 : validBlock fastDb fastHints 38048 1726 15 = true := by rfl
theorem verify1741 : validBlock fastDb fastHints 38048 1741 5 = true := by rfl
theorem verify1746 : validBlock fastDb fastHints 38048 1746 6 = true := by rfl
theorem verify1752 : validBlock fastDb fastHints 38048 1752 2 = true := by rfl
theorem verify1754 : validBlock fastDb fastHints 38048 1754 2 = true := by rfl
theorem verify1756 : validBlock fastDb fastHints 38048 1756 2 = true := by rfl
theorem verify1758 : validBlock fastDb fastHints 38048 1758 2 = true := by rfl
theorem verify1760 : validBlock fastDb fastHints 38048 1760 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
