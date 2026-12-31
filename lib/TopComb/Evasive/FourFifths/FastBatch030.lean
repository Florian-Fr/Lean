module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1828 : validBlock fastDb fastHints 38048 1828 2 = true := by rfl
theorem verify1830 : validBlock fastDb fastHints 38048 1830 3 = true := by rfl
theorem verify1833 : validBlock fastDb fastHints 38048 1833 3 = true := by rfl
theorem verify1836 : validBlock fastDb fastHints 38048 1836 2 = true := by rfl
theorem verify1838 : validBlock fastDb fastHints 38048 1838 3 = true := by rfl
theorem verify1841 : validBlock fastDb fastHints 38048 1841 2 = true := by rfl
theorem verify1843 : validBlock fastDb fastHints 38048 1843 3 = true := by rfl
theorem verify1846 : validBlock fastDb fastHints 38048 1846 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
