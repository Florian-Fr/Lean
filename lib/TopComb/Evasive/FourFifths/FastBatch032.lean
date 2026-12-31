module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1876 : validBlock fastDb fastHints 38048 1876 11 = true := by rfl
theorem verify1887 : validBlock fastDb fastHints 38048 1887 5 = true := by rfl
theorem verify1892 : validBlock fastDb fastHints 38048 1892 4 = true := by rfl
theorem verify1896 : validBlock fastDb fastHints 38048 1896 2 = true := by rfl
theorem verify1898 : validBlock fastDb fastHints 38048 1898 2 = true := by rfl
theorem verify1900 : validBlock fastDb fastHints 38048 1900 2 = true := by rfl
theorem verify1902 : validBlock fastDb fastHints 38048 1902 5 = true := by rfl
theorem verify1907 : validBlock fastDb fastHints 38048 1907 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
