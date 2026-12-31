module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1849 : validBlock fastDb fastHints 38048 1849 3 = true := by rfl
theorem verify1852 : validBlock fastDb fastHints 38048 1852 3 = true := by rfl
theorem verify1855 : validBlock fastDb fastHints 38048 1855 3 = true := by rfl
theorem verify1858 : validBlock fastDb fastHints 38048 1858 4 = true := by rfl
theorem verify1862 : validBlock fastDb fastHints 38048 1862 3 = true := by rfl
theorem verify1865 : validBlock fastDb fastHints 38048 1865 4 = true := by rfl
theorem verify1869 : validBlock fastDb fastHints 38048 1869 4 = true := by rfl
theorem verify1873 : validBlock fastDb fastHints 38048 1873 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
