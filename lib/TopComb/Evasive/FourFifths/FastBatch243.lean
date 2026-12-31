module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify43809 : validBlock fastDb fastHints 38048 43809 17 = true := by rfl
theorem verify43826 : validBlock fastDb fastHints 38048 43826 10 = true := by rfl
theorem verify43836 : validBlock fastDb fastHints 38048 43836 14 = true := by rfl
theorem verify43850 : validBlock fastDb fastHints 38048 43850 11 = true := by rfl
theorem verify43861 : validBlock fastDb fastHints 38048 43861 19 = true := by rfl
theorem verify43880 : validBlock fastDb fastHints 38048 43880 17 = true := by rfl
theorem verify43897 : validBlock fastDb fastHints 38048 43897 13 = true := by rfl
theorem verify43910 : validBlock fastDb fastHints 38048 43910 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
