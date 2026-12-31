module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1909 : validBlock fastDb fastHints 38048 1909 2 = true := by rfl
theorem verify1911 : validBlock fastDb fastHints 38048 1911 2 = true := by rfl
theorem verify1913 : validBlock fastDb fastHints 38048 1913 4 = true := by rfl
theorem verify1917 : validBlock fastDb fastHints 38048 1917 4 = true := by rfl
theorem verify1921 : validBlock fastDb fastHints 38048 1921 3 = true := by rfl
theorem verify1924 : validBlock fastDb fastHints 38048 1924 2 = true := by rfl
theorem verify1926 : validBlock fastDb fastHints 38048 1926 3 = true := by rfl
theorem verify1929 : validBlock fastDb fastHints 38048 1929 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
