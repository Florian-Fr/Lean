module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify39941 : validBlock fastDb fastHints 38048 39941 8 = true := by rfl
theorem verify39949 : validBlock fastDb fastHints 38048 39949 12 = true := by rfl
theorem verify39961 : validBlock fastDb fastHints 38048 39961 33 = true := by rfl
theorem verify39994 : validBlock fastDb fastHints 38048 39994 14 = true := by rfl
theorem verify40008 : validBlock fastDb fastHints 38048 40008 16 = true := by rfl
theorem verify40024 : validBlock fastDb fastHints 38048 40024 11 = true := by rfl
theorem verify40035 : validBlock fastDb fastHints 38048 40035 12 = true := by rfl
theorem verify40047 : validBlock fastDb fastHints 38048 40047 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
