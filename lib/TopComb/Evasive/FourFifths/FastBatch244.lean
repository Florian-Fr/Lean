module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify43920 : validBlock fastDb fastHints 38048 43920 11 = true := by rfl
theorem verify43931 : validBlock fastDb fastHints 38048 43931 15 = true := by rfl
theorem verify43946 : validBlock fastDb fastHints 38048 43946 13 = true := by rfl
theorem verify43959 : validBlock fastDb fastHints 38048 43959 10 = true := by rfl
theorem verify43969 : validBlock fastDb fastHints 38048 43969 7 = true := by rfl
theorem verify43976 : validBlock fastDb fastHints 38048 43976 12 = true := by rfl
theorem verify43988 : validBlock fastDb fastHints 38048 43988 13 = true := by rfl
theorem verify44001 : validBlock fastDb fastHints 38048 44001 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
