module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify968 : validBlock fastDb fastHints 38048 968 5 = true := by rfl
theorem verify973 : validBlock fastDb fastHints 38048 973 14 = true := by rfl
theorem verify987 : validBlock fastDb fastHints 38048 987 4 = true := by rfl
theorem verify991 : validBlock fastDb fastHints 38048 991 2 = true := by rfl
theorem verify993 : validBlock fastDb fastHints 38048 993 1 = true := by rfl
theorem verify994 : validBlock fastDb fastHints 38048 994 2 = true := by rfl
theorem verify996 : validBlock fastDb fastHints 38048 996 4 = true := by rfl
theorem verify1000 : validBlock fastDb fastHints 38048 1000 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
