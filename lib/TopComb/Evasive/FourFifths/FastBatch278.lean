module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify50952 : validBlock fastDb fastHints 38048 50952 19 = true := by rfl
theorem verify50971 : validBlock fastDb fastHints 38048 50971 20 = true := by rfl
theorem verify50991 : validBlock fastDb fastHints 38048 50991 25 = true := by rfl
theorem verify51016 : validBlock fastDb fastHints 38048 51016 24 = true := by rfl
theorem verify51040 : validBlock fastDb fastHints 38048 51040 23 = true := by rfl
theorem verify51063 : validBlock fastDb fastHints 38048 51063 23 = true := by rfl
theorem verify51086 : validBlock fastDb fastHints 38048 51086 20 = true := by rfl
theorem verify51106 : validBlock fastDb fastHints 38048 51106 28 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
