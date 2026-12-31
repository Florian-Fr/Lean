module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21916 : validBlock fastDb fastHints 38048 21916 12 = true := by rfl
theorem verify21928 : validBlock fastDb fastHints 38048 21928 10 = true := by rfl
theorem verify21938 : validBlock fastDb fastHints 38048 21938 10 = true := by rfl
theorem verify21948 : validBlock fastDb fastHints 38048 21948 9 = true := by rfl
theorem verify21957 : validBlock fastDb fastHints 38048 21957 8 = true := by rfl
theorem verify21965 : validBlock fastDb fastHints 38048 21965 10 = true := by rfl
theorem verify21975 : validBlock fastDb fastHints 38048 21975 13 = true := by rfl
theorem verify21988 : validBlock fastDb fastHints 38048 21988 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
