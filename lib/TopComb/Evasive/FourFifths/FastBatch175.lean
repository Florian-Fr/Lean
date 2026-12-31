module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28924 : validBlock fastDb fastHints 38048 28924 7 = true := by rfl
theorem verify28931 : validBlock fastDb fastHints 38048 28931 10 = true := by rfl
theorem verify28941 : validBlock fastDb fastHints 38048 28941 5 = true := by rfl
theorem verify28946 : validBlock fastDb fastHints 38048 28946 9 = true := by rfl
theorem verify28955 : validBlock fastDb fastHints 38048 28955 10 = true := by rfl
theorem verify28965 : validBlock fastDb fastHints 38048 28965 6 = true := by rfl
theorem verify28971 : validBlock fastDb fastHints 38048 28971 7 = true := by rfl
theorem verify28978 : validBlock fastDb fastHints 38048 28978 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
