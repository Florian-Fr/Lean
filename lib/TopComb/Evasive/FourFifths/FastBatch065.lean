module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify4318 : validBlock fastDb fastHints 38048 4318 128 = true := by rfl
theorem verify4446 : validBlock fastDb fastHints 38048 4446 128 = true := by rfl
theorem verify4574 : validBlock fastDb fastHints 38048 4574 128 = true := by rfl
theorem verify4702 : validBlock fastDb fastHints 38048 4702 128 = true := by rfl
theorem verify4830 : validBlock fastDb fastHints 38048 4830 128 = true := by rfl
theorem verify4958 : validBlock fastDb fastHints 38048 4958 128 = true := by rfl
theorem verify5086 : validBlock fastDb fastHints 38048 5086 128 = true := by rfl
theorem verify5214 : validBlock fastDb fastHints 38048 5214 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
