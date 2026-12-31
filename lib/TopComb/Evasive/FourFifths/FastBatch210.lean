module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify38761 : validBlock fastDb fastHints 38048 38761 128 = true := by rfl
theorem verify38889 : validBlock fastDb fastHints 38048 38889 48 = true := by rfl
theorem verify38937 : validBlock fastDb fastHints 38048 38937 18 = true := by rfl
theorem verify38955 : validBlock fastDb fastHints 38048 38955 15 = true := by rfl
theorem verify38970 : validBlock fastDb fastHints 38048 38970 35 = true := by rfl
theorem verify39005 : validBlock fastDb fastHints 38048 39005 58 = true := by rfl
theorem verify39063 : validBlock fastDb fastHints 38048 39063 30 = true := by rfl
theorem verify39093 : validBlock fastDb fastHints 38048 39093 21 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
