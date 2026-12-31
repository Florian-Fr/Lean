module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26318 : validBlock fastDb fastHints 38048 26318 10 = true := by rfl
theorem verify26328 : validBlock fastDb fastHints 38048 26328 8 = true := by rfl
theorem verify26336 : validBlock fastDb fastHints 38048 26336 9 = true := by rfl
theorem verify26345 : validBlock fastDb fastHints 38048 26345 14 = true := by rfl
theorem verify26359 : validBlock fastDb fastHints 38048 26359 17 = true := by rfl
theorem verify26376 : validBlock fastDb fastHints 38048 26376 10 = true := by rfl
theorem verify26386 : validBlock fastDb fastHints 38048 26386 13 = true := by rfl
theorem verify26399 : validBlock fastDb fastHints 38048 26399 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
