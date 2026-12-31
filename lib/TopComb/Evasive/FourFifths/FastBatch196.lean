module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify36383 : validBlock fastDb fastHints 38048 36383 22 = true := by rfl
theorem verify36405 : validBlock fastDb fastHints 38048 36405 31 = true := by rfl
theorem verify36436 : validBlock fastDb fastHints 38048 36436 16 = true := by rfl
theorem verify36452 : validBlock fastDb fastHints 38048 36452 20 = true := by rfl
theorem verify36472 : validBlock fastDb fastHints 38048 36472 8 = true := by rfl
theorem verify36480 : validBlock fastDb fastHints 38048 36480 44 = true := by rfl
theorem verify36524 : validBlock fastDb fastHints 38048 36524 26 = true := by rfl
theorem verify36550 : validBlock fastDb fastHints 38048 36550 31 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
