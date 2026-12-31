module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22403 : validBlock fastDb fastHints 38048 22403 7 = true := by rfl
theorem verify22410 : validBlock fastDb fastHints 38048 22410 6 = true := by rfl
theorem verify22416 : validBlock fastDb fastHints 38048 22416 8 = true := by rfl
theorem verify22424 : validBlock fastDb fastHints 38048 22424 7 = true := by rfl
theorem verify22431 : validBlock fastDb fastHints 38048 22431 11 = true := by rfl
theorem verify22442 : validBlock fastDb fastHints 38048 22442 9 = true := by rfl
theorem verify22451 : validBlock fastDb fastHints 38048 22451 10 = true := by rfl
theorem verify22461 : validBlock fastDb fastHints 38048 22461 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
