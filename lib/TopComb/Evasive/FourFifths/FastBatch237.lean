module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42841 : validBlock fastDb fastHints 38048 42841 10 = true := by rfl
theorem verify42851 : validBlock fastDb fastHints 38048 42851 13 = true := by rfl
theorem verify42864 : validBlock fastDb fastHints 38048 42864 10 = true := by rfl
theorem verify42874 : validBlock fastDb fastHints 38048 42874 26 = true := by rfl
theorem verify42900 : validBlock fastDb fastHints 38048 42900 21 = true := by rfl
theorem verify42921 : validBlock fastDb fastHints 38048 42921 12 = true := by rfl
theorem verify42933 : validBlock fastDb fastHints 38048 42933 12 = true := by rfl
theorem verify42945 : validBlock fastDb fastHints 38048 42945 23 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
