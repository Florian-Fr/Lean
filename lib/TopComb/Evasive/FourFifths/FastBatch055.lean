module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2623 : validBlock fastDb fastHints 38048 2623 9 = true := by rfl
theorem verify2632 : validBlock fastDb fastHints 38048 2632 4 = true := by rfl
theorem verify2636 : validBlock fastDb fastHints 38048 2636 3 = true := by rfl
theorem verify2639 : validBlock fastDb fastHints 38048 2639 3 = true := by rfl
theorem verify2642 : validBlock fastDb fastHints 38048 2642 2 = true := by rfl
theorem verify2644 : validBlock fastDb fastHints 38048 2644 1 = true := by rfl
theorem verify2645 : validBlock fastDb fastHints 38048 2645 2 = true := by rfl
theorem verify2647 : validBlock fastDb fastHints 38048 2647 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
