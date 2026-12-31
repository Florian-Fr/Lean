module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2575 : validBlock fastDb fastHints 38048 2575 3 = true := by rfl
theorem verify2578 : validBlock fastDb fastHints 38048 2578 3 = true := by rfl
theorem verify2581 : validBlock fastDb fastHints 38048 2581 3 = true := by rfl
theorem verify2584 : validBlock fastDb fastHints 38048 2584 5 = true := by rfl
theorem verify2589 : validBlock fastDb fastHints 38048 2589 1 = true := by rfl
theorem verify2590 : validBlock fastDb fastHints 38048 2590 4 = true := by rfl
theorem verify2594 : validBlock fastDb fastHints 38048 2594 23 = true := by rfl
theorem verify2617 : validBlock fastDb fastHints 38048 2617 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
