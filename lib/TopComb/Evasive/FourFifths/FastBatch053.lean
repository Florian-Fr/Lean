module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2543 : validBlock fastDb fastHints 38048 2543 3 = true := by rfl
theorem verify2546 : validBlock fastDb fastHints 38048 2546 4 = true := by rfl
theorem verify2550 : validBlock fastDb fastHints 38048 2550 5 = true := by rfl
theorem verify2555 : validBlock fastDb fastHints 38048 2555 2 = true := by rfl
theorem verify2557 : validBlock fastDb fastHints 38048 2557 4 = true := by rfl
theorem verify2561 : validBlock fastDb fastHints 38048 2561 6 = true := by rfl
theorem verify2567 : validBlock fastDb fastHints 38048 2567 2 = true := by rfl
theorem verify2569 : validBlock fastDb fastHints 38048 2569 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
