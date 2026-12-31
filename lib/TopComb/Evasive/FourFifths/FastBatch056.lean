module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2649 : validBlock fastDb fastHints 38048 2649 3 = true := by rfl
theorem verify2652 : validBlock fastDb fastHints 38048 2652 2 = true := by rfl
theorem verify2654 : validBlock fastDb fastHints 38048 2654 5 = true := by rfl
theorem verify2659 : validBlock fastDb fastHints 38048 2659 11 = true := by rfl
theorem verify2670 : validBlock fastDb fastHints 38048 2670 8 = true := by rfl
theorem verify2678 : validBlock fastDb fastHints 38048 2678 9 = true := by rfl
theorem verify2687 : validBlock fastDb fastHints 38048 2687 5 = true := by rfl
theorem verify2692 : validBlock fastDb fastHints 38048 2692 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
