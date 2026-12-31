module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2802 : validBlock fastDb fastHints 38048 2802 1 = true := by rfl
theorem verify2803 : validBlock fastDb fastHints 38048 2803 1 = true := by rfl
theorem verify2804 : validBlock fastDb fastHints 38048 2804 3 = true := by rfl
theorem verify2807 : validBlock fastDb fastHints 38048 2807 3 = true := by rfl
theorem verify2810 : validBlock fastDb fastHints 38048 2810 2 = true := by rfl
theorem verify2812 : validBlock fastDb fastHints 38048 2812 2 = true := by rfl
theorem verify2814 : validBlock fastDb fastHints 38048 2814 2 = true := by rfl
theorem verify2816 : validBlock fastDb fastHints 38048 2816 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
