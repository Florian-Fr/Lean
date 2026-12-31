module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2695 : validBlock fastDb fastHints 38048 2695 6 = true := by rfl
theorem verify2701 : validBlock fastDb fastHints 38048 2701 4 = true := by rfl
theorem verify2705 : validBlock fastDb fastHints 38048 2705 1 = true := by rfl
theorem verify2706 : validBlock fastDb fastHints 38048 2706 3 = true := by rfl
theorem verify2709 : validBlock fastDb fastHints 38048 2709 2 = true := by rfl
theorem verify2711 : validBlock fastDb fastHints 38048 2711 5 = true := by rfl
theorem verify2716 : validBlock fastDb fastHints 38048 2716 7 = true := by rfl
theorem verify2723 : validBlock fastDb fastHints 38048 2723 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
