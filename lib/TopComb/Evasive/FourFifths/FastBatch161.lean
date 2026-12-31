module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27719 : validBlock fastDb fastHints 38048 27719 8 = true := by rfl
theorem verify27727 : validBlock fastDb fastHints 38048 27727 11 = true := by rfl
theorem verify27738 : validBlock fastDb fastHints 38048 27738 11 = true := by rfl
theorem verify27749 : validBlock fastDb fastHints 38048 27749 9 = true := by rfl
theorem verify27758 : validBlock fastDb fastHints 38048 27758 22 = true := by rfl
theorem verify27780 : validBlock fastDb fastHints 38048 27780 13 = true := by rfl
theorem verify27793 : validBlock fastDb fastHints 38048 27793 34 = true := by rfl
theorem verify27827 : validBlock fastDb fastHints 38048 27827 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
