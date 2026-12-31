module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42687 : validBlock fastDb fastHints 38048 42687 18 = true := by rfl
theorem verify42705 : validBlock fastDb fastHints 38048 42705 27 = true := by rfl
theorem verify42732 : validBlock fastDb fastHints 38048 42732 18 = true := by rfl
theorem verify42750 : validBlock fastDb fastHints 38048 42750 15 = true := by rfl
theorem verify42765 : validBlock fastDb fastHints 38048 42765 13 = true := by rfl
theorem verify42778 : validBlock fastDb fastHints 38048 42778 19 = true := by rfl
theorem verify42797 : validBlock fastDb fastHints 38048 42797 14 = true := by rfl
theorem verify42811 : validBlock fastDb fastHints 38048 42811 30 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
