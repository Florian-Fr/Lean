module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify47591 : validBlock fastDb fastHints 38048 47591 22 = true := by rfl
theorem verify47613 : validBlock fastDb fastHints 38048 47613 19 = true := by rfl
theorem verify47632 : validBlock fastDb fastHints 38048 47632 20 = true := by rfl
theorem verify47652 : validBlock fastDb fastHints 38048 47652 13 = true := by rfl
theorem verify47665 : validBlock fastDb fastHints 38048 47665 128 = true := by rfl
theorem verify47793 : validBlock fastDb fastHints 38048 47793 128 = true := by rfl
theorem verify47921 : validBlock fastDb fastHints 38048 47921 128 = true := by rfl
theorem verify48049 : validBlock fastDb fastHints 38048 48049 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
