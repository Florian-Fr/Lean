module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21627 : validBlock fastDb fastHints 38048 21627 7 = true := by rfl
theorem verify21634 : validBlock fastDb fastHints 38048 21634 7 = true := by rfl
theorem verify21641 : validBlock fastDb fastHints 38048 21641 8 = true := by rfl
theorem verify21649 : validBlock fastDb fastHints 38048 21649 12 = true := by rfl
theorem verify21661 : validBlock fastDb fastHints 38048 21661 8 = true := by rfl
theorem verify21669 : validBlock fastDb fastHints 38048 21669 7 = true := by rfl
theorem verify21676 : validBlock fastDb fastHints 38048 21676 6 = true := by rfl
theorem verify21682 : validBlock fastDb fastHints 38048 21682 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
