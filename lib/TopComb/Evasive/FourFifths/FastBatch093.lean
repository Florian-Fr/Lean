module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21751 : validBlock fastDb fastHints 38048 21751 11 = true := by rfl
theorem verify21762 : validBlock fastDb fastHints 38048 21762 12 = true := by rfl
theorem verify21774 : validBlock fastDb fastHints 38048 21774 5 = true := by rfl
theorem verify21779 : validBlock fastDb fastHints 38048 21779 7 = true := by rfl
theorem verify21786 : validBlock fastDb fastHints 38048 21786 9 = true := by rfl
theorem verify21795 : validBlock fastDb fastHints 38048 21795 13 = true := by rfl
theorem verify21808 : validBlock fastDb fastHints 38048 21808 8 = true := by rfl
theorem verify21816 : validBlock fastDb fastHints 38048 21816 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
