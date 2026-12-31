module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2767 : validBlock fastDb fastHints 38048 2767 2 = true := by rfl
theorem verify2769 : validBlock fastDb fastHints 38048 2769 4 = true := by rfl
theorem verify2773 : validBlock fastDb fastHints 38048 2773 7 = true := by rfl
theorem verify2780 : validBlock fastDb fastHints 38048 2780 8 = true := by rfl
theorem verify2788 : validBlock fastDb fastHints 38048 2788 6 = true := by rfl
theorem verify2794 : validBlock fastDb fastHints 38048 2794 3 = true := by rfl
theorem verify2797 : validBlock fastDb fastHints 38048 2797 3 = true := by rfl
theorem verify2800 : validBlock fastDb fastHints 38048 2800 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
