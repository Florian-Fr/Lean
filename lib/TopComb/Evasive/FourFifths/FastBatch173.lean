module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28777 : validBlock fastDb fastHints 38048 28777 13 = true := by rfl
theorem verify28790 : validBlock fastDb fastHints 38048 28790 6 = true := by rfl
theorem verify28796 : validBlock fastDb fastHints 38048 28796 11 = true := by rfl
theorem verify28807 : validBlock fastDb fastHints 38048 28807 11 = true := by rfl
theorem verify28818 : validBlock fastDb fastHints 38048 28818 11 = true := by rfl
theorem verify28829 : validBlock fastDb fastHints 38048 28829 8 = true := by rfl
theorem verify28837 : validBlock fastDb fastHints 38048 28837 8 = true := by rfl
theorem verify28845 : validBlock fastDb fastHints 38048 28845 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
