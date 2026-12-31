module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify32763 : validBlock fastDb fastHints 38048 32763 11 = true := by rfl
theorem verify32774 : validBlock fastDb fastHints 38048 32774 8 = true := by rfl
theorem verify32782 : validBlock fastDb fastHints 38048 32782 14 = true := by rfl
theorem verify32796 : validBlock fastDb fastHints 38048 32796 6 = true := by rfl
theorem verify32802 : validBlock fastDb fastHints 38048 32802 8 = true := by rfl
theorem verify32810 : validBlock fastDb fastHints 38048 32810 8 = true := by rfl
theorem verify32818 : validBlock fastDb fastHints 38048 32818 10 = true := by rfl
theorem verify32828 : validBlock fastDb fastHints 38048 32828 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
