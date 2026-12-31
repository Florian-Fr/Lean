module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46709 : validBlock fastDb fastHints 38048 46709 15 = true := by rfl
theorem verify46724 : validBlock fastDb fastHints 38048 46724 17 = true := by rfl
theorem verify46741 : validBlock fastDb fastHints 38048 46741 18 = true := by rfl
theorem verify46759 : validBlock fastDb fastHints 38048 46759 13 = true := by rfl
theorem verify46772 : validBlock fastDb fastHints 38048 46772 13 = true := by rfl
theorem verify46785 : validBlock fastDb fastHints 38048 46785 11 = true := by rfl
theorem verify46796 : validBlock fastDb fastHints 38048 46796 13 = true := by rfl
theorem verify46809 : validBlock fastDb fastHints 38048 46809 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
