module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46822 : validBlock fastDb fastHints 38048 46822 9 = true := by rfl
theorem verify46831 : validBlock fastDb fastHints 38048 46831 16 = true := by rfl
theorem verify46847 : validBlock fastDb fastHints 38048 46847 12 = true := by rfl
theorem verify46859 : validBlock fastDb fastHints 38048 46859 12 = true := by rfl
theorem verify46871 : validBlock fastDb fastHints 38048 46871 13 = true := by rfl
theorem verify46884 : validBlock fastDb fastHints 38048 46884 13 = true := by rfl
theorem verify46897 : validBlock fastDb fastHints 38048 46897 14 = true := by rfl
theorem verify46911 : validBlock fastDb fastHints 38048 46911 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
