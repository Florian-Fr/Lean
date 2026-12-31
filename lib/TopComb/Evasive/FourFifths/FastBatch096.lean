module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21999 : validBlock fastDb fastHints 38048 21999 6 = true := by rfl
theorem verify22005 : validBlock fastDb fastHints 38048 22005 7 = true := by rfl
theorem verify22012 : validBlock fastDb fastHints 38048 22012 12 = true := by rfl
theorem verify22024 : validBlock fastDb fastHints 38048 22024 6 = true := by rfl
theorem verify22030 : validBlock fastDb fastHints 38048 22030 19 = true := by rfl
theorem verify22049 : validBlock fastDb fastHints 38048 22049 11 = true := by rfl
theorem verify22060 : validBlock fastDb fastHints 38048 22060 10 = true := by rfl
theorem verify22070 : validBlock fastDb fastHints 38048 22070 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
