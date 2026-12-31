module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify15936 : validBlock fastDb fastHints 38048 15936 29 = true := by rfl
theorem verify15965 : validBlock fastDb fastHints 38048 15965 21 = true := by rfl
theorem verify15986 : validBlock fastDb fastHints 38048 15986 11 = true := by rfl
theorem verify15997 : validBlock fastDb fastHints 38048 15997 27 = true := by rfl
theorem verify16024 : validBlock fastDb fastHints 38048 16024 19 = true := by rfl
theorem verify16043 : validBlock fastDb fastHints 38048 16043 20 = true := by rfl
theorem verify16063 : validBlock fastDb fastHints 38048 16063 11 = true := by rfl
theorem verify16074 : validBlock fastDb fastHints 38048 16074 21 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
