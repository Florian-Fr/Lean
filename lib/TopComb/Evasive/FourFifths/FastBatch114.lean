module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23164 : validBlock fastDb fastHints 38048 23164 11 = true := by rfl
theorem verify23175 : validBlock fastDb fastHints 38048 23175 12 = true := by rfl
theorem verify23187 : validBlock fastDb fastHints 38048 23187 6 = true := by rfl
theorem verify23193 : validBlock fastDb fastHints 38048 23193 12 = true := by rfl
theorem verify23205 : validBlock fastDb fastHints 38048 23205 5 = true := by rfl
theorem verify23210 : validBlock fastDb fastHints 38048 23210 4 = true := by rfl
theorem verify23214 : validBlock fastDb fastHints 38048 23214 5 = true := by rfl
theorem verify23219 : validBlock fastDb fastHints 38048 23219 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
