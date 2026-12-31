module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25222 : validBlock fastDb fastHints 38048 25222 16 = true := by rfl
theorem verify25238 : validBlock fastDb fastHints 38048 25238 13 = true := by rfl
theorem verify25251 : validBlock fastDb fastHints 38048 25251 11 = true := by rfl
theorem verify25262 : validBlock fastDb fastHints 38048 25262 15 = true := by rfl
theorem verify25277 : validBlock fastDb fastHints 38048 25277 15 = true := by rfl
theorem verify25292 : validBlock fastDb fastHints 38048 25292 17 = true := by rfl
theorem verify25309 : validBlock fastDb fastHints 38048 25309 16 = true := by rfl
theorem verify25325 : validBlock fastDb fastHints 38048 25325 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
