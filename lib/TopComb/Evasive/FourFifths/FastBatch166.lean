module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28209 : validBlock fastDb fastHints 38048 28209 6 = true := by rfl
theorem verify28215 : validBlock fastDb fastHints 38048 28215 6 = true := by rfl
theorem verify28221 : validBlock fastDb fastHints 38048 28221 8 = true := by rfl
theorem verify28229 : validBlock fastDb fastHints 38048 28229 11 = true := by rfl
theorem verify28240 : validBlock fastDb fastHints 38048 28240 6 = true := by rfl
theorem verify28246 : validBlock fastDb fastHints 38048 28246 19 = true := by rfl
theorem verify28265 : validBlock fastDb fastHints 38048 28265 10 = true := by rfl
theorem verify28275 : validBlock fastDb fastHints 38048 28275 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
