module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40177 : validBlock fastDb fastHints 38048 40177 42 = true := by rfl
theorem verify40219 : validBlock fastDb fastHints 38048 40219 21 = true := by rfl
theorem verify40240 : validBlock fastDb fastHints 38048 40240 27 = true := by rfl
theorem verify40267 : validBlock fastDb fastHints 38048 40267 30 = true := by rfl
theorem verify40297 : validBlock fastDb fastHints 38048 40297 24 = true := by rfl
theorem verify40321 : validBlock fastDb fastHints 38048 40321 14 = true := by rfl
theorem verify40335 : validBlock fastDb fastHints 38048 40335 22 = true := by rfl
theorem verify40357 : validBlock fastDb fastHints 38048 40357 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
