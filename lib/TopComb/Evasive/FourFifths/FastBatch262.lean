module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46301 : validBlock fastDb fastHints 38048 46301 13 = true := by rfl
theorem verify46314 : validBlock fastDb fastHints 38048 46314 12 = true := by rfl
theorem verify46326 : validBlock fastDb fastHints 38048 46326 17 = true := by rfl
theorem verify46343 : validBlock fastDb fastHints 38048 46343 16 = true := by rfl
theorem verify46359 : validBlock fastDb fastHints 38048 46359 28 = true := by rfl
theorem verify46387 : validBlock fastDb fastHints 38048 46387 34 = true := by rfl
theorem verify46421 : validBlock fastDb fastHints 38048 46421 12 = true := by rfl
theorem verify46433 : validBlock fastDb fastHints 38048 46433 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
