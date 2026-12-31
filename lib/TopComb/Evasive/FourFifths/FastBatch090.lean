module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21537 : validBlock fastDb fastHints 38048 21537 8 = true := by rfl
theorem verify21545 : validBlock fastDb fastHints 38048 21545 5 = true := by rfl
theorem verify21550 : validBlock fastDb fastHints 38048 21550 6 = true := by rfl
theorem verify21556 : validBlock fastDb fastHints 38048 21556 10 = true := by rfl
theorem verify21566 : validBlock fastDb fastHints 38048 21566 14 = true := by rfl
theorem verify21580 : validBlock fastDb fastHints 38048 21580 10 = true := by rfl
theorem verify21590 : validBlock fastDb fastHints 38048 21590 29 = true := by rfl
theorem verify21619 : validBlock fastDb fastHints 38048 21619 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
