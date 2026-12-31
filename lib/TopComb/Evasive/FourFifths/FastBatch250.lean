module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44499 : validBlock fastDb fastHints 38048 44499 10 = true := by rfl
theorem verify44509 : validBlock fastDb fastHints 38048 44509 13 = true := by rfl
theorem verify44522 : validBlock fastDb fastHints 38048 44522 17 = true := by rfl
theorem verify44539 : validBlock fastDb fastHints 38048 44539 14 = true := by rfl
theorem verify44553 : validBlock fastDb fastHints 38048 44553 17 = true := by rfl
theorem verify44570 : validBlock fastDb fastHints 38048 44570 12 = true := by rfl
theorem verify44582 : validBlock fastDb fastHints 38048 44582 13 = true := by rfl
theorem verify44595 : validBlock fastDb fastHints 38048 44595 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
