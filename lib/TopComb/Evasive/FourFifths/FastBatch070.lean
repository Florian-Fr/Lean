module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify9438 : validBlock fastDb fastHints 38048 9438 128 = true := by rfl
theorem verify9566 : validBlock fastDb fastHints 38048 9566 128 = true := by rfl
theorem verify9694 : validBlock fastDb fastHints 38048 9694 128 = true := by rfl
theorem verify9822 : validBlock fastDb fastHints 38048 9822 128 = true := by rfl
theorem verify9950 : validBlock fastDb fastHints 38048 9950 128 = true := by rfl
theorem verify10078 : validBlock fastDb fastHints 38048 10078 128 = true := by rfl
theorem verify10206 : validBlock fastDb fastHints 38048 10206 128 = true := by rfl
theorem verify10334 : validBlock fastDb fastHints 38048 10334 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
