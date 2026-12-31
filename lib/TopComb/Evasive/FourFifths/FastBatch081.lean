module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify18704 : validBlock fastDb fastHints 38048 18704 128 = true := by rfl
theorem verify18832 : validBlock fastDb fastHints 38048 18832 128 = true := by rfl
theorem verify18960 : validBlock fastDb fastHints 38048 18960 128 = true := by rfl
theorem verify19088 : validBlock fastDb fastHints 38048 19088 128 = true := by rfl
theorem verify19216 : validBlock fastDb fastHints 38048 19216 128 = true := by rfl
theorem verify19344 : validBlock fastDb fastHints 38048 19344 128 = true := by rfl
theorem verify19472 : validBlock fastDb fastHints 38048 19472 128 = true := by rfl
theorem verify19600 : validBlock fastDb fastHints 38048 19600 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
