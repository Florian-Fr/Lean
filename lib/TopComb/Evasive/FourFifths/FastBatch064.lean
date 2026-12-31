module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify3294 : validBlock fastDb fastHints 38048 3294 128 = true := by rfl
theorem verify3422 : validBlock fastDb fastHints 38048 3422 128 = true := by rfl
theorem verify3550 : validBlock fastDb fastHints 38048 3550 128 = true := by rfl
theorem verify3678 : validBlock fastDb fastHints 38048 3678 128 = true := by rfl
theorem verify3806 : validBlock fastDb fastHints 38048 3806 128 = true := by rfl
theorem verify3934 : validBlock fastDb fastHints 38048 3934 128 = true := by rfl
theorem verify4062 : validBlock fastDb fastHints 38048 4062 128 = true := by rfl
theorem verify4190 : validBlock fastDb fastHints 38048 4190 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
