module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify17680 : validBlock fastDb fastHints 38048 17680 128 = true := by rfl
theorem verify17808 : validBlock fastDb fastHints 38048 17808 128 = true := by rfl
theorem verify17936 : validBlock fastDb fastHints 38048 17936 128 = true := by rfl
theorem verify18064 : validBlock fastDb fastHints 38048 18064 128 = true := by rfl
theorem verify18192 : validBlock fastDb fastHints 38048 18192 128 = true := by rfl
theorem verify18320 : validBlock fastDb fastHints 38048 18320 128 = true := by rfl
theorem verify18448 : validBlock fastDb fastHints 38048 18448 128 = true := by rfl
theorem verify18576 : validBlock fastDb fastHints 38048 18576 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
