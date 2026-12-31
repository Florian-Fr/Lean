module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify39669 : validBlock fastDb fastHints 38048 39669 12 = true := by rfl
theorem verify39681 : validBlock fastDb fastHints 38048 39681 15 = true := by rfl
theorem verify39696 : validBlock fastDb fastHints 38048 39696 17 = true := by rfl
theorem verify39713 : validBlock fastDb fastHints 38048 39713 13 = true := by rfl
theorem verify39726 : validBlock fastDb fastHints 38048 39726 17 = true := by rfl
theorem verify39743 : validBlock fastDb fastHints 38048 39743 7 = true := by rfl
theorem verify39750 : validBlock fastDb fastHints 38048 39750 12 = true := by rfl
theorem verify39762 : validBlock fastDb fastHints 38048 39762 21 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
