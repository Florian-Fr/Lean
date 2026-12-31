module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1669 : validBlock fastDb fastHints 38048 1669 5 = true := by rfl
theorem verify1674 : validBlock fastDb fastHints 38048 1674 3 = true := by rfl
theorem verify1677 : validBlock fastDb fastHints 38048 1677 9 = true := by rfl
theorem verify1686 : validBlock fastDb fastHints 38048 1686 7 = true := by rfl
theorem verify1693 : validBlock fastDb fastHints 38048 1693 3 = true := by rfl
theorem verify1696 : validBlock fastDb fastHints 38048 1696 20 = true := by rfl
theorem verify1716 : validBlock fastDb fastHints 38048 1716 4 = true := by rfl
theorem verify1720 : validBlock fastDb fastHints 38048 1720 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
