module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify652 : validBlock fastDb fastHints 38048 652 42 = true := by rfl
theorem verify694 : validBlock fastDb fastHints 38048 694 45 = true := by rfl
theorem verify739 : validBlock fastDb fastHints 38048 739 20 = true := by rfl
theorem verify759 : validBlock fastDb fastHints 38048 759 11 = true := by rfl
theorem verify770 : validBlock fastDb fastHints 38048 770 16 = true := by rfl
theorem verify786 : validBlock fastDb fastHints 38048 786 105 = true := by rfl
theorem verify891 : validBlock fastDb fastHints 38048 891 28 = true := by rfl
theorem verify919 : validBlock fastDb fastHints 38048 919 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
