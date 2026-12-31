module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23735 : validBlock fastDb fastHints 38048 23735 9 = true := by rfl
theorem verify23744 : validBlock fastDb fastHints 38048 23744 6 = true := by rfl
theorem verify23750 : validBlock fastDb fastHints 38048 23750 8 = true := by rfl
theorem verify23758 : validBlock fastDb fastHints 38048 23758 7 = true := by rfl
theorem verify23765 : validBlock fastDb fastHints 38048 23765 8 = true := by rfl
theorem verify23773 : validBlock fastDb fastHints 38048 23773 4 = true := by rfl
theorem verify23777 : validBlock fastDb fastHints 38048 23777 5 = true := by rfl
theorem verify23782 : validBlock fastDb fastHints 38048 23782 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
