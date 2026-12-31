module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28690 : validBlock fastDb fastHints 38048 28690 13 = true := by rfl
theorem verify28703 : validBlock fastDb fastHints 38048 28703 14 = true := by rfl
theorem verify28717 : validBlock fastDb fastHints 38048 28717 8 = true := by rfl
theorem verify28725 : validBlock fastDb fastHints 38048 28725 8 = true := by rfl
theorem verify28733 : validBlock fastDb fastHints 38048 28733 12 = true := by rfl
theorem verify28745 : validBlock fastDb fastHints 38048 28745 11 = true := by rfl
theorem verify28756 : validBlock fastDb fastHints 38048 28756 10 = true := by rfl
theorem verify28766 : validBlock fastDb fastHints 38048 28766 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
