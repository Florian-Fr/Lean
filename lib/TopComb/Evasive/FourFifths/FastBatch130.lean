module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24644 : validBlock fastDb fastHints 38048 24644 5 = true := by rfl
theorem verify24649 : validBlock fastDb fastHints 38048 24649 6 = true := by rfl
theorem verify24655 : validBlock fastDb fastHints 38048 24655 8 = true := by rfl
theorem verify24663 : validBlock fastDb fastHints 38048 24663 27 = true := by rfl
theorem verify24690 : validBlock fastDb fastHints 38048 24690 20 = true := by rfl
theorem verify24710 : validBlock fastDb fastHints 38048 24710 16 = true := by rfl
theorem verify24726 : validBlock fastDb fastHints 38048 24726 16 = true := by rfl
theorem verify24742 : validBlock fastDb fastHints 38048 24742 17 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
