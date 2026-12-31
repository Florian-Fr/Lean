module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26753 : validBlock fastDb fastHints 38048 26753 26 = true := by rfl
theorem verify26779 : validBlock fastDb fastHints 38048 26779 6 = true := by rfl
theorem verify26785 : validBlock fastDb fastHints 38048 26785 12 = true := by rfl
theorem verify26797 : validBlock fastDb fastHints 38048 26797 15 = true := by rfl
theorem verify26812 : validBlock fastDb fastHints 38048 26812 12 = true := by rfl
theorem verify26824 : validBlock fastDb fastHints 38048 26824 11 = true := by rfl
theorem verify26835 : validBlock fastDb fastHints 38048 26835 10 = true := by rfl
theorem verify26845 : validBlock fastDb fastHints 38048 26845 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
