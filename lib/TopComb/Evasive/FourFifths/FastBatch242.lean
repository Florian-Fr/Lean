module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify43638 : validBlock fastDb fastHints 38048 43638 23 = true := by rfl
theorem verify43661 : validBlock fastDb fastHints 38048 43661 31 = true := by rfl
theorem verify43692 : validBlock fastDb fastHints 38048 43692 16 = true := by rfl
theorem verify43708 : validBlock fastDb fastHints 38048 43708 13 = true := by rfl
theorem verify43721 : validBlock fastDb fastHints 38048 43721 20 = true := by rfl
theorem verify43741 : validBlock fastDb fastHints 38048 43741 18 = true := by rfl
theorem verify43759 : validBlock fastDb fastHints 38048 43759 24 = true := by rfl
theorem verify43783 : validBlock fastDb fastHints 38048 43783 26 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
