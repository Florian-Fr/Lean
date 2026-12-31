module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1616 : validBlock fastDb fastHints 38048 1616 4 = true := by rfl
theorem verify1620 : validBlock fastDb fastHints 38048 1620 5 = true := by rfl
theorem verify1625 : validBlock fastDb fastHints 38048 1625 2 = true := by rfl
theorem verify1627 : validBlock fastDb fastHints 38048 1627 2 = true := by rfl
theorem verify1629 : validBlock fastDb fastHints 38048 1629 2 = true := by rfl
theorem verify1631 : validBlock fastDb fastHints 38048 1631 3 = true := by rfl
theorem verify1634 : validBlock fastDb fastHints 38048 1634 4 = true := by rfl
theorem verify1638 : validBlock fastDb fastHints 38048 1638 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
