module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1644 : validBlock fastDb fastHints 38048 1644 2 = true := by rfl
theorem verify1646 : validBlock fastDb fastHints 38048 1646 2 = true := by rfl
theorem verify1648 : validBlock fastDb fastHints 38048 1648 3 = true := by rfl
theorem verify1651 : validBlock fastDb fastHints 38048 1651 3 = true := by rfl
theorem verify1654 : validBlock fastDb fastHints 38048 1654 2 = true := by rfl
theorem verify1656 : validBlock fastDb fastHints 38048 1656 7 = true := by rfl
theorem verify1663 : validBlock fastDb fastHints 38048 1663 2 = true := by rfl
theorem verify1665 : validBlock fastDb fastHints 38048 1665 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
