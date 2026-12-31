module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1567 : validBlock fastDb fastHints 38048 1567 3 = true := by rfl
theorem verify1570 : validBlock fastDb fastHints 38048 1570 3 = true := by rfl
theorem verify1573 : validBlock fastDb fastHints 38048 1573 7 = true := by rfl
theorem verify1580 : validBlock fastDb fastHints 38048 1580 12 = true := by rfl
theorem verify1592 : validBlock fastDb fastHints 38048 1592 9 = true := by rfl
theorem verify1601 : validBlock fastDb fastHints 38048 1601 3 = true := by rfl
theorem verify1604 : validBlock fastDb fastHints 38048 1604 5 = true := by rfl
theorem verify1609 : validBlock fastDb fastHints 38048 1609 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
