module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1535 : validBlock fastDb fastHints 38048 1535 5 = true := by rfl
theorem verify1540 : validBlock fastDb fastHints 38048 1540 3 = true := by rfl
theorem verify1543 : validBlock fastDb fastHints 38048 1543 2 = true := by rfl
theorem verify1545 : validBlock fastDb fastHints 38048 1545 3 = true := by rfl
theorem verify1548 : validBlock fastDb fastHints 38048 1548 4 = true := by rfl
theorem verify1552 : validBlock fastDb fastHints 38048 1552 10 = true := by rfl
theorem verify1562 : validBlock fastDb fastHints 38048 1562 2 = true := by rfl
theorem verify1564 : validBlock fastDb fastHints 38048 1564 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
