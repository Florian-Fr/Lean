module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify41477 : validBlock fastDb fastHints 38048 41477 128 = true := by rfl
theorem verify41605 : validBlock fastDb fastHints 38048 41605 70 = true := by rfl
theorem verify41675 : validBlock fastDb fastHints 38048 41675 29 = true := by rfl
theorem verify41704 : validBlock fastDb fastHints 38048 41704 5 = true := by rfl
theorem verify41709 : validBlock fastDb fastHints 38048 41709 9 = true := by rfl
theorem verify41718 : validBlock fastDb fastHints 38048 41718 7 = true := by rfl
theorem verify41725 : validBlock fastDb fastHints 38048 41725 17 = true := by rfl
theorem verify41742 : validBlock fastDb fastHints 38048 41742 19 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
