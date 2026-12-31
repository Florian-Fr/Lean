module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27460 : validBlock fastDb fastHints 38048 27460 14 = true := by rfl
theorem verify27474 : validBlock fastDb fastHints 38048 27474 8 = true := by rfl
theorem verify27482 : validBlock fastDb fastHints 38048 27482 14 = true := by rfl
theorem verify27496 : validBlock fastDb fastHints 38048 27496 12 = true := by rfl
theorem verify27508 : validBlock fastDb fastHints 38048 27508 12 = true := by rfl
theorem verify27520 : validBlock fastDb fastHints 38048 27520 14 = true := by rfl
theorem verify27534 : validBlock fastDb fastHints 38048 27534 13 = true := by rfl
theorem verify27547 : validBlock fastDb fastHints 38048 27547 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
