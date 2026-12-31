module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify35472 : validBlock fastDb fastHints 38048 35472 28 = true := by rfl
theorem verify35500 : validBlock fastDb fastHints 38048 35500 22 = true := by rfl
theorem verify35522 : validBlock fastDb fastHints 38048 35522 21 = true := by rfl
theorem verify35543 : validBlock fastDb fastHints 38048 35543 15 = true := by rfl
theorem verify35558 : validBlock fastDb fastHints 38048 35558 23 = true := by rfl
theorem verify35581 : validBlock fastDb fastHints 38048 35581 63 = true := by rfl
theorem verify35644 : validBlock fastDb fastHints 38048 35644 47 = true := by rfl
theorem verify35691 : validBlock fastDb fastHints 38048 35691 20 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
