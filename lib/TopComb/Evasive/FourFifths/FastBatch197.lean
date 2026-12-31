module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify36581 : validBlock fastDb fastHints 38048 36581 32 = true := by rfl
theorem verify36613 : validBlock fastDb fastHints 38048 36613 19 = true := by rfl
theorem verify36632 : validBlock fastDb fastHints 38048 36632 17 = true := by rfl
theorem verify36649 : validBlock fastDb fastHints 38048 36649 14 = true := by rfl
theorem verify36663 : validBlock fastDb fastHints 38048 36663 59 = true := by rfl
theorem verify36722 : validBlock fastDb fastHints 38048 36722 29 = true := by rfl
theorem verify36751 : validBlock fastDb fastHints 38048 36751 22 = true := by rfl
theorem verify36773 : validBlock fastDb fastHints 38048 36773 33 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
