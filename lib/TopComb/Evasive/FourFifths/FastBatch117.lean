module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23660 : validBlock fastDb fastHints 38048 23660 7 = true := by rfl
theorem verify23667 : validBlock fastDb fastHints 38048 23667 5 = true := by rfl
theorem verify23672 : validBlock fastDb fastHints 38048 23672 11 = true := by rfl
theorem verify23683 : validBlock fastDb fastHints 38048 23683 9 = true := by rfl
theorem verify23692 : validBlock fastDb fastHints 38048 23692 9 = true := by rfl
theorem verify23701 : validBlock fastDb fastHints 38048 23701 11 = true := by rfl
theorem verify23712 : validBlock fastDb fastHints 38048 23712 8 = true := by rfl
theorem verify23720 : validBlock fastDb fastHints 38048 23720 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
