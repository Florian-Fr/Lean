module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40883 : validBlock fastDb fastHints 38048 40883 10 = true := by rfl
theorem verify40893 : validBlock fastDb fastHints 38048 40893 11 = true := by rfl
theorem verify40904 : validBlock fastDb fastHints 38048 40904 32 = true := by rfl
theorem verify40936 : validBlock fastDb fastHints 38048 40936 39 = true := by rfl
theorem verify40975 : validBlock fastDb fastHints 38048 40975 33 = true := by rfl
theorem verify41008 : validBlock fastDb fastHints 38048 41008 11 = true := by rfl
theorem verify41019 : validBlock fastDb fastHints 38048 41019 16 = true := by rfl
theorem verify41035 : validBlock fastDb fastHints 38048 41035 16 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
