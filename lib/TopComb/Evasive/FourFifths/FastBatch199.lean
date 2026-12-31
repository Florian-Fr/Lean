module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify36909 : validBlock fastDb fastHints 38048 36909 14 = true := by rfl
theorem verify36923 : validBlock fastDb fastHints 38048 36923 13 = true := by rfl
theorem verify36936 : validBlock fastDb fastHints 38048 36936 22 = true := by rfl
theorem verify36958 : validBlock fastDb fastHints 38048 36958 12 = true := by rfl
theorem verify36970 : validBlock fastDb fastHints 38048 36970 16 = true := by rfl
theorem verify36986 : validBlock fastDb fastHints 38048 36986 10 = true := by rfl
theorem verify36996 : validBlock fastDb fastHints 38048 36996 11 = true := by rfl
theorem verify37007 : validBlock fastDb fastHints 38048 37007 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
