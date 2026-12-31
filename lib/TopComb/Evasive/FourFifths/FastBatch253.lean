module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44867 : validBlock fastDb fastHints 38048 44867 18 = true := by rfl
theorem verify44885 : validBlock fastDb fastHints 38048 44885 19 = true := by rfl
theorem verify44904 : validBlock fastDb fastHints 38048 44904 17 = true := by rfl
theorem verify44921 : validBlock fastDb fastHints 38048 44921 11 = true := by rfl
theorem verify44932 : validBlock fastDb fastHints 38048 44932 9 = true := by rfl
theorem verify44941 : validBlock fastDb fastHints 38048 44941 8 = true := by rfl
theorem verify44949 : validBlock fastDb fastHints 38048 44949 21 = true := by rfl
theorem verify44970 : validBlock fastDb fastHints 38048 44970 18 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
