module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44015 : validBlock fastDb fastHints 38048 44015 7 = true := by rfl
theorem verify44022 : validBlock fastDb fastHints 38048 44022 9 = true := by rfl
theorem verify44031 : validBlock fastDb fastHints 38048 44031 10 = true := by rfl
theorem verify44041 : validBlock fastDb fastHints 38048 44041 8 = true := by rfl
theorem verify44049 : validBlock fastDb fastHints 38048 44049 8 = true := by rfl
theorem verify44057 : validBlock fastDb fastHints 38048 44057 8 = true := by rfl
theorem verify44065 : validBlock fastDb fastHints 38048 44065 7 = true := by rfl
theorem verify44072 : validBlock fastDb fastHints 38048 44072 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
