module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2820 : validBlock fastDb fastHints 38048 2820 5 = true := by rfl
theorem verify2825 : validBlock fastDb fastHints 38048 2825 5 = true := by rfl
theorem verify2830 : validBlock fastDb fastHints 38048 2830 8 = true := by rfl
theorem verify2838 : validBlock fastDb fastHints 38048 2838 5 = true := by rfl
theorem verify2843 : validBlock fastDb fastHints 38048 2843 28 = true := by rfl
theorem verify2871 : validBlock fastDb fastHints 38048 2871 69 = true := by rfl
theorem verify2940 : validBlock fastDb fastHints 38048 2940 16 = true := by rfl
theorem verify2956 : validBlock fastDb fastHints 38048 2956 68 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
