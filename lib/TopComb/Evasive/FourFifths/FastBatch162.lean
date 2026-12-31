module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27838 : validBlock fastDb fastHints 38048 27838 7 = true := by rfl
theorem verify27845 : validBlock fastDb fastHints 38048 27845 17 = true := by rfl
theorem verify27862 : validBlock fastDb fastHints 38048 27862 17 = true := by rfl
theorem verify27879 : validBlock fastDb fastHints 38048 27879 19 = true := by rfl
theorem verify27898 : validBlock fastDb fastHints 38048 27898 11 = true := by rfl
theorem verify27909 : validBlock fastDb fastHints 38048 27909 8 = true := by rfl
theorem verify27917 : validBlock fastDb fastHints 38048 27917 14 = true := by rfl
theorem verify27931 : validBlock fastDb fastHints 38048 27931 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
