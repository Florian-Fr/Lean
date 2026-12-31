module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify32838 : validBlock fastDb fastHints 38048 32838 9 = true := by rfl
theorem verify32847 : validBlock fastDb fastHints 38048 32847 9 = true := by rfl
theorem verify32856 : validBlock fastDb fastHints 38048 32856 8 = true := by rfl
theorem verify32864 : validBlock fastDb fastHints 38048 32864 5 = true := by rfl
theorem verify32869 : validBlock fastDb fastHints 38048 32869 10 = true := by rfl
theorem verify32879 : validBlock fastDb fastHints 38048 32879 24 = true := by rfl
theorem verify32903 : validBlock fastDb fastHints 38048 32903 16 = true := by rfl
theorem verify32919 : validBlock fastDb fastHints 38048 32919 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
