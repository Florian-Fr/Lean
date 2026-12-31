module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23917 : validBlock fastDb fastHints 38048 23917 9 = true := by rfl
theorem verify23926 : validBlock fastDb fastHints 38048 23926 5 = true := by rfl
theorem verify23931 : validBlock fastDb fastHints 38048 23931 6 = true := by rfl
theorem verify23937 : validBlock fastDb fastHints 38048 23937 6 = true := by rfl
theorem verify23943 : validBlock fastDb fastHints 38048 23943 4 = true := by rfl
theorem verify23947 : validBlock fastDb fastHints 38048 23947 8 = true := by rfl
theorem verify23955 : validBlock fastDb fastHints 38048 23955 7 = true := by rfl
theorem verify23962 : validBlock fastDb fastHints 38048 23962 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
