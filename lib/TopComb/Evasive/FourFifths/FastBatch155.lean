module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27108 : validBlock fastDb fastHints 38048 27108 9 = true := by rfl
theorem verify27117 : validBlock fastDb fastHints 38048 27117 13 = true := by rfl
theorem verify27130 : validBlock fastDb fastHints 38048 27130 14 = true := by rfl
theorem verify27144 : validBlock fastDb fastHints 38048 27144 14 = true := by rfl
theorem verify27158 : validBlock fastDb fastHints 38048 27158 10 = true := by rfl
theorem verify27168 : validBlock fastDb fastHints 38048 27168 13 = true := by rfl
theorem verify27181 : validBlock fastDb fastHints 38048 27181 9 = true := by rfl
theorem verify27190 : validBlock fastDb fastHints 38048 27190 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
