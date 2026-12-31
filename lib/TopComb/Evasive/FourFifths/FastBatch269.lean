module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify47149 : validBlock fastDb fastHints 38048 47149 17 = true := by rfl
theorem verify47166 : validBlock fastDb fastHints 38048 47166 21 = true := by rfl
theorem verify47187 : validBlock fastDb fastHints 38048 47187 17 = true := by rfl
theorem verify47204 : validBlock fastDb fastHints 38048 47204 13 = true := by rfl
theorem verify47217 : validBlock fastDb fastHints 38048 47217 7 = true := by rfl
theorem verify47224 : validBlock fastDb fastHints 38048 47224 20 = true := by rfl
theorem verify47244 : validBlock fastDb fastHints 38048 47244 16 = true := by rfl
theorem verify47260 : validBlock fastDb fastHints 38048 47260 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
