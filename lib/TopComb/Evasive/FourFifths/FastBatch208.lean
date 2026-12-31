module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify38059 : validBlock fastDb fastHints 38048 38059 38 = true := by rfl
theorem verify38097 : validBlock fastDb fastHints 38048 38097 56 = true := by rfl
theorem verify38153 : validBlock fastDb fastHints 38048 38153 30 = true := by rfl
theorem verify38183 : validBlock fastDb fastHints 38048 38183 28 = true := by rfl
theorem verify38211 : validBlock fastDb fastHints 38048 38211 16 = true := by rfl
theorem verify38227 : validBlock fastDb fastHints 38048 38227 17 = true := by rfl
theorem verify38244 : validBlock fastDb fastHints 38048 38244 29 = true := by rfl
theorem verify38273 : validBlock fastDb fastHints 38048 38273 23 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
