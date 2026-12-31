module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28144 : validBlock fastDb fastHints 38048 28144 7 = true := by rfl
theorem verify28151 : validBlock fastDb fastHints 38048 28151 9 = true := by rfl
theorem verify28160 : validBlock fastDb fastHints 38048 28160 9 = true := by rfl
theorem verify28169 : validBlock fastDb fastHints 38048 28169 6 = true := by rfl
theorem verify28175 : validBlock fastDb fastHints 38048 28175 8 = true := by rfl
theorem verify28183 : validBlock fastDb fastHints 38048 28183 8 = true := by rfl
theorem verify28191 : validBlock fastDb fastHints 38048 28191 8 = true := by rfl
theorem verify28199 : validBlock fastDb fastHints 38048 28199 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
