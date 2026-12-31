module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify37521 : validBlock fastDb fastHints 38048 37521 11 = true := by rfl
theorem verify37532 : validBlock fastDb fastHints 38048 37532 9 = true := by rfl
theorem verify37541 : validBlock fastDb fastHints 38048 37541 10 = true := by rfl
theorem verify37551 : validBlock fastDb fastHints 38048 37551 13 = true := by rfl
theorem verify37564 : validBlock fastDb fastHints 38048 37564 11 = true := by rfl
theorem verify37575 : validBlock fastDb fastHints 38048 37575 11 = true := by rfl
theorem verify37586 : validBlock fastDb fastHints 38048 37586 11 = true := by rfl
theorem verify37597 : validBlock fastDb fastHints 38048 37597 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
