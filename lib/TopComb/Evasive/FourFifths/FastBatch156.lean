module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27201 : validBlock fastDb fastHints 38048 27201 24 = true := by rfl
theorem verify27225 : validBlock fastDb fastHints 38048 27225 23 = true := by rfl
theorem verify27248 : validBlock fastDb fastHints 38048 27248 20 = true := by rfl
theorem verify27268 : validBlock fastDb fastHints 38048 27268 10 = true := by rfl
theorem verify27278 : validBlock fastDb fastHints 38048 27278 12 = true := by rfl
theorem verify27290 : validBlock fastDb fastHints 38048 27290 15 = true := by rfl
theorem verify27305 : validBlock fastDb fastHints 38048 27305 12 = true := by rfl
theorem verify27317 : validBlock fastDb fastHints 38048 27317 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
