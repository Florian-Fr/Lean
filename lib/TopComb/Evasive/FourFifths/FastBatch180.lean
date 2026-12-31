module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify30341 : validBlock fastDb fastHints 38048 30341 128 = true := by rfl
theorem verify30469 : validBlock fastDb fastHints 38048 30469 128 = true := by rfl
theorem verify30597 : validBlock fastDb fastHints 38048 30597 128 = true := by rfl
theorem verify30725 : validBlock fastDb fastHints 38048 30725 128 = true := by rfl
theorem verify30853 : validBlock fastDb fastHints 38048 30853 128 = true := by rfl
theorem verify30981 : validBlock fastDb fastHints 38048 30981 128 = true := by rfl
theorem verify31109 : validBlock fastDb fastHints 38048 31109 128 = true := by rfl
theorem verify31237 : validBlock fastDb fastHints 38048 31237 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
