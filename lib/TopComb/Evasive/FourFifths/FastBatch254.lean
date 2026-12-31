module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44988 : validBlock fastDb fastHints 38048 44988 13 = true := by rfl
theorem verify45001 : validBlock fastDb fastHints 38048 45001 128 = true := by rfl
theorem verify45129 : validBlock fastDb fastHints 38048 45129 128 = true := by rfl
theorem verify45257 : validBlock fastDb fastHints 38048 45257 91 = true := by rfl
theorem verify45348 : validBlock fastDb fastHints 38048 45348 13 = true := by rfl
theorem verify45361 : validBlock fastDb fastHints 38048 45361 18 = true := by rfl
theorem verify45379 : validBlock fastDb fastHints 38048 45379 13 = true := by rfl
theorem verify45392 : validBlock fastDb fastHints 38048 45392 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
