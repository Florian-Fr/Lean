module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify35227 : validBlock fastDb fastHints 38048 35227 17 = true := by rfl
theorem verify35244 : validBlock fastDb fastHints 38048 35244 11 = true := by rfl
theorem verify35255 : validBlock fastDb fastHints 38048 35255 14 = true := by rfl
theorem verify35269 : validBlock fastDb fastHints 38048 35269 14 = true := by rfl
theorem verify35283 : validBlock fastDb fastHints 38048 35283 13 = true := by rfl
theorem verify35296 : validBlock fastDb fastHints 38048 35296 17 = true := by rfl
theorem verify35313 : validBlock fastDb fastHints 38048 35313 11 = true := by rfl
theorem verify35324 : validBlock fastDb fastHints 38048 35324 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
