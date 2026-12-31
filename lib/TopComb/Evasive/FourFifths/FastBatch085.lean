module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify20314 : validBlock fastDb fastHints 38048 20314 6 = true := by rfl
theorem verify20320 : validBlock fastDb fastHints 38048 20320 9 = true := by rfl
theorem verify20329 : validBlock fastDb fastHints 38048 20329 8 = true := by rfl
theorem verify20337 : validBlock fastDb fastHints 38048 20337 9 = true := by rfl
theorem verify20346 : validBlock fastDb fastHints 38048 20346 8 = true := by rfl
theorem verify20354 : validBlock fastDb fastHints 38048 20354 37 = true := by rfl
theorem verify20391 : validBlock fastDb fastHints 38048 20391 75 = true := by rfl
theorem verify20466 : validBlock fastDb fastHints 38048 20466 31 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
