module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify45496 : validBlock fastDb fastHints 38048 45496 28 = true := by rfl
theorem verify45524 : validBlock fastDb fastHints 38048 45524 17 = true := by rfl
theorem verify45541 : validBlock fastDb fastHints 38048 45541 7 = true := by rfl
theorem verify45548 : validBlock fastDb fastHints 38048 45548 8 = true := by rfl
theorem verify45556 : validBlock fastDb fastHints 38048 45556 12 = true := by rfl
theorem verify45568 : validBlock fastDb fastHints 38048 45568 16 = true := by rfl
theorem verify45584 : validBlock fastDb fastHints 38048 45584 14 = true := by rfl
theorem verify45598 : validBlock fastDb fastHints 38048 45598 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
