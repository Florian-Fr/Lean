module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify11486 : validBlock fastDb fastHints 38048 11486 128 = true := by rfl
theorem verify11614 : validBlock fastDb fastHints 38048 11614 128 = true := by rfl
theorem verify11742 : validBlock fastDb fastHints 38048 11742 128 = true := by rfl
theorem verify11870 : validBlock fastDb fastHints 38048 11870 128 = true := by rfl
theorem verify11998 : validBlock fastDb fastHints 38048 11998 128 = true := by rfl
theorem verify12126 : validBlock fastDb fastHints 38048 12126 128 = true := by rfl
theorem verify12254 : validBlock fastDb fastHints 38048 12254 128 = true := by rfl
theorem verify12382 : validBlock fastDb fastHints 38048 12382 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
